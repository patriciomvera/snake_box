import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s28450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 8117540285406610391122) (lf 57349)) (node (lf 58827831894059) (lf 15034171482) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 122605478903828) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 972854491232010252) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 15033720916) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 1008923976758116410) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385237) (lf 93464864358442) (lf 5973385237) (lf 5973385237)) (node (lf 16846250171) (lf 7748515297854340235284) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 1008923973939544080) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187741) (lf 123158993207372) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718605853) (lf 115455096930384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 107756703383590) (lf 3490065) (lf 3490065))) (node (node (lf 121508719763613) (lf 100067638165556) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 5369167880) (lf 1876165) (lf 1876165)) (node (lf 3162443) (lf 111056043720760) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 1116982327450206224) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 6863008549512073887796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929432590) (lf 990873288258060308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 942163) (lf 909804095912099852) (lf 942163) (lf 942163))) (node (node (lf 918813498284261508) (lf 702640712344371216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 123158187900992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 6375997496) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 103358119854116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1761431) (lf 112160655638556) (lf 1761431) (lf 1761431)) (node (lf 1564847) (lf 981897974504915022) (lf 1564847) (lf 1564847)) (node (lf 1008927827197264028) (lf 666609712007053320) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195173) (lf 129749620490278) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 112162400469046) (lf 778255) (lf 778255)) (node (lf 14564270277) (lf 12818104328) (lf 14564270277) (lf 14564270277)) (node (lf 16712081637) (lf 945863679390810120) (lf 16712081637) (lf 16712081637)) (node (lf 3195219) (lf 7969876248729490063420) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221666949) (lf 1597524) (lf 13221666949) (lf 13221666949)) (node (lf 92487031319406406334308386) (lf 900818889842688052) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418129) (lf 111057050353700) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724918085474065219636) (lf 990873288056274964) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 13892706439) (lf 8855247882485865283600) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232299) (lf 7896134315027861192776) (lf 67624059232299) (lf 67624059232299)) (node (lf 136904298930391) (lf 891820491177246788) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658067521) (lf 108856349229092) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 864776895999770652) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 123159127752782) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 945837291111350280) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424567) (lf 945849385739747370) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 12885590080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 12818448392) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 990907372917112840) (lf 15906726059) (lf 15906726059)) (node (lf 3178845) (lf 8117477227315245695044) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1188989885118226436) (lf 963880284506996808) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 31339638579221) (lf 1008911881861595190) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970954113218) (lf 107764957872166) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 909808493555810324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570224147) (lf 8855355968876922372112) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150620029082) (lf 9150566955237920948296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 1062957271447494724) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 107757508788260) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 85770229153820) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1117024657037197396) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 118753161691144) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 882808885621522488) (lf 3506497) (lf 3506497))) (node (node (lf 352291) (lf 15034056780) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 122604942049292) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152652) (lf 1062926485121433612) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3285391) (lf 1062958370958999622) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 1835132) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 105013293023252) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 7453331359479384997900) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797105876965343236) (lf 136352529055828) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148162708) (lf 900825484228100160) (lf 12148162708) (lf 12148162708)) (node (lf 5704818709) (lf 882810542271004722) (lf 5704818709) (lf 5704818709)) (node (lf 8658067565) (lf 891794095449096212) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537312389) (lf 9150566924451595370512) (lf 10537312389) (lf 10537312389)) (node (lf 105565801365684) (lf 8043744298613848326220) (lf 105565801365684) (lf 105565801365684)) (node (lf 68725718491165) (lf 129755190755408) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 882808885621522470) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730829) (lf 112162266251316) (lf 121508719730829) (lf 121508719730829)) (node (lf 40136939708425) (lf 12818571272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 129749620293640) (lf 7986798631) (lf 7986798631)) (node (lf 3293515) (lf 115454224498744) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 1008906384169156660) (lf 131403384971407) (lf 131403384971407)) (node (lf 999912930287337614) (lf 105014769303588) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 972854491232206860) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 105562780467216) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220161174) (lf 1080987068757049408) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 122610042732600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105535) (lf 882798990016725028) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 10469998620) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 113258019848270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778331) (lf 882782497342062600) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 882798990016839722) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 136351656640566) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 14965735432) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2040049) (lf 108857020432392) (lf 2040049) (lf 2040049)) (node (lf 3342675) (lf 8707773033276978577468) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764803079) (lf 1835203) (lf 4764803079) (lf 4764803079)) (node (lf 100617462112403) (lf 927840484922605620) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716465226540220432) (lf 115461539381284) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 882786895388786708) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361898509) (lf 864770298930003984) (lf 44531361898509) (lf 44531361898509)) (node (lf 94905178124558541550600218) (lf 927851482723237960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 909834883244310596) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 120952453529636) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 900805693018800156) (lf 10537361547) (lf 10537361547)) (node (lf 46734143692805) (lf 981902372551442516) (lf 46734143692805) (lf 46734143692805)) (node (lf 876645) (lf 97859890610184) (lf 876645) (lf 876645)) (node (lf 3309881) (lf 882803388063350834) (lf 3309881) (lf 3309881))) (node (node (lf 1319069) (lf 112163608428616) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 115455096930312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 666609714423037964) (lf 16846250155) (lf 16846250155)) (node (lf 3293533) (lf 990899676335702084) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2885902347) (lf 1117002671837872200) (lf 2885902347) (lf 2885902347)) (node (lf 29140480991253) (lf 123157516812342) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 115461539381286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034745) (lf 990873288056438804) (lf 8658034745) (lf 8658034745))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 123158725099592) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003407790235) (lf 122608834707526) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211529) (lf 1062957271447273508) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 123155772309532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 8855419057754612645974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 93463857414152) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 990895278289027128) (lf 3195205) (lf 3195205))) (node (node (lf 1315079680977813508) (lf 13825114190) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59929625501773) (lf 882810539720867852) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 765688906225369100) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8707854103567829532742) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 837765199679471754) (lf 864786791604420654) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 882786897200971796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200723024) (lf 7453367388276404027404) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 112709673787531) (lf 123159933378650) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796951) (lf 918839882737614912) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 97862910869554) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68726792364093) (lf 972858889278717972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 810733704834072708) (lf 123154967003152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 963882478765523020) (lf 1564735) (lf 1564735)) (node (lf 12839492372788570325020) (lf 990907373118521426) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3473693) (lf 945863679390810150) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939724) (lf 119858847760436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852101) (lf 120959097626716) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892551) (lf 103359462211592) (lf 1892551) (lf 1892551)) (node (lf 3490127) (lf 972892974139195448) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 12483584058) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 7379562419573154644020) (lf 1974447) (lf 1974447)) (node (lf 44535523156041) (lf 14965735460) (lf 44535523156041) (lf 44535523156041)) (node (lf 16309182643) (lf 8707854071681992327180) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 9664364560) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 7600977402648716738632) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 909832140706365500) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023647) (lf 882803388063301668) (lf 2023647) (lf 2023647))) (node (node (lf 10738647188) (lf 810733700471226396) (lf 10738647188) (lf 10738647188)) (node (lf 17248559293) (lf 9150548944137946316878) (lf 17248559293) (lf 17248559293)) (node (lf 1827035) (lf 1062926485121237000) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 990885382684344362) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 12482936890) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 107758515421192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 111056043720712) (lf 1925227) (lf 1925227)) (node (lf 3178841) (lf 1062952873400860732) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355901063) (lf 1335420) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 123157382594612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020456222141603906) (lf 120959097602084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 6936741465019331723284) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728584) (lf 7600959357463881646096) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399583387) (lf 1080973869248577608) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 122608700489796) (lf 16711885001) (lf 16711885001)) (node (lf 17248821441) (lf 909830483788398628) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 927827290783072284) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 117656066375764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 108856349065224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 990889780730855474) (lf 3506491) (lf 3506491))) (node (node (lf 1319057) (lf 119860189937736) (lf 1319057) (lf 1319057)) (node (lf 51132727140427) (lf 122610311200776) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727060930637) (lf 666609716033650700) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162467) (lf 8707809066472044118084) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476770955) (lf 113255335444515) (lf 11476770955) (lf 11476770955)) (node (lf 4094107701) (lf 1117015865104990262) (lf 4094107701) (lf 4094107701)) (node (lf 51132995625029) (lf 129755190755366) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018073) (lf 7453331363877431509012) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013756563) (lf 927820696397660176) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 927853679062138956) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 990900776048754758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 118753162035236) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 100067235512366) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 1117015867252473942) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 846774590507466760) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 107757508788280) (lf 3342661) (lf 3342661))) (node (node (lf 30239724199943) (lf 14630469716) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458639373) (lf 945860934504169484) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 7231925394598193938444) (lf 7584210991) (lf 7584210991)) (node (lf 3228021) (lf 8117540281008563880010) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 981880382318870574) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 945860935041040404) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 8117450174931155845132) (lf 1974509) (lf 1974509))) (node (node (lf 112710479126669) (lf 136354475827320) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 927847081992372288) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 107758515421240) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 10256777044238822162438) (lf 100066027552796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516143) (lf 123158993535052) (lf 516143) (lf 516143)) (node (lf 123709890863261) (lf 990910671653404760) (lf 123709890863261) (lf 123709890863261)) (node (lf 3473695) (lf 1062958370958917670) (lf 3473695) (lf 3473695))) (node (node (lf 778273) (lf 12080611380) (lf 778273) (lf 778273)) (node (lf 12101460473106039095364) (lf 81370235961352) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128777) (lf 1062952873400696840) (lf 16175128777) (lf 16175128777)) (node (lf 3260753) (lf 7305793462074738245692) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 13691543628) (lf 4630683653) (lf 4630683653)) (node (lf 131954281660560) (lf 864790092823658548) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523123217) (lf 107758515421220) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389599285) (lf 882786895388770324) (lf 8389599285) (lf 8389599285))) (node (node (lf 13892722831) (lf 9664692240) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058262908980) (lf 8855355999663247949896) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900403601495457864) (lf 945859282216828988) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9445859000902036996286) (lf 972875381952888868) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14496825494) (lf 837755298235498524) (lf 14496825494) (lf 14496825494)) (node (lf 614467) (lf 9150566958536455831630) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 846758097832804360) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408175) (lf 882798990822244394) (lf 3408175) (lf 3408175))) (node (node (lf 1564823) (lf 12483264570) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 122608834625544) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 118753162035208) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 7748524331441874059332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 1116988376039227438) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273685835922) (lf 1080987067951743028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 129749620613156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 7231925398996240449556) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 900799098633388048) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109995) (lf 1008923977697640520) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 972885278027612228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 990895278289027108) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 981870486714220572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 918844288368394372) (lf 119855089664084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 120952453365768) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 891810588123512882) (lf 3375425) (lf 3375425))) (node (node (lf 15100813457) (lf 13422788680) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 105012755988492) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 76969572335628) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244397) (lf 909835981749305414) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11476885643) (lf 1117005968225271886) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 9150449853951027707962) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933397) (lf 860290894329774122) (lf 5704933397) (lf 5704933397)) (node (lf 8255135803) (lf 8117414150532183326740) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1080943082922999824) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 9150512914241415659596) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605909) (lf 990902975072010314) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 990907372917112868) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 11677630510) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 1117010363654537302) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827461) (lf 103358120001544) (lf 827461) (lf 827461)) (node (lf 3260743) (lf 1062957271447273528) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794593103878) (lf 1015892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 1004423672578670604) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 882782497342423052) (lf 16175194319) (lf 16175194319)) (node (lf 3252619) (lf 1062964968028782672) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 10994736881380318601250) (lf 14630748250) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130305886871693) (lf 105013292875796) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 990868890009927692) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 15033983060) (lf 15944059559941) (lf 15944059559941)) (node (lf 103366241173652) (lf 1080966173472718906) (lf 103366241173652) (lf 103366241173652)) (node (lf 6241820741) (lf 1004423674591936554) (lf 6241820741) (lf 6241820741)) (node (lf 16846119099) (lf 7969876226739257507860) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 9150548910053085855760) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399665309) (lf 1080976068271833164) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718556749) (lf 118753631862864) (lf 68725718556749) (lf 68725718556749)) (node (lf 3522833) (lf 5369167910) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 102266661453876) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 1080983765658763354) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 115454224302088) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 972888576092618808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 89619862355984) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 7084369478396991160372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 1004423673115541524) (lf 131405532717255) (lf 131405532717255)) (node (lf 942131) (lf 8117477196528920117260) (lf 942131) (lf 942131))) (node (node (lf 918820095555379338) (lf 1008892088101863440) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968418967) (lf 1080969471202066496) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 115461539381304) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 108856349081636) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 10469670940) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 123159127425102) (lf 1581121) (lf 1581121)) (node (lf 121510666272924) (lf 76968229961736) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227941) (lf 990910671452045350) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 12214501430) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303684) (lf 105014769303560) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974501) (lf 972885277557686280) (lf 1974501) (lf 1974501)) (node (lf 3227987) (lf 8117450201319434911804) (lf 3227987) (lf 3227987)))) (node (node (node (lf 107762072780933) (lf 14631067738) (lf 107762072780933) (lf 107762072780933)) (node (lf 92487031301390908245950482) (lf 918833285667848244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 12818448420) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936099872574701620) (lf 1062930883167944724) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 13892968591) (lf 819734302656217104) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 1008919579651063880) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272279) (lf 891820484734795844) (lf 15101272279) (lf 15101272279)) (node (lf 8658034801) (lf 111055640920100) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 1008911880116764700) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 9150666037728258162766) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 990873288056143880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178809) (lf 972870983906623530) (lf 3178809) (lf 3178809))) (node (node (lf 2214830097) (lf 15033958464) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 6375997448) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1062964968028782600) (lf 16040943819) (lf 16040943819)) (node (lf 3195229) (lf 8707773037675025088580) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1138699) (lf 123158725419080) (lf 1138699) (lf 1138699)) (node (lf 3825639475) (lf 900819986669961270) (lf 3825639475) (lf 3825639475)) (node (lf 981902380672499858) (lf 108864469516326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 81369229623316) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 918813497142902800) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 981894678251782216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1004413780866187334) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 945863679390810148) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 1008923974744850460) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 131949717749844) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 93462246801416) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 103359462211640) (lf 3522881) (lf 3522881))) (node (node (lf 417827) (lf 131955086458956) (lf 417827) (lf 417827)) (node (lf 51132727140421) (lf 860285394758287372) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957302051020) (lf 882782497342275596) (lf 131957302051020) (lf 131957302051020)) (node (lf 3375473) (lf 8707809067571555745862) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 136355548954736) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629901) (lf 122605479067668) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926084186193) (lf 846753701128798220) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887797112474035109892) (lf 123159664943190) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12617949332) (lf 1008916280579260480) (lf 12617949332) (lf 12617949332)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 8389501021) (lf 8117459186528457113620) (lf 8389501021) (lf 8389501021))) (node (node (lf 12147990677) (lf 981863891926204432) (lf 12147990677) (lf 12147990677)) (node (lf 105565801365660) (lf 1008923977966075980) (lf 105565801365660) (lf 105565801365660)) (node (lf 12839492372788973043788) (lf 129749620613200) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3227927) (lf 103359462211622) (lf 3227927) (lf 3227927))) (node (node (lf 6936696433977169445004) (lf 113261777895476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933703852103) (lf 105012756471820) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 882808885621522440) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 118753162035256) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 7527109350565335220276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770998050958) (lf 105015306240036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 990868890010124300) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 109960827043856) (lf 3154255887) (lf 3154255887)) (node (lf 135252682399894) (lf 1117015865776078912) (lf 135252682399894) (lf 135252682399894)) (node (lf 9076798002144061472918) (lf 120952655151160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 945849385739436068) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 783712102706954268) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 8043744299713359953998) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778327) (lf 891789696731021320) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 891806189405798442) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 105565599039546) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 105015977410568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974473) (lf 945864778902454280) (lf 1974473) (lf 1974473)) (node (lf 3408215) (lf 945859281344397372) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 102816485367955) (lf 1008919578308886580) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 115455096930340) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 81369229475860) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 1008911879311458320) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648939) (lf 963880277192114248) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904298930377) (lf 107757508788287) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 129749620293668) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 1008916278163341340) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 123159664312404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 3758391304) (lf 876647) (lf 876647)) (node (lf 3359035) (lf 891810587452309554) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 113263120072776) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 122609640030216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 6936642381429482881036) (lf 15772246187) (lf 15772246187)) (node (lf 3342685) (lf 1062957271447371844) (lf 3342685) (lf 3342685)))) (node (node (node (lf 5033517067) (lf 112161125466188) (lf 5033517067) (lf 5033517067)) (node (lf 3557187621) (lf 1116992771199762486) (lf 3557187621) (lf 3557187621)) (node (lf 48933972369477) (lf 120959097602086) (lf 48933972369477) (lf 48933972369477)) (node (lf 8120901689) (lf 1062930883168108564) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161191059) (lf 1008919575892967440) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 9150666034429723279432) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675210) (lf 945864779774967878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 108857020432420) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 1080949680798302236) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 9150566962934502342742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 945849385739436040) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1062952873400696888) (lf 3227973) (lf 3227973))) (node (node (lf 1315106070263537698) (lf 119860592590926) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 51132727140365) (lf 882782499154460684) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211051) (lf 7231889365801174908940) (lf 7584211051) (lf 7584211051)) (node (lf 3506545) (lf 972888576092667978) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422562) (lf 1008916279371300910) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970472097464460) (lf 891794096455729172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 882782498147827724) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093899) (lf 123159933640794) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508531) (lf 1008918479602548800) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038389123694614) (lf 1004423675128807474) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672121417788) (lf 990873288056635412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 9150666003643397701648) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1008926176989364300) (lf 532543) (lf 532543)) (node (lf 123709890977997) (lf 1004423677276291154) (lf 123709890977997) (lf 123709890977997)) (node (lf 3490077) (lf 972885277557686310) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 15033860148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 105012755791880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 945859281344233480) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 990907372917112888) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 12482797626) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 7527136372163099492404) (lf 1581201) (lf 1581201)) (node (lf 62127843434573) (lf 105015977410596) (lf 62127843434573) (lf 62127843434573)) (node (lf 1126035163082014898) (lf 801722100888141844) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731956875) (lf 119856431841296) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 918844280784126024) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 105015977574460) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 891810587452260388) (lf 2023615) (lf 2023615))) (node (node (lf 118757994446996) (lf 1008905283046899740) (lf 118757994446996) (lf 118757994446996)) (node (lf 1153027620231151776) (lf 963883578277150798) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827031) (lf 81366276538376) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 7231970447087142141994) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 117660227125306) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 122608700391432) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 945866977925742600) (lf 8255283307) (lf 8255283307)) (node (lf 3211609) (lf 7969939299124273365052) (lf 3211609) (lf 3211609)))) (node (node (node (lf 108861718642823) (lf 1597564) (lf 108861718642823) (lf 108861718642823)) (node (lf 8929061901273753084066) (lf 1080962874132299828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102157552558725185994768402) (lf 120952655151140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 7231889370199221420052) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 900799095949033488) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393259) (lf 1117002666804412488) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117015867454570696) (lf 945863686705791044) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1157561459784024256) (lf 103359462211620) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12550627467) (lf 1008919576698273820) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 123159932780628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 5369004040) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 1062947375842525234) (lf 3522875) (lf 3522875))) (node (node (lf 1581217) (lf 15034024008) (lf 1581217) (lf 1581217)) (node (lf 59928820162635) (lf 129755190755336) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788193594314408036) (lf 7748299120674179547148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309923) (lf 8117540277710028996676) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624254603) (lf 113260637093966) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 7527136375461634375738) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820755) (lf 129749620613158) (lf 6241820755) (lf 6241820755)) (node (lf 140754200477912) (lf 846758099175309332) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161240211) (lf 963849490866536464) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 7896134317226884448332) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 1004423676470984774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 120952453726244) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 102266258800686) (lf 103914386186389) (lf 103914386186389)) (node (lf 118210990497927) (lf 123159664623702) (lf 118210990497927) (lf 118210990497927)) (node (lf 893029) (lf 882803388063301640) (lf 893029) (lf 893029)) (node (lf 3162439) (lf 945863679390810168) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 1835092) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 945832893937762316) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 801717704855011340) (lf 7449731119) (lf 7449731119)) (node (lf 3277173) (lf 8707854105766852788298) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1080959575597416494) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 945837291984273428) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105585) (lf 8707745985290935238668) (lf 2105585) (lf 2105585))) (node (node (lf 112710479093893) (lf 15033720956) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 1008919579114192960) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 122608700391480) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 8117540251321749930004) (lf 1007711) (lf 1007711))) (node (node (lf 1237139) (lf 102265050841116) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 1080976069077368908) (lf 1581247) (lf 1581247)) (node (lf 123160135155916) (lf 1062968266563772504) (lf 123160135155916) (lf 123160135155916)) (node (lf 3490079) (lf 115454224498726) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 102266795671606) (lf 221199) (lf 221199)) (node (lf 119310502125765) (lf 12818087944) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974503) (lf 891820483057057800) (lf 1974503) (lf 1974503)) (node (lf 3293521) (lf 7453367414664683094076) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 13825761358) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 7527172400960118521908) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 122608700391460) (lf 62127843434513) (lf 62127843434513)) (node (lf 8120868917) (lf 891794094777729044) (lf 8120868917) (lf 8120868917))) (node (node (lf 11745222795) (lf 7600869285471334072336) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058732695604) (lf 9150503904843137646664) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1549287205854937160) (lf 990896933999181884) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2105473) (lf 990889780730806308) (lf 2105473) (lf 2105473))) (node (node (lf 14496825492) (lf 8855274910680699322396) (lf 14496825492) (lf 14496825492)) (node (lf 680003) (lf 981897976786665550) (lf 680003) (lf 680003)) (node (lf 141302345474209) (lf 882786895388639240) (lf 141302345474209) (lf 141302345474209)) (node (lf 3506479) (lf 7969876238833885413418) (lf 3506479) (lf 3506479))) (node (node (lf 1826967) (lf 109964048269376) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 111063492804616) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 120952453726216) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 7969885260326791331908) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 95668451377198) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 123157382922292) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 105014769303590) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7305712375291212873748) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 7600977371862391160848) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 9150548940839411433544) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 990899676537126980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 1062952873400696868) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 123155771981852) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 131956428636244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 129749620129800) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 8707755013380910923826) (lf 3408193) (lf 3408193))) (node (node (lf 15101075617) (lf 113263388508236) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 76972189581324) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 846753699786424332) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260781) (lf 8707773038774536716358) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13624369291) (lf 113260637421646) (lf 13624369291) (lf 13624369291)) (node (lf 4094074917) (lf 918836586887086138) (lf 4094074917) (lf 4094074917)) (node (lf 51133264076869) (lf 882810541734133802) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315739) (lf 8707709960891962720276) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 1116971880478834704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11658900736126696767540) (lf 927853681746493516) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 51133398294557) (lf 1004423676739420234) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375377) (lf 990910671452045348) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638229) (lf 15033810990) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 1080987070501879898) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827429) (lf 107756703383560) (lf 827429) (lf 827429)) (node (lf 3342663) (lf 108857020432440) (lf 3342663) (lf 3342663))) (node (node (lf 10847144912192639614982) (lf 15034138710) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 1062954524816015372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 891789696731381772) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 990910671452045392) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 16107962480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306960629957) (lf 860280997248581652) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 1062926485121597452) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 131948912214051) (lf 42333143965709) (lf 42333143965709)) (node (lf 12617949362) (lf 1116994970491748410) (lf 12617949362) (lf 12617949362)) (node (lf 51132995510293) (lf 105015306289202) (lf 51132995510293) (lf 51132995510293)) (node (lf 1130536563082215610) (lf 8117450179329202356244) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10537312403) (lf 963849493416689680) (lf 10537312403) (lf 10537312403)) (node (lf 106115557138589) (lf 1117004865827668044) (lf 106115557138589) (lf 106115557138589)) (node (lf 51132995575837) (lf 120952655151184) (lf 51132995575837) (lf 51132995575837)) (node (lf 3277077) (lf 118753161838630) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 105565196386356) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 1117024664016584816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 118753161838600) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 990902974870536248) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452175) (lf 7379517383576880857140) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 1062954525352886292) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 8707773006888699510796) (lf 7986896947) (lf 7986896947))) (node (node (lf 918820095354028164) (lf 702640715028725776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 104465887019158) (lf 1116998268757901376) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061571270) (lf 122609640030264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105591) (lf 5369020452) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 15033663516) (lf 14429642899) (lf 14429642899)) (node (lf 70922862534689) (lf 1080977167783460942) (lf 70922862534689) (lf 70922862534689)) (node (lf 123160135041180) (lf 76969572139016) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260709) (lf 7231925411090868355114) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 117659958689846) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 105015306240008) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 990899676335603720) (lf 2040037) (lf 2040037)) (node (lf 3277139) (lf 8707746011679214305340) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 1835171) (lf 1105927) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 1008918478797242420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396716465226540220488) (lf 6375997476) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023543) (lf 81367618863124) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 7084387473004291375120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 8855365006862502707272) (lf 67623924949035) (lf 67623924949035)) (node (lf 136903762043081) (lf 1004411581708681284) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658034753) (lf 5369167908) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 8855301932278463594524) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1080977168588996686) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 2550431752) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211577) (lf 8117540263416377835562) (lf 3211577) (lf 3211577))) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 14965932040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1062968266563715080) (lf 16040943787) (lf 16040943787)) (node (lf 3244381) (lf 945863679390908484) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2885787659) (lf 123158725681224) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 9150485880549023481910) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771729391762) (lf 111063492804646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147481) (lf 945837291111645204) (lf 8121147481) (lf 8121147481))) (node (node (lf 10134659219) (lf 927820693713305616) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1080987069293920328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 108864469598278) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 972885277557686308) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1008926173768138780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768226848834) (lf 136347764326484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 846770192460890120) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 945859281344233528) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 136353133035596) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 105012756152332) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233612) (lf 76971182964748) (lf 130307833233612) (lf 130307833233612)) (node (lf 3441009) (lf 8117540278809540624454) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 16107143280) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 860290892853379092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723052) (lf 8707709956493916209164) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474236461060) (lf 123159665205334) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1004410480989077554) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389500989) (lf 8707773011286746021908) (lf 8389500989) (lf 8389500989))) (node (node (lf 12147925125) (lf 1080987065535823888) (lf 12147925125) (lf 12147925125)) (node (lf 103916332548252) (lf 8855401037858544992332) (lf 103916332548252) (lf 103916332548252)) (node (lf 12839352759550854397980) (lf 972892974609006674) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3375389) (lf 891820483057057830) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 12080283700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453641) (lf 107764958093380) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 891816085010481160) (lf 1958119) (lf 1958119)) (node (lf 3391821) (lf 120952453726264) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 1581231) (lf 837768492375031860) (lf 1581231) (lf 1581231)) (node (lf 1071978770998018190) (lf 122607492284452) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1062926485121794060) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 112159850332176) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 1080969472007602240) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 882810542942093372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 97860293378084) (lf 2056431) (lf 2056431))) (node (node (lf 14563860629) (lf 6715425576528734748700) (lf 14563860629) (lf 14563860629)) (node (lf 11806492703664705568800) (lf 1008923978100293710) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778319) (lf 76971182751752) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 93463857528874) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 109963645616186) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 107756703440904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040009) (lf 972886377069330440) (lf 2040009) (lf 2040009)) (node (lf 3424599) (lf 972880879511273532) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 8855364995867386429492) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618231379) (lf 122609640030244) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 945837291111497748) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 864770301614358544) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 981894675970031688) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272265) (lf 107764957970500) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 882808885621522468) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 900805695703154716) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 1080981565829988436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 103358119837704) (lf 942183) (lf 942183)) (node (lf 3391803) (lf 97861904039986) (lf 3391803) (lf 3391803))) (node (node (lf 12953329821) (lf 13422461000) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 118753631862792) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 7969939303522319876164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 963882481382768716) (lf 9597722763) (lf 9597722763)) (node (lf 3557187605) (lf 100063880314934) (lf 3557187605) (lf 3557187605)) (node (lf 5973385299) (lf 120952655151142) (lf 5973385299) (lf 5973385299)) (node (lf 13872528070710259286072) (lf 7231970434992514236436) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 8855364976076177129488) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 1080973870054113352) (lf 68723839311931) (lf 68723839311931)) (node (lf 8191345281055680184474) (lf 1004418178912763974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 972886377069330468) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 1116978477817331740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 981902374833176662) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 972870983906312200) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 891820483057057848) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 15034073166) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162573) (lf 105012756348940) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 765688907835981836) (lf 7584211047) (lf 7584211047)) (node (lf 3539313) (lf 990902974870585418) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 927837186387722286) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854107422429315212) (lf 105013293219860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974511) (lf 7748515293456293724172) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 131956429054064) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772698647) (lf 9150503900445091135552) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 122608163455032) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 1062930883168305172) (lf 1056863) (lf 1056863))) (node (node (lf 5838659591) (lf 1080943083728535568) (lf 5838659591) (lf 5838659591)) (node (lf 516155) (lf 1080987069562355788) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 1062964973599031378) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522845) (lf 1062957271447273510) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 131953475846196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166948361) (lf 122604941836296) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 972880879511109640) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 1062968266563715128) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 12886237248) (lf 4630618117) (lf 4630618117)) (node (lf 1974465) (lf 864790090139303988) (lf 1974465) (lf 1974465)) (node (lf 44535523155985) (lf 122608163455012) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389550165) (lf 81367618846740) (lf 8389550165) (lf 8389550165))) (node (node (lf 9731956871) (lf 15033565200) (lf 9731956871) (lf 9731956871)) (node (lf 1405158271937331252) (lf 7896125307828606435400) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426882121) (lf 103360469008444) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958111) (lf 909824986230177828) (lf 1958111) (lf 1958111))) (node (node (lf 118757994446996) (lf 810733703155580956) (lf 118757994446996) (lf 118757994446996)) (node (lf 565315) (lf 1008926177123582030) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 801722100888010760) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 846770193803214890) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 15033909306) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 108864469516296) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 1062960569982205960) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 8117540273311982485564) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40133315338247) (lf 95668451049518) (lf 40133315338247) (lf 40133315338247)) (node (lf 8929043885775664726162) (lf 98964368687156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 122610311200804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 801722101290909716) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 1008916277358034960) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001394393243) (lf 109959484964936) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 945863680263340100) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 945859281344233508) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 9150512887853136592924) (lf 14698111115) (lf 14698111115)) (node (lf 112713432342661) (lf 1080983764853276756) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 115454224138248) (lf 1925349) (lf 1925349)) (node (lf 3277117) (lf 882803388868755506) (lf 3277117) (lf 3277117))) (node (node (lf 1843361) (lf 131954818023496) (lf 1843361) (lf 1843361)) (node (lf 44535388921869) (lf 129749620613128) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429734148749317144652) (lf 8707529812508821061644) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342691) (lf 8707836088069808390212) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476787339) (lf 123159128072270) (lf 11476787339) (lf 11476787339)) (node (lf 3825639461) (lf 864793388674187322) (lf 3825639461) (lf 3825639461)) (node (lf 5704933445) (lf 129757338239014) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 7748479269057321205780) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 981863889644453904) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 1008919579919499340) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 111057050402890) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 129749620490276) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230805) (lf 105564793733166) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 9150666042126304673878) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 97861903990792) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 972885277557686328) (lf 3211591) (lf 3211591))) (node (node (lf 56628540137479) (lf 16107044948) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468941) (lf 972854491702034444) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 7969795157547918180364) (lf 16175194347) (lf 16175194347)) (node (lf 3309941) (lf 972892974139195472) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335431) (lf 89619862028304) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 1116988373153251374) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 972858889748545556) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990771) (lf 891789697402585100) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 6862891436130552741904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633258007) (lf 963875879145603136) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 122608834625592) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 97859890626596) (lf 974959) (lf 974959))) (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 1117004866096398412) (lf 1564859) (lf 1564859)) (node (lf 1008927827197264028) (lf 1062970465587028060) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522847) (lf 118753162035238) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 105565330604086) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 6375637000) (lf 13490512069) (lf 13490512069)) (node (lf 2040039) (lf 909834881834975240) (lf 2040039) (lf 2040039)) (node (lf 3342673) (lf 882808886426894396) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 1335380) (lf 10000375941) (lf 10000375941)) (node (lf 32439284441139) (lf 900818887158333492) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843418185) (lf 122608834625572) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389304373) (lf 81369229459476) (lf 8389304373) (lf 8389304373))) (node (node (lf 13892706443) (lf 810727103401459728) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 918844283468480584) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510676) (lf 990895278490615868) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8658067577) (lf 103358120001572) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1080987069696573518) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 891794094777597960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162419) (lf 8707746001783609655338) (lf 3162419) (lf 3162419))) (node (node (lf 1564815) (lf 112163071557696) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 111057050353672) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 129749620490248) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 8707755023276515573828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989884648439812) (lf 98966985932852) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538930286643) (lf 7379562420672666271798) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953375891) (lf 105015306240038) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 846758097833099284) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 7896125277042280857616) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 963880279742267464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 1004423676336767044) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 891820483057057828) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 1080949679992766492) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 136354475212884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 107756703236104) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 972875381953134642) (lf 3440961) (lf 3440961))) (node (node (lf 303139) (lf 13690896460) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 122604942032908) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 882782497342259212) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3309933) (lf 945864778902536262) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13624500363) (lf 117660831105108) (lf 13624500363) (lf 13624500363)) (node (lf 4094074901) (lf 981886979388637242) (lf 4094074901) (lf 4094074901)) (node (lf 6241853525) (lf 882798991828877354) (lf 6241853525) (lf 6241853525)) (node (lf 16846315707) (lf 7453367392674450538516) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 79173159387152) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11658900734477227950108) (lf 963882476215369804) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718605901) (lf 1062960569982378058) (lf 68725718605901) (lf 68725718605901)) (node (lf 3408145) (lf 882798990016725030) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 136351119769646) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 1117015867520909402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 108856349229064) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 972886377069330488) (lf 3375433) (lf 3375433))) (node (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1062926485121916940) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 909804095509299212) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 1062968266563715152) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 10994736881380117200906) (lf 16644833400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 860285395295158292) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7231970430594467725324) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 136347495596067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103366241173652) (lf 7527172407557188288576) (lf 103366241173652) (lf 103366241173652)) (node (lf 6241820693) (lf 860290894866645042) (lf 6241820693) (lf 6241820693)) (node (lf 8389615725) (lf 8707745989688981749780) (lf 8389615725) (lf 8389615725))) (node (node (lf 12147925139) (lf 1008926172962832400) (lf 12147925139) (lf 12147925139)) (node (lf 864795044787683484) (lf 112158508220492) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725718556701) (lf 122610311200848) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293461) (lf 120952453529638) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730837) (lf 109963242962996) (lf 121508719730837) (lf 121508719730837)) (node (lf 48933166964805) (lf 131956428734576) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 120952453529608) (lf 7449927719) (lf 7449927719)) (node (lf 3260747) (lf 1062960569982206008) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 123156242333724) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 819754093865517108) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 12818104356) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 945832893065330700) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 98965710602256) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252682399922) (lf 105561438453824) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191327264458147414166) (lf 118760074313784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105583) (lf 801734195516096548) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 136349911810076) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 1117005965339295822) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826911) (lf 846753699786227720) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 7305712387385840779306) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 15033876534) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 12818251784) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876169) (lf 1062957271447273480) (lf 1876169) (lf 1876169)) (node (lf 3293523) (lf 891816085681651772) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617319431) (lf 1835075) (lf 2617319431) (lf 2617319431)) (node (lf 102816619602099) (lf 918833288352202804) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396576851988690042896) (lf 14965932068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 846758097832951828) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 837748703850086416) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 9150512912042392404040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 909834889686761540) (lf 14564384969) (lf 14564384969)) (node (lf 8657969217) (lf 118753161838628) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 9150449837458353291292) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 1117005965608026190) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 93461307228168) (lf 843877) (lf 843877)) (node (lf 3277113) (lf 846774590507515954) (lf 3277113) (lf 3277113))) (node (node (lf 4362346513) (lf 12885917760) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 115461539381256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1062970465587003400) (lf 16846250187) (lf 16846250187)) (node (lf 3277149) (lf 972885277557784644) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033271307) (lf 1080973872671359048) (lf 5033271307) (lf 5033271307)) (node (lf 4094074931) (lf 981884780365381686) (lf 4094074931) (lf 4094074931)) (node (lf 1089990970752647314) (lf 12818448422) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147449) (lf 972858889278521364) (lf 8121147449) (lf 8121147449))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1117015866312949832) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 108858027147334) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178761) (lf 990899676335603748) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 1080987066341130268) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 1008926177660452950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 882798990016725000) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 972880879511109688) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 13691224140) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 860290892316508172) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302001868) (lf 1062926485121449996) (lf 131957302001868) (lf 131957302001868)) (node (lf 3457393) (lf 8707836089169320017990) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022219) (lf 16644014200) (lf 129205167022219) (lf 129205167022219)) (node (lf 990904631520952460) (lf 882810540257738772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242064) (lf 7305793435686459179020) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 86321394720907) (lf 1117010368419266646) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796967) (lf 900825486912454720) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 105015306485810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389369917) (lf 945837291111841812) (lf 8389369917) (lf 8389369917))) (node (node (lf 99516339626117) (lf 1117015862554853392) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565801316508) (lf 9150548943038434689100) (lf 105565801316508) (lf 105565801316508)) (node (lf 12839492372788972978204) (lf 990907379560972370) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3440925) (lf 107757508788262) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939732) (lf 117659824472116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964745) (lf 115461539487826) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023655) (lf 909830483788398600) (lf 2023655) (lf 2023655)) (node (lf 3440975) (lf 129749620490296) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 837768495059386420) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 12818251812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 8707836057283482812428) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 113259361976336) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 1116998269026631744) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 882808887433527356) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 846774590507466788) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 7379508363183486566428) (lf 14563942549) (lf 14563942549)) (node (lf 12953559201) (lf 8855401038958056620110) (lf 12953559201) (lf 12953559201)) (node (lf 1843423) (lf 990868890009567240) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 972870983906426922) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 112162668904506) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 107764957872136) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664420122824) (lf 1062958370958917640) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539287) (lf 990895278289190972) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 981883680853753908) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834460741651) (lf 118753631862820) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 765693304271880212) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728588) (lf 7527172381168909221904) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001394393267) (lf 123158724771912) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711950553) (lf 107758515519556) (lf 16711950553) (lf 16711950553)) (node (lf 17248952545) (lf 891816085010481188) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 1008918477186629660) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 1117010363385823316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 107756703219720) (lf 942187) (lf 942187)) (node (lf 3473723) (lf 972875381952938034) (lf 3473723) (lf 3473723))) (node (node (lf 15100813469) (lf 117661166649416) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921925) (lf 120952655151112) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8117513256112264724548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 123158993854540) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 1008923976489680950) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 122610311200806) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130777) (lf 7305757411287486660628) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161207443) (lf 9150512881256066826256) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 1117002667073142856) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 972886377539240006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 115454224498724) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 98967723868206) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 1080987070233444438) (lf 113812943986823) (lf 113812943986823)) (node (lf 8929278100447367282850) (lf 97860293378056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 909834881834975288) (lf 3293509) (lf 3293509))) (node (node (lf 10773348927598900822020) (lf 13825441870) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 76972189941772) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 801717703244398604) (lf 7584211023) (lf 7584211023)) (node (lf 3178869) (lf 1062960569982255178) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 963865983540953134) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097415308) (lf 81370236452884) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248952557) (lf 7969876222341210996748) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787525) (lf 136354475565176) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 918839885421969472) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 107764957872184) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 7969939277134040809492) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 98966515908636) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1117015866581385292) (lf 516151) (lf 516151)) (node (lf 121510733389981) (lf 1062964968028889170) (lf 121510733389981) (lf 121510733389981)) (node (lf 3359007) (lf 108857020432422) (lf 3359007) (lf 3359007))) (node (node (lf 270363) (lf 136351522422836) (lf 270363) (lf 270363)) (node (lf 48933703852041) (lf 105013292728328) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081639) (lf 990895278289027080) (lf 16712081639) (lf 16712081639)) (node (lf 3244369) (lf 1062970465587003448) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 1008911881727377460) (lf 1974417) (lf 1974417)) (node (lf 62127843434569) (lf 107764957872164) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389599317) (lf 846758097832935444) (lf 8389599317) (lf 8389599317))) (node (node (lf 11745239183) (lf 136349106503696) (lf 11745239183) (lf 11745239183)) (node (lf 11511308769138242404404) (lf 1008918480139419720) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 945860937725395004) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958079) (lf 97861903990820) (lf 1958079) (lf 1958079))) (node (node (lf 14496743572) (lf 819740899725983772) (lf 14496743572) (lf 14496743572)) (node (lf 581699) (lf 8855419053356566134862) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 81367618715656) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359023) (lf 7305793452179133595690) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 136351925076026) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 108858027065352) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 115454224498696) (lf 7315742763) (lf 7315742763)) (node (lf 3293529) (lf 891820483728162884) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1188959098322862084) (lf 123156980588590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929061900174174208146) (lf 1008923976355463220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020455122562727954) (lf 129755190755364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 6936777493816350752788) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 9150485859658302554128) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 8043744296414825070664) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 1004418178778546244) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 972880879511109668) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 963856087936303132) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649893058) (lf 1117012562409111636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 118753161674760) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8707746006181656166450) (lf 3350935) (lf 3350935))) (node (node (lf 12953329809) (lf 136352864600136) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 860268902083624972) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 801717702841630732) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178861) (lf 8707854102468317904964) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13624270987) (lf 1080977171206242382) (lf 13624270987) (lf 13624270987)) (node (lf 3825639445) (lf 8855301948771138011194) (lf 3825639445) (lf 3825639445)) (node (lf 46734814781461) (lf 860285396771553322) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 7969840197942238478356) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 123154966675472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 8855365009061525962828) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294605) (lf 972888576562495562) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293453) (lf 972892974139195428) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 112161863598126) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 1080981566635507798) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 1062947375842476040) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 990899676335603768) (lf 3227975) (lf 3227975))) (node (node (lf 10846928735012479320070) (lf 16643981396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344237589254090412032012) (lf 990868890211549196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 8707664920497642422284) (lf 16175194343) (lf 16175194343)) (node (lf 3342709) (lf 990907372917112912) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 123156242235408) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 95665833803822) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 990896931314827284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974963) (lf 8707754992490189996044) (lf 974963) (lf 974963))) (node (node (lf 7526974222789667537028) (lf 7084252365015470014480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 981890277923520576) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 12818448440) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 3758407716) (lf 909407) (lf 909407))) (node (node (lf 1499287) (lf 109961632350236) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 963883575726997582) (lf 1564855) (lf 1564855)) (node (lf 123160135155868) (lf 1062972122370768988) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178789) (lf 120952453726246) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 109963377180726) (lf 188431) (lf 188431)) (node (lf 14564270279) (lf 14965571592) (lf 14564270279) (lf 14564270279)) (node (lf 1892553) (lf 107757508788232) (lf 1892553) (lf 1892553)) (node (lf 3162451) (lf 7748515319844572790844) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221601413) (lf 688195) (lf 13221601413) (lf 13221601413)) (node (lf 32439284424723) (lf 1008916279773954100) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535388905489) (lf 111063492804644) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724936103172049240116) (lf 945837291111481364) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 11745222791) (lf 1008905282241593360) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 927851480038883400) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709622509769) (lf 1062954528037240892) (lf 123709622509769) (lf 123709622509769)) (node (lf 8658067569) (lf 107756703383588) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 7379562406379015110684) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 1117015866715603022) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 81369229328392) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309875) (lf 891806190077001770) (lf 3309875) (lf 3309875))) (node (node (lf 1826959) (lf 113262583201856) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 122609103093768) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 972892974139195400) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 909834882237677636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989885118226438) (lf 109964249694280) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339638579237) (lf 864791189650931766) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361344659) (lf 12818251814) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 882786895388934164) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 1008918476381323280) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029098) (lf 1008926176720928840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1062957277017636932) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 909834881834975268) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 1116978477548601372) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 15033401428) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 5369020424) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1062947375842721842) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 117661435084876) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 105012756004876) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957302051044) (lf 76971182948364) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342701) (lf 972886377069412422) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7453250302387237781643) (lf 119857706909780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 102262903570490) (lf 3557072917) (lf 3557072917)) (node (lf 5973385285) (lf 105014769614890) (lf 5973385285) (lf 5973385285)) (node (lf 16846250203) (lf 882786896194338836) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 8043744265628499492880) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557187765) (lf 981896874993287244) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398229021) (lf 115461539381328) (lf 51133398229021) (lf 51133398229021)) (node (lf 3457297) (lf 891806189405683750) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 11677958190) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 123159933059162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 111055640920072) (lf 1941733) (lf 1941733)) (node (lf 3490121) (lf 990900775847247928) (lf 3490121) (lf 3490121))) (node (node (lf 32438747488267) (lf 14362312790) (lf 32438747488267) (lf 32438747488267)) (node (lf 130306960629963) (lf 105013292859412) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 76971183112204) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 1062970465587003472) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p28450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a2231c34308c50dfe19f837e895b14cc25644ab8a6612aa254c53309510a9618f82a485530c7c154425983ce0962129c1e704a5095e0f382568433079410c4381867e0e021bec33f06f90de619f837886f70cfc1bd43c786820f1a1e4c3410791119e1a18466894b14cc25244a78a66129a199c31b066515062978540a23717e480944f38a6213ca277c53109dd13b629884ec89e314c4278500d8682403229fc52f0a7d14f6297853c8a8714bc2a150f383ca43ca0cac1e703291e0618f8780a23300e41a747418ffa1d0288bc641069e1dbc3fa5115844a01d410a51138e0e1fd23bac5830ee93c460ea84cd02713a0e05f80bb00490d3e19a834e9c9b3934236848108fe3a02726ce4d08f211d47414e4d9d2e12247e6446586861192724ce491c9a12247884e4988f211d47245111827e05a2887c4791f9d1c563b28714a21b051433c844d09b117de0e881308beb17dc2fa856e9a5f0c7c08f82a48ff71ff43fd4d21a21a34bc0b081631a4134be6a1815d1a5d443669c8d2702be365a6e0c335007203fc6e0834e88cb18c423243718a66196c1b884aaa2170754266813488cb03d423251098682172c2b75107807a40fa824c03f20910b8618e82e0a20b0694881c1af02610d7e1fc835ea20306b40dd8130a1ff43ec0e481af031d43f607584668487078c12150fb839204c287cc34301d6119287bc34308c91bb63e686eca05f074409c47d5867e0e7c2c8837c8e6f40bc39b46e58156088a312c5890c4a0a6c2a881fb0dca1f52171c31d05c543d60a58190a1e7172c03e8216a1e318042fe856ea1df078403282068a8b1b3c2a250eda1da43bc70c83d91c6143be87690ef07ae386a877c3dd21db389471183ef1c2143ae1f583e707aa3f02874c12109511cd619c85b90e6a438a873c3df07b63f5a872c03521c1438e0f0806b040d43862ba83508edf1f343b750df834a06bc09c50dd81ba00dc13f8479208a410e82180fe8e0f1f3438350db8c36185435c4dc18ee21c263ab87089b4b370423a8da48d0b15742af8684885714bc05c842aa1b30c6c36881db0665435e3688542a1ab1fa43f38610a1a717c418c80ab0441434619a83e50aea0d32867c3e7019a237a866c06520e9432e2b9868d0bb143262bb85b703c201948368205218f1ccc38f50c38da2430a39ec8010e7943164f085d11411430e29781db0a8943060e890bf8172035285ec57b0ae63ba209dc5730af23f2a09bc137034e04ea85dc0f508d10a8618b82a0a17300bc1a690b780b242d63748768a16700bc1a6424f804a406412782a8a1633f1c1f98e28a15f01cc1e250ad829a05241e250ab901e1cda854c1ab037a0352853c1d3214b048409c40a78b861812051c0a30026029a851c073078d426e8508fcb21363efa850d0a107b60f6471650a19fde0fcc710509f9b3e36f41ec8db0a13b066c067509b87c20f6470950398a6a030c81c509980e60f2284bcd9f1b7a0fcc6965095a12a3f2c1f88e2ca12b0fbc1fa8e12a12738ac7ff83f31f9142462bf908f8b7e1782846c03d01ca0092845c11f03a604e2844c679028a0b1a843c31d0d0217d435c50858a620c7434186b8a10701041ad41958c6203d412a4193832606940ca508184da122406d810086d7162c026836aa0fb07b4829c05b209b1c84374c8030dd11b8e83e85811eea15fc7ca90530e4e1b8c3b785811eea0cd4763803b0ae2413283fc03d0306044283ec5811eea3b1c01d857103d941ee024805ca0f31f6439150778d160fd42ec507580520fb40668088a0e70f3c7c550718aa21f5c40087d0a0df1a2c2438642a0db077401981eea0d716d42ea506983ba419e13d81eea0cb16dc2ea5063839204d2830c09d02e205e40e0505f8ed61f663fc87d8a0bb09ec82dc68d0c8541663eb85d4a09b41341a650578ede1b8c82ac72703d9414e1f28f8a8dbf1b7c3f986428f03197c09582a88daf1e0436b90518e3e07b2827c78110021d9a826cf8b072636121aec78110021c7a011c02300260d72825c579007212241a85049880e0d7a823c6170c261ae2822c57b04fe07ba821c7250e0b1f8438246f18f0220043785041807e0d6a81fc071013940f62978544a06b19bc2edc6710d71175e1a090348a93176c2a485d6a07716d41ee85d8a06b172c03e83c681cf0cf41d0835c800f001c002903481cb039c07281c0a073180c2154359867a0d6281bc051004940d63118242a067047c09847318a6a10aa372c6e50e6140c63508611101a40be40787e2a05b20043c0502b867a0d7a3b9c6d70ee51cce4008732a053007c08846db8db61e0a813c12103811e9636f87a48eeb10141af46db8db61dd2812c7850ff21e8a3c4c33d06b91cd61d687890e69408e2ec90218f0220043eb501f8d7e1842396c8030e59407601680291bbd406e07481108f131b8c3c4472b90021caa37fc0eb0221179e3f486fe824b049409480248bc7179c2aa85e2a033049c0918024a02f047408d8024a02b02ac06850138a620ecc215432b86260caa808c1c9201f047c09c500d829205341e44f9b87e63e6a7a3c27b1d9107b60ee81ec84cf099c8068f4684cf09c4133500d84c609d47574f479e8e099e133827b1d593d1e75e826b1e8d402e21b8af4a01310fc21888eaa00f10f42198ac2a00700fc8015005807a0442801c3fd06bd) (q (ReplayFast.packedGroup 6 0x7040799036a393055c34184eea38f1b2c33951c5816602d401251c3827e470633b82c683b7076c3f451bf83b240f2405c509101546f62be834e90170bc44055019a032009412482a8a3771f9c388508d80e2079484650c5a18a28128dcc50109f62d7a8dbc12b09593f0687687fd1f820fcc7f940f381e603bc0e0517382960c0c0c54b43863a052c0e04aeb8a2a150a489c0c10bf245ca477c14b05c5235e46b88ef15d610ec56348ef8872110c5a148d7922623bc21b88d6a36b072c04c80b501a946ce10b822aa30b08542fd9184a3632e14487843b167d46be30180c3085946b681c80c30c0643cc11551ab84b6466c13351a98e9a1d6a8d3c071234b170410a515983861afc0429158a13b070c38087132139179e2f380cea347011c0fd51a1836e0aa28cfc5c9042d467633a8692a31f463c0b4519b81d209428ccc1210955452e1d991948f1f452c3c75197822e19343e851958d461a9c8c9c4f1232306c4398518f8e261d42405c13f0cee202c0b5518d807a02728c5c1b109e146260e79152a30f133429f5163863a458a8c2c5cb0e61460e2ca837ea3031b3c8a2517f8d9e42ca8bec4cd218545ee08f8134a2f3053428a8190a2ef08dc2f151758392063a8b9c36f085945c620185e2a2df073c28c9152a2db0cac0b5916b8e261d828b4d13f069d45662e89158a2cf04842564147828e052401245e78bce1c5a8b2c6570d710e9e1d3841f8be6107a8b1c67d05c2458631586b8a2bf17cc101515d839a43d28adc68105c5456605585f120dd44be17b912ea2af1abc115515583fa434a8a9c6cf0a8545462e08212a04f14cc813514f8d82453619586930fe61d6a89ac1092269452e3d68490a293130c85247038fce1c0a8a3c1cb013242fa8a2c1d50a85450e01f8358a28307bc89fc7290ee144f60db8130a2771a0c27951398156437289bc03d013d437619590dd019d202e34987158e2a202a89ac105004944ce08f82aaa13b42740b551318b060d5a897c6c1065544b60e785190a8544ae2c88426a2530534278512788f23f12892c1b101a9448e0a0850109b719d426d51218aee447e8369117a0f21762886c1d90a85439e8558202a1cb055c34184f0a1c3071434cc6c70655183e34986990c1d43763808760a1af006410b50b980e602923f6c7630fd942ce0ea84cd20791c0e2f7861081a31c0c06850958e061842849c7a50ed942060db8138a0fb105c20883b30a3d41de03a807d0e611c6600787188fa3068c3e8506f819e183c381c7030fd941a62fc842ca0c315e488b505d86da12aa822c0f50c62095a40cc0110036044240bc5730d25205601e9060849f0c7c127462583be1892409c33521712046016907c901f15cc83748078af64172402c57320ed200e84a9092900314a488647fd87c2439a3fcc3f321c91cd6035873486bf0d041af46e586321b923f4c52f21ad1f3e0ee90dc8f9b0cd487047bd866a42ca3b2c03720890ec62bd9068865b00e484041e983ba07a2110c3130659080e18c822083c30784101420783c2081a102c1e104090eb619c83b086cb0cdc1b241fb83be07ea0fcc1df03f107de0ef81f684470c64111424586720eb20f5c1dd03d507be0ee81ee83c7078c122424183c60902194c31306510c9e1898326869b0cd41a6434b866a0d2a1a8c33506a1115619d845486cf0cdc1b34369866e0da2228c33b08a1116619d845888a70cec22944db8a52136a20fc52d083d1c2e3b2870a8ec71d943b147538eca1d4a381c7650e05068e3e781a28e271f3c38947918f9e1e423bfc7cf0f791c063e787008eaf1f3c3bf47298eae1ca237cc7570df11bbe3ab86ee801f1f3400747c98f9a1f223dbc7cd0f6d1e6e3e6879a8def1f3437b47a78f9a1e9a3f3c7e90fcd1eb63fe87ac8fe7201c40247bb900e1eea3c6c8070f191d36403874c8e37203c38d46e1901e1b823dcc80f0f711d2e407874a8fc31f843f947c78fc21f1a3dac7e10f691d563f087548e8f1f843a347c58ff21f123cbc7f90f2d1e163fc87848de71fe437947b390061eca3cac8030f291d1640187448aa320042a846d590021b523cfc8010f3d1a8640a86a0901b206435047d390221a823e8c8170d411c7640986a08e37203435045518fa2154238cc7d30aa1068e38d81a28e2f1c640d1470b8e3a068a370c717034504663858118801f1b8400746dd8dba003a36cc6d9001d1b5636a800ea0cf07742b99066a23b010481542c7862a0b1a164c3150591136629484d8891f14ac24744938a56124a248c52b092110862968420a01710f480543ab86720eaa1d7c339075d0ea619c83a888af0cec22b511583ca44523bac33d0ee915162978544a0930cf482450e98a6643a2884c1e5221143f61a190fca1c716e487150ad868242b2857c341215d42ee31890baa1330d0484c504b866a412a836c57720d9422618a9088a1470d04851436b866e0daa841c33d2105410619e904081cf1604073422b864208aa217c535085d08460f28210842b079410a421383ca084a801c34120050d6e19e835a89d714c42754357867a0d5a1e5c34107950f161a083c487870d041e144298a6a10a2213c535084d10b629a842c854f0c7c15342ab863e0aaa230c34308c10b9618e82e485bf0c7416f42dd863a0b7210bc1e5042d09460f3825084ab079c12a44698686) (ReplayFast.packedGroup 6 0xf6484c8c3e831f312461b8bff035606cc619827d145e315c687840b18a2063c3478161126928be2448039063a0c6c13e868d20b628bc51c87f505d6319a5f8c72b03f12f1e5cb8579186d2e5e2bd8ccd17f62e5c5e38bd7243e30545f84bc7984a2f1a60ac03b1829417e00a801f01413096244803b04fe07bc39387070ede412c612815b0205328e00c80a0984b0f340514c19802a007c04f4c0986a2417c2ea4bc79812487c60c803b178e303413781ef0e4a1f8423a8621100e495c6124bc7a43e306401d926d08ea07bc393876f06a20f3492b8c2501460fbc0c48c1e972f33345fd921f178e2e5c60c4bc78eea328c0638ccd007609cc0f787270e0e1bb493f8bc6a50b007c0524bc7a43e122493c8bc6994733345fd80c7243e30243ba8ca3174e11dc02390b70726327a60ac27f25052e5e23a80c70eea2e5c60a9281808e0e4c85b4ccd97f62fa4607827f25023332941c1ef08f203748215281818e09fc01b877503de1c9c3768baf24ff011c02b4ccda4ae337c01b877506420c6c906823918f62ebc30385b7008e07bc66692490e4e4954376843f00ad495e190831b0c3208e282dc4790c42416a5fdc31d063e496c8cd856504b60a045fd8be9043231ec0f587270e461bb43ec8baf005a49fc6568321063608e4303861924ae337a93fc775008e49ee063805683e707cc1008550a4af1a342db85d297f70c7c18e919b04b600ec5fd8cffa48a1fda5fdc03b063e0c748cd828104b6496c2ab85650c3a487c67f8bf117ce11d440381ef17f61c9c3b78d1586a20f342f24d0f8aae495a10cc31d0642086267fc31f063a466c140825b24b6155c2b2861d243e33fc3208475090618fc65b8d0f0d1a345420585e499ff0c7c18e919b04b600ec0f787270ede1bb4331828124b6155c30e855f24fe0e0c67f927b175616bc403861917a549ee1c18663072616bc30c8cb3100e342267fd21f24f60e4c23a8cfea4ff487c3ba834f24f649f6023805ca4f711d45e3527981ba03fa5d0c403174149de18e83210b820862402c5b7100949d683c85d4a477175491d87dea4e700b40f65271a4e200bc0148be8a4e32ebc01a8b928db71b6c122526f80221e22936c27504fe3022935c69124a133961c4839319c949a601d802f1735499e06d80dd1856487c624526580ca019c63d9217198d498e13a81eea16f00bc85b834e98e300bc63852618dda41ea92fc28b24b60a1292ec5530aba178292dc31d063e49660748258a4af15942f25255806e4732929cc71069d49363b7834e843301c410c4c27984e07b2923c065011148ee39481eca42f0c74190904d8b9601f410c4c718ee231ae377805c98cf1c1c0804c658b720912630c6d50e3e07ba62ec7a50ef1316e2bd826b03dd309e826805c980741340f6400f801e1c9a5efd009158610d446a4ba18b7e42623bad23b1806491c6308775008240ac923858118c11dd66139217079a491c630877518e210241fd8bdf18ca2e846138c5d04b607a25d0c06718ce1c9c37b8089019a2e823bad24718c21dd46358c2718ba096c62d8bdf07fa319492692518aee07bc83c903aa49b1dd43458c6a98b7316c613877518d6317412d906d0e461f6440252478eea31ac92383e318cd45068a08350a48b1ca40f74775984e317412d8c67249a31842be803b03de1c9c3b79245249a31843ba8c672476300c1f383cf17be3194927c03d030a42e2926c7752476490460152498baa1f7c39481ea8eeb319c91d8c03184e317412d83cd24923184020877507f2101c6388c6517be15dc62d803320da019c925c71f0e4e1c8c81686f70fb20914044843b0ba949261e6924798ce309c62e825b0afa00ec0f787270ede49161a683931741490e8b58168a483160488e523f80ce1c9c37b808aa47b137484c523b81f2483a91cc06b0b720eba91bc067011529fe17582f714fd48d60c4830aa46718642f1523183120c7418d830aa45f0bc44d5522d8e4a1f8431f522b881240aa914c0f90261489e1d08356a44b00dc07f5223874248862c08356a43f0c7418f921d81ea18c412c50418b020e84820521b8b02486601f902aa42f00b45d040e78082039a8f8c7d90bb1316e2db91f118b548563ec85d2a40b07a49028088a42710241ad521189ba148a907c1b9035604c2906c31d064248028a8c31d06424542905c0ff22261902904c183060d317662e8c26a40f019404551f1863a0c842d885b5043201f46324c63857e317e2db90ee98bb47c462e8c6304be317a902c6f30e45480e0c29004a40301c410851ff8b0610141ab4c6398c631848f2c1b9035647941d08138a3fb00dc8f751e58b0206e40d591e4a3f70c8418d823898c715f401d81ef0e4e1dbc8f98ba118be318c1c98c6698d3125487c4c63807615f41a791cf08ea01140248c6918c647e624a839f23ef16441bf51f58c4e038c22a51f3837206ac09c51f1863a0c7c12881952336035c6348c0308f209fc01b857b23df410c0f751ed8e0e03fa8f5c1ef23d319048f3c7e10e4947963c480410261478e18a86770e35437636381c721b947863b1880ca3bf2b94561843b11a945863179160a3bb19dc34951db9cc609fc76251d98d9e44328ebc5f1088618428eac1d90a89474e0d784f2883f02c420f51d180ee01b420851cf805a15ec13a91cd80ba472e82681eea06f))) (q (q (ReplayFast.packedGroup 6 0x1cc2954c0ad087617bc21052a780f6138c1e4514180764502952c071042d4a8e0e68332a543188c121529f8306441a94ec6ef00b54a6e165830ca53300543c45297805641ea94ad26f06f54a4e0c1918ca5230e0c3c4528f88f21902946c5330a6a0e6c1bc51ef806e03748f7528b88ea33b2944c0f922014a1e39586e698c301c410a447188e20f5c63051cd805a011c8e652138b0600fc9095285807e1e22941c5310a6a0ff4857528188da2d3a93fc04718e331c43de527784aa0b92936c6210c8149a60238810a4cf038c0f15257883648d2929c15b0a3d31d60238c74999b14bc2988ccca49b03a412b524b8b82177a922c03303d948f620090aea46b01342c58368a45700fc2c1922aa4631b743c28c0ca43f0f642da87a30f4a1e143b683af00061f328dbc52f0a62101c28d516d880a457e2c1911ca29b0f6c1a844698a6614c429a83c50786007c2b28468a24b14c429a911380fa172c1e550d580320272687c5330a62343a183c2cb060d1fc601d87f0a18f0fc41a850bba226190a82ac0b122bd1c6606e86210e31410e37986eaa04b37041105023808e204a6e0d0d50ebd34d629985311a2b03ac2314d0f868642ea666c1870a3d32fe29885350b7e0f0a65dc68302ae0b8a65bc6c10cea4532604c575181132ce0d2912499631b2c8864c8f809a07e2643cc8704d609b46994c879a6a09fc6a44c7980ce16d492547058b220df237ac7050de931de37b905498cf0b2c87947a78af64a0a39fc7a70e7d30ce619837c98c3135c57f4c578c3217042f04c518cb615ba624c5bf078d30fe2e583c8811b0fb4066808c986710646064c2980ce0f840444c258d921ae260fc14d09e53066005805c982b0b2c12b4c0d80ce16d41f08244980f49143d44c058b6e07b486390ee97ff04842534bfb8cbe46da5f3c0670b6a0f84811824497cb00cc0168d2897c700f494281108e5b1cb43904bd989ba43f25ebc57d007607ba0ffc261031e07fc6448c0f006e09a406d8b930af6188c0f78243178f1cf438f4b93831e0a0e6448775051e325a0ffc28304c2063c3ba803b0afa07fc5f18bd704d2036c5c98be4974b44bc370875897270a3c0f7871f0e561cf4121854d03f6011c5c941ff83fe120c0ff84892462307a516c1c522d907fe90681ff180a48345168c7683ff15f401d81ff180e09fc0f78727249a2e941c98c8e83ff09ac0ff4ba188062e5e30c909083ff2e5c3ba831d064226c44bc823f03fe15f401d833503be07c46304b97863e268a516c57d007609a40f780db208512160718484944715f401d81ec8fe3415c1a844858c4e115a141c261031e0a0c6438cad181a2f9c01d857d04d207bc393876f090a32fc51187f10f99288e2448c0c8fe30f946594485981a00ec2be8c8701b609a40f7871f0e4e1dbc5d5927718f20cd43ba81df008e1b540358cb10b7e12141a783931965121623b8485196e288465d428384c2063c0d581b314462f8c0c5826505061dd43f8828f17c9288e130818f145a0a0c0c78c8904ca0c749068a2318f528e614782b8945b0a0c5164a2f8b7e1792516c31d145e2e5c6038265145a0afc51c4b9784f22632517ca2f0912301a517ca2f091228e253ac2ed130928e69068c04945f099418e8a23857e260a3ffc7630ffd09860c78c3704c230ba510c401247924b617b89b89187137460c846684c32f6413088c3063a0c6c4968bff090a3052496c31d0636060c18548c398561dd4147831d063e30cc9068c29057e266a3f8c31d063e0c6c5108a2305d624b2130c57918562f641308bff0fe20c7418d825b04ba482461947f18fe200140058c4317360e4c92947f197fe2f6462192690eea0a3c31182430e7e1cf43d3876f0fde0d443f883e307ca0f3c22b8c5118ae30fc62484dd17411fc61e684d50c8613f462881850a4509866158775051e036c01c82610fe203fc6e087050eda0d44621831f087e230a3f8c7f1188524d62a682428fe31dd40639281173508661788a74831f2e5c61b8bc717b2063c10c925b17fe00e418e831f04b2035c90f8c4908ea096c3f883cd20961dc438480fe8fe32e5c90f8c490c422f1c5ec818f04b630dc23a821924b62ffc18e831f04b2005406b801f007228bc3f88c571742135422b87a90e1224d23f8cb97243e31243108bc717b2063c12d8c370432496c5ff831d063e096400a80d7003e1fc418d905b101e3092517cc4908ea30fc517876d20960f3c6214a2f80721c1449ac10102b602923f8c03908ea1fd4383876f0202412c0ad83cd0149086690f8c4908ea18842b28557043230a43f88c57145e24d41e6840b0806314461f806b0b72135c22b9025075d28be3f88c57243e312423a862104b600149338bff050230cc517876d0fc2190c3478c510816343a517c5650aae312423a8d14926b18642f047f18aca0864614921f189211d42db87f1000a499c5ff828118661a345fd876f14720d423f8c565043230a42db921f189211d4310825b145e2ffc1408c330d1a190c5fd87f10f4e1f6422b90cb09aa0f3449a4a2f8aca487c62484750c42096c51787f518ce190a517c621145d319e18e831b0d1a1a2c612cc33182b48d4628418fa43e0c7418f831b04a2466c12980d70612063a517c76f145e0f348254bfb8fba176451cc3e5188528be23b87a70ede115c82584d5126b) (ReplayFast.packedGroup 6 0x22529d8c5fb21324daa9d7c04720a54eb6023857720a700b482981eea757108c05353a9a02e04e235ac1e70d693c6602480471e314e9e9c284aca74b188431f537f8c624dfa902c06524094e8e01b8d3aa74315dc0f7539f8aea42f29cec049008e3c5a9ccd399137537063638dc121c14e6e26390a4a733247c17589aca72f07149b95395826204dc09084d2a7270bac4d7539181e6118a9c7c017004202929c6d00715c94ca674c84751d092aa654593291551408e2be90229e6b1b1c1104f338afa4c626b2cf331aca0e4c79a538b82160a2a9c4c56d08c2225c4458881104e224425984fb089a40029c3c3b308511fb6363860d0fda1a629c2c1a7036e03529c1c5bb21db15fc2f04fc1867e0cf41d14a858cea050428084d88e2b1c54349496d970a2cfc21b8ae6927b25b417682f7127925b64b682eb150929ce1ed8f80919b227446648c5835e06dc03f90168ffb43b47e087fd07ea0fc47e142ef85de29ca44fc74d22f1013602681fa913b227444f82f1118944a628a9128913b0bb417b889ca70310d459e46b58d6a00929bfc0f508cd4df613a92fca6f7042c87d53798a3e10329bbc0f905114dd6343871aa6e7192c1588328a6e318e431d88fca66f0ddc0294eed839e40f26abcd57071a3bb2924c5b72491499e3119266a64f1ab435793368d6b1adc35a80ed264d4dbe2b185690c094db61ed8e86a6d702e421443298d8a0ca280cc0b500a5049e09390189b5b36b46dc8fc707123f7a556c581268529de2c98378928b2ab44a282f114ed093e093824e94cb0acc53244719fd63f1c7fa84711ff52a6e5548a9b08662a4a8b5d16b02c94da62e183c6a6cf1adc35a936580de01b40e044918022004c0624363809e0df20cfc64906c6067c24853638b8a08529b0c079038146662639198a6a7405c9a98024a6bf042c87f535d82e202929adc011003202929acc01906f94d5e2e28212a6ab1e443b05353820e04c29a8c13d05c94d3e2af85650c094d360d384a89237246c48b82eb1305246e17982e912354d2e3a882c6a69316ec2ef53478f761f4a9a2c507231f45e4178813f231d4d0e2c685aea55f17fc95752e3849a0b827d4cfa925c63e929a0c5192219247617c891ca67f12a4252812906f9212642288490add4bb615892ec828b19e40a284d8a67b281c25a89fa884310e40568420a67705340c6533980ea0852577d0f709e52b565778ad50c76290258ecb1d0c76291a99bc4f3035e12b2210c11708411c5638a8168a66b18f44cb442186c619342105333829a145c27853318596084a997c085123d4cb608b848e8f1f0bfc12c828888431e3c21046d980b61ba436c52ff89e213ac0a890f69cb7396c97f419f833e10828e5d1cb00ad4cae01d8350a6434c846de5329886e2a6a993c0f103814c966f18c8f1c1d4c8e3958c8e825704ac1554bf197e21c7a3abc7570fd53d0623a8f40a63300ec98c5215a42a1c8a990cfcb07123f82647c58b191d4c7e2218437115d4c767b88d8107123dea79fcf391e7e0e246b4530381e24c0a98dc7bb0eb518d631a8550a633415c8e14c77806631dc9234fe79fce37146d783871b4d3f9e7f38fbd071e3f527f3c389072a3f9a98bcf1507123c620b7c2cb051105b60b6819702dd4c5613f848922814c4e279851ea6230b2c185530f9d7e352c1c98ec4a5ff38ec1368eb2a5cb01bc97f4de1a5ca3ba41f38de0a61b4c3498783970722353a987cee1072a354a986cd571de20e4c772530b9ab60e4c77a530982ae0b92194d30906514bf66a992fd1dc14c263ff866ca60f055c0a6830ca60b014424e837ea6070b3412b46e78dce016a86ac01121a94c061318eb6a5ef4bdc4d482ad13893b0675f8ec11a954bfe0bb809ca5fb0e2477550b7809242da760c3891d814bee0158d4ea5f30b4410b52f7855e0acc4ce52f581d20952979c18901454bc64c689f90c7227da977c01f01394bb6325866ca5d724a417589b8a5d3100485152e7a5ce0bd417489b8a5cf26ac17789c69c1338241ec8e06a5cb0f941f68ddca5c70f6c70652e180e2028296fc18517c54b7631e92db8c76283a080c101001a022a601c02d180549262bb924898f30f4c63c424f8ad6093a82dc27d20b50236014808ca4ab09cc92a51598882456289cc1c722714b3e23f92cea57b163495e51418afa45028a6c0352299431e01a90c6874f074c09840b181620e9a8e1c57d25b5049e09382aa97cb00ec5f2517985e2470a575c1cf15d544be0e2912ea293073c8bc47f983aa45223f4c3350ff1075e0eb87e88ecb07743b25069817241a296dc03b06994b660f381e525af0c24187814b05c94b5601f83fd21714b4e03292d18b6e0812967c579072a0d3a966c4dd07914b2e0728110a5930edc05e8428a58f16342c786b89473097c51c52c58a2a46228efc90d23bd4b0e0e7853ea58315842ac85ae9f7701441bd4dad9b5a0e4c1c68fba9b5b36b41c28da2a57f06bc0d3818c921b243421c844316792436475843712194af62dd857f0add4aee28b8466a013013c0e048dfa012237c21c8af4a5734ae4486843d11bd4ae6221843f16294ade6b48d2d1b7a43246a94e5b84d609fc72d4c039806015a95ad16104ad4ace29a80b903811e8e3e287a2a56314ac5b852af8bf615ba8a5c5130766452c956c543034a06a427892ab8d5a)) (q (ReplayFast.packedGroup 6 0x2e7401d90d086971db43e3834b17aa2f3c1f2848328610d2e3b387730aae15c4296852b005e424c1a5847f0906122468c8d11184231a4a108cf0869715c401790930eda1f1c34f8529033a066434a943b0696316467e8d1d28361114285850d019a1a3c0b291bb0c190d2e017876d0f8e1dc43948767205a0f94a1594310696314c6108cf9018e03348338bf7197a01cc949543b8eda1f1ca1e83e5286250ec629543d8ae200bc8498c5919fa50ee13f909ea8730a3c95054318a5250da67ec3e319f9424e23a909299fb0f9c1e78cfca1270d3c849845099fb15542bf8ca99a3a2ff467e8a211a2d1146294852b0c42114262cc57f18b10d2e296844719520d2a229c5550afe50c46708453079a0fb41f483d317d6336c82dccc900e62884974909919aa138c828879f0fde50e40c281891822416c657543980e615549748a2119aa426427190510f521ca42bf8ce118723f0c013803d182209fc9d0541983a24aca828c621171a156c2ac85290a56116422880d701ba11b46088cd9007a0614012809f023a04bc9594453a862114c603ccc3071a2ec23d1c5290a5618842398c070f461142603c5290d1611cc2854453a86230e42b8943919aa4144608847904fe114c01b8c06a0a350c4a1c8cd50afe338461c8571176200b4a1d8beb20a200f431085290a5640b43cf942b08a23324239941919b550ee01686210a5214ac06691ed0e3e1c9c3cf86f708b200340445439a8620e0ca1a8cd9072e2ec2a1ac5570aa650e2a18c57f07060e4c1c88385286250d45e685570aa62e745db803b0f9a2f24a1cc49506fe50ce00d90f68f9b14a429584750c4250cc3e654378d16142aa1ac57f17a950ce8498450a8630f945ea542f819a504aa16c06d00e61cc2a15c52d0a5216d41d447b58f6a12eaa14c0670755509e0af850c88a714a429580dd08a5509681687c0a52316040209290a8471604815542180920d9aa0fc03d2831506e296941aa83b00f40c293c4a837470c6548446888b14b42225419830a3f0aa0bc627048550562da83aea82700a402d541187f64242a07c39d07f24daaa06c4c900c1502e34685730ba5502621d8a4aa80f2f7c55b4c3f80fa30fa2d0c1d50a7d165e2d085970add5016353842ca803005c01080a09cb3500413f826b1cb1500e32d84aaa33f0b4c8cf54019c7209b47584ad5a2c2094a51ecad50c5a28f431c8ad2a3d715ec8f55335880a489a316c637266918a631686290d714ffe2398ee29df311d477c4e418906122472053fd960e290c31c8b04888b470c2228ca98f2e1daa653cca9194e07029fdc57f0b5d1946328864f0add4fe62e092a48d331b3434c4f919f2211d47ba53f786da41749fac1b708591bc661486f118194fce32a9132a35b46b411c50bb86da46ba34ec69d0c211286250805106fd018632984aa80bf0184000805e865b15e4196862321754fc618188eea7cb00fc9f0c5810f114d062df83caa5b3165435c52bfa58e16ba8d9c413081e1f962c18788833f12d40cf45418d96133c2a041d7821204141908e830382052489a41cf83ae08b428c81cf0a861a9c9f081d70fca45bc9f292bf099a130c267832122de073c2978105025a04249f38e83168607040a4802500a608ac8d990f320714afe0c9818d257e052c9bd8308a583013c1bd51b58be24fa20ebc7e50a3245bc0e793ef2682075c35193f1258246d465980d50322063405992d922694fc60858cb303194fbe28c916f27db076c11c53eb838e0caa39bc5f104461cdc9f4c6c30c214b061a0833d0ace15642ef84148fcb14640ed92c0833f17bc36186110fca1fac3d6819ea5834f8426684cf0132024c04d916f039e14bc11c93e9258204c49f39016a7d30c84082812d102a4f9c9608e82a7cf158c2ad85ae833f1e440cf53e586820cf42b385590bbe10329f1c55f0b5d4f8628c92c2a7bf154c2ae85dea1bb10ec86e44218bde10828d9ca7706f23eec1bd855d009e2d0c8d953dd86f20dfc027873094eb260c53a899886b301041ac53db8b8e0f0a9ecc5bd0bbd1a6618292a2832f1ce4855874d0eb20b240cb8698a7af075426791ef8d9640f2081c57d08ee47ba07ec103000a03f25cbc3fb172d4f560ee8047001f003c0f4496b85da25aa9e9cae915160bdc4a5505b8ae6416a9cfc5cf273d4b3e01792cea3db15dc922412b8cbe04aa36bc5770dad40de19f9036a13703748f64e25a13638941f283ed07a638429e7d3cf27a34f441f283ed1bf14f466ff83f31ee14f3e7c78f7907ce38129c9c3d31edd48160199204a1730fc41f18dfe9f87100485c4921937a4e4c4904e259c4a0f541f38fc29c4b386c1e78e24a79b01e416b80f102b14f2e2c68604a01743cc2074b15a0162c54805843116791f1628587c50ed54f261eb8e2089ff13fc5a953c788f2385271fc475091238fa9e2c073080602929e1c3db26314f06241835098cb01ac6324e99890211f42368e989d573aa423a8eaa810f01940af8086a77f405c2fb516988ea355289fcbd70afa00ec8b44ea3808e01247514e659cbe11d4732509f97ae44fc8e1506188ea41826dad09f079e0f946da53bd805e41829ddc48908f23dca6a0d3bb1a7611d46a053bb891211e46d053b98c46190a9dbc6210c854ed677184791c71300e0238c02a2cf459c269538da71a2ada9d9c86f087a) (ReplayFast.packedGroup 6 0x111426e84e1088e1ddc5968ad9084615c43c1843d16dd1e0e295888b0696149c2698651184915c61a592270ae11dde27184dd07820d2c293853906ae14842128591260a07042b8cb8d0f8600bc5c445218b220de2223c55d07760de2222c3c10a5214ac56b843d087e2da411b88fe87830d2c2948527078211142b88b8b088e0f0c1e4801300ee1ddc1ad8b8d0f0610b459d853915be2c4c21f8907039614823c1c5290a4e1a9c35685f9257e130456f8b13087a2dea3bbc4bf0a35111e2b8852d0a560f341fc840117d61e0c1c1839f19862ec40668049088e1ddc1b3478387f215c42008445069614b4294878317be2cd45bd8adf0886241c05c81d1171d2f7e1a58529098216bc5708591180d1e0e2b883f908021114261878317d52e2e2b8844507820d2c0d281b100f60f241e583f908022fac5c58b8f09861e0e29482370f06241a5c7cb8f09824d0c2d7859108592e3e2948b7b15be110c85f890697172fac29484bf176232cc5c545718986111429484c715be2d4c1c984750ae214a456f83930a522b7c1c28bb695c7131c56f4ae1959a2b8c31b8ae0971703344834b3b893a10940e0486b89862d4a222c4c308891f0e2bc8b8f17120e4c84945dd8ece1e7c24484510bca345a222c86b06960f0422287c309c2137459d848908ea306c2ee8d17171606142924b8b87ca2fcc1a0886f0f3a2e2c5ef836d274d2f7e55b839317912e2e8678bc88bbb2e3c1a08527283a2fcc1f3886f0bb92cee1a583c1088a1f0c57c8b0107ca2cec2638ace95f30d2c2f2486b86960f0422287c309c20d0429383c721462be401083e507ce2ff45c585dd8f3a411c2ee47c389c213741a0852d0a4e0ffc28983b310ea2c8c5a0848908ea18dc31e8d17171e306c59f8a4b0f3a1a343388cb9258e0a04319856e888b138426e83c106820d2c2968527088a0fe41ff851307662e3466a8ce110ea2c8c5a084790d1a1e7431b863d182232bc59f8a4b050219c431985dba58e15ba222c4c309ba1f0c222886b15f111163e1834b09ba11149138cd508f230445c684e107820d0429383bd17be31cc2ed803d18b22adc86092b898e74ecc43145db86821e7409284ad0b22108c2ed85ae98b30d2c01e8beb07da17946704bdf86da0e0c1a5852d0a5214ac66a8cc30c4211e45d88c1100920d9c3bd87790dde1e9422c80e31916079c3ce84ad024a00f4a178bea90d70f041a0834b0a5a428c43a8b3d200e1104475839f0f3a4e9a3e1c4c7088a138c27084dd07820d2c1ab8cd508f2304443587c315f121ae5c68341099204bc8138bb1084a459c661879d071a218a3e1cb8d068214b429390a310ea2fac3ce886a888b138c22287c290d70fb48238ce08f870d2c2638b010a5a2c8c1ab8acf02422e3421f941911ed111627083c106820d2c29384bf0a6e130428a8357171a4afc9638619088a2be443585f922ca15ba222cce107da1f0c5f543c1869614b42ae85bf18b213741e083b90776138c57c844517be12fc2608abf087e16bc11b88e497bf14b4591444598e62be41f683e5069611141a584c717be0d5c0e88b8d17d6034c81344458aba12fc260835717d633542d78479182208dc2224af98a5a2bd42608af115f618dc57c4c738696345c9138ce10af22cec849802f17a92cee1c98bd496732ce431b8b3a98b314b429484c3166a0ed428d4c53892a1374966856508c1314623e8cda98974abc213842d00e603040124c418d9614f261ccc21090234623cbc47d090e30723bbc7970eed305601a83ab209e0d321d6c52d0a5201ac2dc83ac97b714b4294852b16ce0db459a47c3846e028a3cec65718a10d2e2c0834a8f3350aca1294308f2b0de45e68571892a2f22287cd11092a3462229c5290a2e146456f434b8aaa0d2c2878453079a15fc67083ed07a6416c5f544538afe143c1a5857119c2114c3ca871f1872326413a81ea8f2b1554816879f285633240398a2125d210041e48cd509c64142229c34b17d60d2c67084530aae14b43ca84470f3a1be43948c39006641b43b2924720ce096c1358c1118fa32bc64580e918291e561a587828f272f9c31e906c8a1f0d2c229852d19b615fc67083e90a1e2fac3c987dd0f361e0c22347938afe338422983e90d161e8c66a85710a5a14ac2ec854b0f06111c3c987990ee61f1c1b29431198611f46208cd88f0703345d8450f8696114c2bf8ce119b60fa4345852d0a521f0c664840d28561e1c3c187c70f2a143c223815b018e028a3e1c34b17620d2c66d857f19c21a2c3e1852d0a522824501c9ef2296280a3e1c34b19b61554851857f19c20fa43d18cd50d16114c2958bdb1882336423e94310f861ecc25d4c41873e50d25edc5550ae214b42958cc3235e0124630836718fa1ddc2db91f08ed311cc2438cd518d23042306c073007a0282286c0730141142e2958afc875714b429494288697114c2ab857f0a161d9c3b8834b205a1ca41d58bd5173a0f94a15803b0f9a2ef45e484dd21fa1d945cc43ab89ea1da43ca8767205a1cac2aa85710a5a00bc84983ab07ca50ac22380cd0a1a2f6c6258a21188114362b89318888b06148c642418c4609ac12043ab8aaa1a7c296852903421a5462c8cfd283611140668ca90c1a0eac1d487e3001201ac2a590ab040607e4639450b8ae2142c01787bd2126434467e450b97aa)))) (q (q (q (ReplayFast.packedGroup 6 0x151a487c90506ce128447f834b0bf213249a148ff8a562dca250c9050ae20d9c000834b033214ac25086b511fe22344458ad91502243c35786ad0bf24abc60f84f316de18cc4b181af088608ec480934501f217da487c731084e03048fb48ff800212841a583670ae2241431b850f067e23fc537854691ff15c431b836711fe132457348ff86960d9c2b889050c6e00044aa84a10a1e1ab460f8a570a4a13cc1bb8443121e23fc537c4c9112d23fe0a88155034a0cfc47f802494af17e42648b84921f132448744a1869600041b38571120a255431e83430942125422d842726d617e49578863103e110c44a44a18a562b6452b84a1145f109c9b585f91202110c5b744a18b2214ac56c888b09be149c250837f26f6004400c804f0a4a1cc488d86b716de40dc22181d11201255631e81990a564394489834312aa12542c8888b09a6295c54084a1099619bc899937b09e24414537896301f2141c9a28cab051e31b24aac42708521ab48c5491389d613b43569190920b14b41b3852b165a15c45a0863709922cfa473cc7920d91ad60ab913a8ae30d9c2948b5306ce14b4591834b00020d9c2b886b5084e0cfc44085468d6b17e435686af069600041b3857111ce2204567888316b64abc21e844308b62c0447b932709e618cc05c8377034a055435a88ff812e42fa473c52d0a522c8c4408b5311060db42a3932710db116c957457186ce14ac5a54367a7ae13341b3445d91e611045a6436789860004296852b06ce14dc436851311ba239c58f857108ba10aa473c8ff0c6e239a47fc52d0a562cc456d845d087e10ac48148e78a5a14ac56e8b33087e1174215877691bb2c3c588863715f921b6294852b16d60f061e08b4886cf130c1b3800110da4654956486d89860d96296852b163e14b429583648ed314b42948b388c1b18549a14547884e1cc424a83750362132c279450fa64e109a285c8f508862d52265c67b0cfe15ba22ec34b0a4e1ab435b85f9257d0d062fc87308003142c26184cb0696489c1a583410a16132c28780010a8e1174306852d09962bd42948b1310de142c00083410696125422d8b01255e120c2168bf70172433c5e7445d8a5a2bd42948b1310de183424a845d08b62c046258905090600f4610460d960211d42418d108a8f0004265850f0a5a2bd42948b130776336c57c8ce10d162c62287c4cb0696143c1f183e907d6151c8208a2f19c1176e2bd84730d1e09ec9db454797d62ff41d091308a1f132c1a592270002132c1a58cdb07ca28bc68e450b899600041a0834b0a5214ac287850b16162d9c44583bb077a2d2c2ed8547074218345958c2119b634441f283e701d634745fb803d004a244c2f0460d8a562d2c2818b728bb7142c2958b4b0a1e14a45b383bb1116132c585800106820d2c29384d315b21e0c1ab8651068e108c66d8b8d0ce2239c3b4450b8a5613342ed8acb099600042ed850b099a14ac21e860d221a15c2306c52b0d9e2d322edc4cd0a1e132c00083410a52149c29585db0c1a21b45848b0f156a0eec365866f0a8644340d588dd08862c342fc859711cf19ec35c460d8a5607549eb854315b61b3c21e8b748bb718dc0ea85430d9e2c4456e843d16ed151e1d089048a1f132c000852d0a562bcc596850f099a2b02287c52b0a5a2cb421e843f165e476447344cb8a5a14ac287860d076600042658b31166618dc58f44cb8a5614b459684cb19622b0447384430b522cba287c60d076614b447f85db097e13045938ac7168e143c2418473090e141c345854712aa33849628ad7a7be4fea287c8ff0a5a18341d985db098212fc5638b27000212bc595850f19e20e345e745db91fe18341d983b900020d2c296852710ea2cfc3388b2315ae2e442ed8b3b9a222cae23a847919b6039c61045db8682176a56bc52d0c1a0ecc47f8b3f16461314561867110ea0ee41a0834b0a4e120c23984870a8e2e3466a85db89ca116c2ed49058912121c66d48ff8c1a14b41d984c316820ecc2968637164518360008367098614a45a985290c1a2df431b8b7e8ef302e4216460d800213241b3454781ce2e6460d838d092a304a223c0410f110d9e294852b16ce0d9c8c08b6886cf14ac294836716d62d24294852b078318dc5b643678a5214ac5b384cb19622b5c22188fe800314a429583c100020d9c5b38b4916da18dc222d3d716d50d9e296852b0a260ecc5964001888a16ac0004365966218dc5994001888a0d2c22384dd244e0e7c1c1852d0a56000466a8bc919d600bc02483670ee61d9c86890911a2d0006222839f0696489c1c185290a5618841b280010ef61de437787a508a2116423a8479000a002c5d88c1100b6031c066860d17d50d966618905176d0006296852b06ca0d9c2a380010092424c5d84905805e1f0e2bc9092888f11141e085290a5613345b34445878214b4294852b088a1e0c2238b0916562b5c21e843f16d241a447f47838a5a14ac5858b2d15b210f421f8b6f20d22402223c3c10a5a14ac2238783163e2b04599843d0c6e2cbc2d48b308f070f04222834b09c214dc22387830bf24f5c9a147838a4e14ac21681bd01721ae433785710eee10fc56e863715b51dde4828637120515c6565843f11e5111e2958afd162218dc9eb8b0e888b0f04294852b088a2c2c3bb8b08888b0f041a0852d0a56) (ReplayFast.packedGroup 6 0x2c3c22085d112060764215853f09ba423c68b92811a350d96000886d004d0676013836700020d2c296852b06ca067431b8375207a06a459983a90e610dd60ce863706ca009c1b38001069614b429586cf1666452c588837508560ea62568452833b14b42958b1f06ce009c8a583650002430c1a5869b033a066434a852b153a2bf443686cf169a2d4421e84410ba22b2c47980b903b210ac216853f0776137484784f50a2a346c4ab839d05ee33845ea87150bba4b3a1b2c663004e0d9c000852b0d4e14f48df851311ba0d942fc845d06eb198c31b877708822dda013c52b004e0dd41d4844506da16b45b8863716e51116000845b0746009a1d4c375004e14ac24f83a906ea0004295844487530dd41b38001069614ac1a183a906ea009c295849e88b70dd4013836700020d2c295845f0942127c19e852b07532d2c22d888107511286295800106ea009c22f839d088b11145a5449f86da2d2a22fc49f069600041b38375095a0cf4013839d084e4dac21486af094206dc05e80c120ba0dd42fc833d004e0d9c1a5852b11164abc5b7845f004a11041aa8b0a894314ac40f890106da116c1d4449f869600041b38375095a009c29584a11226412488e849f0a1e11b42858bc88a1f0dd401380010a562f34285c39d281e03342228900895b0ecc81580410f2e30e426e84a18942120423c8d0c894330742368c1a893f2fcc2368bf482a30544012445388a611fc23e846d19b6137466a445399b211d42418d0d09ba34621bac52d004e2d042968b230c6e16b459f4027800214b40138ac306ea114c1c58397176d114e677838d17990dd62c8852d004e2b0c2958b2d00020d2c1be801106ea4cfc3298b3f0a5a2b0c5918789096e343423a8cd886eb0df400880010696112c3c4850b0f2a0e4c66c402786ce00041a5869f0a4e066434a84a1068612b422d802710c62b3c95783a9093e0dd4265856f077640e43988a13036206f405c84f10d7223542878ae508822adc2298ae90c6e2b9c3668a8b27a61fb49f585cf0eb2173485591548a1f1b24574863715cd0ea69578427085a0eec0db94030add009e2508367095a116c1a180010696009c1d483570f120ecc00b92af084d0ea61d48cd9070a33ba1d4c38b0722330a013c4a106ce12b422d834300020d2c1ba802707660eec26e83570ade21bc440834718a23362013c4ad06ea12841b3845b068600041a5852d0a52143c1ab8789079a005c01392af099615bc39885b1036213c4202853b072e33dc62783a91a3514ee2968529177a2e745ea83a98dae0ea2287c50b0002143a256c0010a562b6429d852b15b20d9c25683b30a8a14ac517454586961644937837e895b14ac2a28ad889430d9c29584a115b212b41d985458f061644000834b06fe00441ad853b8a16143e66c83931799142e1cb8391176112b629584a106ce000447f84ad09e606c439886af0d4e2d2c31b8673256112b61b3852b0942222c446834b0d5a44ac26544a5835e06dc95584f289430d9c000844509421abc356842323a612a2250c121000211141ba833f06ce0d2c25486ab0cae0f0439883bb0ade218c000844506ea0d2c254836707761aac1e08653067e16bc88d879d10de10fc11b881e878306c421284f286cf00041b383c1094a12b40d4813887830d9c00084a1078112b61b38529000212842958b670a5a2cd42228bdb15be0dd4448889306961cc425284a90cae15bc1da8b13087a10fc5bd8237120d1296294852b02422d9a222c4a7094a06dc357842c878314a42958b670d5e43a21b3c5290a560d9c222852b0a520f041b3c4a100020d2c1b3850b095a1da41b683750b5e13160ea8544895b47bc329934c86cf0d9c00084a10952069c81e86cf23de12941a584c506da15c21b3c0010a5a14a435286af207a06a41b3873116410d9e00084a10d4a40f40d384a7067e14f4776865b0ca6195c1a58529098a148c43f8366894314a4295850f16da128429585290a1e12b485986cb16d618dc5a4450f80021284256850b06da4f5c262450b83aa47bc81e86a50d4e12ac9fa84c4895b12842a380010696149c25691bf23aa076435486cb01e64f8c23344ad89420004294853b0a7a1b2c3678ae1095a142c221850e8a771284000853b10db075481e450b8a162b3229dc4a10a8e0d2c29386a70d521b2c29d86cf098a03cc21684630ae30dd42d74547800214a40d491ef207a1b3c57084c5017212b42218b550a1f2e0431b8b82898b14b42948769164112b647a89090c6e242a250c52914010d9e1da856e800314b4294852b00020d9c2508b67166a12b424a842726d617e44838b7b08862b8a256c00106ce14b429484a1166a14ac5b38571095a2f6c56f84c50e6202e4483844316f614a45bf86370b522df2262c4a106ce14a4000852b16ce14b459a84ad17b62b7c2fc8b7b087a110c5898907098a451c4b244c586ce12842b8815b0a5225945bf851f0a0e2cea256c42708521abc0db84ac8943000448284a1098a0e7c21384290d5a06c427944c5920a000428784c5084d143e1cf84a0898b1284482857106ce0d2c29584c516e618dc2d692b0898b0d0c22d84c5255e225c31b889a894324141b38001069614ac250850f0686151c5b9889b10d9151e2958427092a2dca287c4a1120a0d9c000834b11fe143c19f890f1136)) (q (ReplayFast.packedGroup 6 0x113499644b585e24442258c2350bbd0d0e17b86a8867f11fc46a433d868612bc19e833f09620e8c43244b190de220a1a1c4af1f820d0c42f84b1096a222242fc85f09664f5c4344343895e0d0c446887d095e3f0443084b727ae223a444d3d71111295e92193ea945f19543394a2d838a05040b44a138386463a1a1c33f06862ffa4d9d1a922f126ae2ef8410934b06d435c499b870a106c44d904f181925d60a582dc86971ccc1a547f18afa1fc24b9c88b1ee925c61358f4e92d700b42bb923a906f0cf419f8dad106d258e02491ce906f3f0441b49558d561a8c339404d8b1601324a2c3d91fd924ee75d82631d91246612382848a8307542a04899a00211d47e9486f868612dc258889910de2232489d14306b206320b7c16f0515243e0e48b429217072499d49098a0e253a272c6b909ca1eba482cfc709123a42481c4c32185240617691dc91ff01ec1e541d983b247ba2ddc5bb0b7a1ae21a7c57d069d23ce26e851e91cf2514473893b05ee2a0a473c2eb12d523761ec8f80877f02f41df434f8076415c1a748d588da3dca44dc3e7006a0d3244bc3ed1bc5224e32984a88e7f019c04441e38e7e078a445cf8b07ca3e5205cc0b901660f1a237c46f21350efe1df873090ff0ffc847486f8242194c26484a8906713749bf482f83a640ca3f6d32f11551eee03e85cb04291ebe31484668f5712bc09b479789ba119a3cac26b04f609fc72b478389123e8a3bbc1d5201d19b6259866c8ed317e41bb842c8ebf1b341b3471d8906431a38ac31d0636482236acc6304ca1ccc38f906c83eb1cf40ef862301b6154436a81f525411c2e29991648deb458412c46d78c42037490542cd859a0962359c5b507a6176234ec6c30eba1d7c3fd87e70d3a19b2354c6c10282140451640ad815a437234dc67d25c5179e108807526c107ee2bb81fa8bcb4eec73245dda7fa18b458e454787d60fa470d453b81c6505a247c5bf0791113e2ce85a50add0c962b4855b0bc90c461888df91bfe0f3c6fe431186223dc41ea8f6e86230f9c5394283881e4d0420b424987ca14ea121d37f050908f61f383f31de9087e85883ed07ca385a0fdc03311cd07ce23a8ff483e315742aa85ae832f0794115416584920a920a1c4cd026d037e61b844f01be050c932803303e2303c0b28c8904fe1aa20b2c775063e09a40b28197130107c661b81430066499406f844f0eea0c7418f919b191205940cb85dd1301065e0ef823f047a07c4415800e82cb0c7c190896f047a25c20a1c0df089e0c7418d8be9031e07fc9068c8918f60afc9048cac81bf096c2278c37171a1dd4188831f06420c6c0f98c89050625c44ce814317d207fc90680f918f60afc161821d195a060c48c857b0c4607140f581650e3e1c3439e86e101be090a0a1c25b186e00cc0f4926506360c7c141899d064225c40f98c8904b6113c61b831d0e3e1c8c395902d0fb2179c005814301be038c0fd8c7b21e645441098cc719be16c42a38577181a447ca0a85d520aa0bb433a819683f7334c18d831f05062674417832112e207cc644844f186e2e343ba8311058a087c10e8201192e15ec0fd86250b1633048f984af092a269424787af0f5a1c2c192871c8bcf30dc0199265063e0a0c417825b0bce1dd2141c28303e7096c2278c370eea077c18e831f06420c6c90e818f19a600cc19d869b181e0a0492d8c97195a18742b282130af607a463d871f0e4a1f8435986d703e625d236bc2ed056218fa359c31f06362674175810b12311a6e18f831d243a334c19d8c37031e00cc932825b0d361dd2354c31f063a4874669833b186e1dd40c7803324ca1a6e06e85e7a7aa2eba227cc370eea077c18e831f0642179c2278c0f03fe00dc9328973106607c434d825b03d21c7c36a80db01ba322490e8cd28d37113c6078c37063a09fc4c1444f986e0c7418f844f2336260c2ee8c88889f30dc34d803324ca1dd42f38321063a25cc0f8831b135620cc0ef86a9063e1acc12d81e90e3e1b5464b828f056232244db921d0ce6334c4d884c9089e26ca34dcb930bcf0c7418f899a8bbb097c64b45718aee49d48f64547863a43cc9068cc707c22fa22a2c9a1137a0ac44f2453b868a200c1f383e31c61149e2db85d8893f127c62a40ff8dea03fa24fc52719ba14ec24f8cf28a7714cc29a839d0a41127e24f852719ba4a0c67d8d07083614bc29a89ec8a4f127c29d85271a0d14ee29d8bd08a4f14c429a83cd079e42bc67d450f8fb2419224fcbd117f215ec24f8cfb006607b439386f7224a320c2878cbf1a3e4334683450fa24a320c1e6854518ed127e2bd8bf900ce0ce4293803303ba07b4287871f0e4e337436a86ed0dee127c61185810a8a016c0448383079a420a287c57d0a1e4f0a2a2c0cd1a0d14ee2be850f2631149e0238c6e8a1f0e0c299853507121484679450b8af633fc9db44ad8b8212862bf86190bbd127e06e80db1926343c689445f81ba11e4310845688bb2fc40f6445b8156179a0aac7bb0f5505460aa815088a71e240088704888b04848314365a5720d92215c1d90a7d0eee2ab93e2875340ac712437582ae1a0c170436783a60cca1b2cab711aa1104572434b8fae4192013c39d06ad000601387f90001067635386a527ed0006013836700020d2c296852b033a0d9435386cb0d9e2cc45bc8b752296) (ReplayFast.packedGroup 6 0x9ec618481f903a30c413f881e9043007c10b4751871e1d4240fcc0b0ace333424f481d903a09d413b8c00903b09d42b3849f04e2333461a481b851e0132285c02d0a1514ee147853a8f2316441c04751891a1d4462e91f48e9f1d3c668838917891d46246836a8e9f0e141c68bb28e2f14cc29a839f0a411c0e2bd826b27711b5e31086230dae3132321c27b03d61c9439187e10fb2190c2a790ca8daf343c616432d84da0cb2164c2c9164518f60dd81ad027117863458b5e8acf14bc2f0856713e5178629785311401159e29784f91411158e5898b1909f22c02258c5650aae17821adc01119450c96310862319ae343c64642c988762d6a163c2770dad0a6620092f281631c7c9d0401790a2206c164862506b61c0c11a8325059202c4312801710520bfc14c88432296158a14cc1970156189417383190a52212c41288310be2070c0a084b121120b1c85586e105321b92163c62505ce079c38682c68963189417381e70ea21c4c163d37702d1005e0108017013a02c42ad856909ea076c16383b30962104a1adc8270ac6181c19283cd0162106431282e722de452c41a88251086071c360832b0686140433a87610eb6453c3bf87f32246205c31e4325a80220e438b8845104e0c94312855b004215a400b85ab06b638941e48567258a0c2a38bc235059218940cb884b22b22094381c30510511a866ec826b1bdd18f6606902120d517ce13f8e548ac715b42ad85690ac62122164c63d10a10a7e329867281630b24413829f1076206c0588435108a1b3c8968838853f206c14f82c990360b2405885f3046a21da2f9c4390be608d444a45f3846a1b448598866859302c440f82c91046207431b93d710410b2621d887b27ae21e431b8872853b149c8109238816302c414e8625107a2092058c1970162181c164429d903602c42f9883b10a21afc29688310cee04fc0e18197015617c418c81e70e061d3c38b86a122f2044c14e88548be7214440d863d02b6189441482ff053d02c6422884b103602c411a829f8c4a0c2c2b3819701560c64421882510a220ec41a85290cea05040e1912f0be61b0443e875902261c6c322829f055620b220fc235061d02c64268b73103620e441d883510a2065c31282e70d8244e49f587610eb61e443f980b1083e210c1f083df0ace24044184b738c4a20f61828851105218f631e883c909b065c10d93ee903f213440f4b71961604ca5b7c57f0bbd2db6028900896d7021484e4b69839244140c54b6784da3aba5a6c0c100492d2e047809516152d1e6e28fd507263ff259fcf1d1ac20e4c7894b3b8ac616440298024967301bc9ae4b33a3924ba435a459384de07aa007c1dd001d034606893e8889f31ac3bd444d8b264b620aac15508990cf619e844e89970cf4265479d867a1e720a8c33d02a1051e19e81468ca30cf432841d7867a075a598c33d2751231619e88c4824f0cf40934b2f867a4d4a596c33d255d2cae19e92bc963b0cf48e24b11867a44d2587c33d21192c3619e90f08beb0cf42fa4b0b867a405a092c33d0249009619e80248adf0cf42b74b0983aa461a0cec19d2165269642c882c836706cc4d2484188fa2102480c6c11201266e2ba899a95f30f6c60a48df91be501a05fc0bf00a5093e2b6824e8ed303043b44af5899a1dda166c0f105990ec601983b08e3b15e438e4165823a40ba013c581004d048e091816495e7102c9794ae98b064cd2573c071233d0efe2fd83be95cb000460b4ae38002333a570c00117852b7e0008d0495bb00046484adb8002328256cc00119012b3e0008c44959700045f74ac78002342a561c00119e92b060008d00956b00046734a8b8002340a541c33d0436065c7414a81868a36d2539cb15271929be9d88778849f196412744ff8a0a13fa4d5c64f238d224636292ec904f065c164c21b04710b1e413850111210a7e3ac90ab0ec20c6405581c70dca0a7c0d14201858e0804164462583ce1894142882890eb000465a48618c921c6a42dc035240d18960f3826684030804312485983ce34ba42bc12128190a660f3811305322156152882c858b12bc09c4197832e211214dc2c505320a6c3e8484d887621d20cbc855045e065a1d4c1c71e69065e0cb86cb10a2213431b883c832f21541d490b3032d200628983ca832f07540cb912d0462156c0108569002e150c28987890796156c0108569002e21821d4c855107208c411781970ad2156c2f0940100420f1c00b83a8832f030c301819682ab0554400485590b621549eb885690ab216431b88548acf055c2b349318bfa08aa46ac33d277d232e30193688e5f0e24017828f009a4984397488f85c20b742e48c60911b0614444c073226d0e1e6d6888d11120e441c38da88b2f0cf433e86810b2d22364448d9b0716367a444c38f072e0e547db484188fe11b47e7483789f6141c5bf464d9c163ebc0af8e728ad707140e188ca8acf079c0f2868305c915862b082f505e625822b0ca5505ee24c22acc6c720491136326844c867b210419e856b0ab2159c2b08837099e21223a2c7450e41220e36686c9047121f61898141174921be32a82aa90d30c049514853848e0a92427c247054d2106420884f0c6e214a275c4eb034a1a8c2a1486583aa40ca430c09d13551b6602486d890bf19249a388008d53384c23a8e26889b))) (q (q (ReplayFast.packedGroup 6 0x320e6418393072e3cea641cd67072235b236dc3cf0b7316e4035841b0db6495a640c27520a531f63b8904a98f7369c1c68fbc98eb355c1cb838b1aa131ce2e482128ea311b43a84c6f98de382224ec1ad093a0702637c3e11f350b46090866084233004108831d089a084416881ca98db4dec6054c6b8b1e1982631c1d1165e17da108c213042215749ac4c5d8c5e0a1262cc3a1081d2e7613a8b9c98ab19741534c51830e103a3f2c0410fc9313e8938e7e989b11e47dc4c4b80f24be2623c4170a26444a622c5cd0add30f603c8216987715fc60a4c39807a04da61bcd771eb60e247ab4c35812e024446a4bdf85ca19f45ef4c319cb6396464390b71cb639641c48c86965f04345974b39807a2ce2616c2470615197e35786a70ce5049e32f81268d0319f4340833c98532ef46c44c258b22500a611c31d064a1c2e234870a984317343ce4bc79eae3f4462d8bc724cd307e9858ee8968f2d1c60f8da7072236f260fc395072e3f2a60ec67d05c9306e60d8d7b0722360260dc395072e3dc2609c6ab1825305e1e78e22982b16ec2ef4c018b923002609c5cd0cb930463419308981f104420b83b90a3d302e31e80a4980f15a42ad85de98030b4c1094bfd8c5243da5fcc2e506152fde1db873097eb06b41bf4bf3803e03125f8d2ff08c12fbe32e832485531aac16782a897d73ab41368e3497d312244144aab8b7a1c2e33e856e8cb71c2c32d856e94c329845554be1a50e01725efc6810add2f760e985ca97b7137488940f381e643da5eacdcd08ea374a5e8d36d1d192f3e6e68dd507b2373a479c52511e610425e6ce8b1d0a0e246a1465d8cba19642b74bcb8436065c190820905a22c2c0e044f1899605442784bc9842e159412c45c78b8e0c925e2c66106492f0e2e0856e977f0c9417285350cc12e469b888bc951b2e445468d8d070a362a546c38d07263e6252eca5d055e2a325decf7907263e3a5dcc1a9036e219c0984bb79a4a37e41c48dfa97673d8c6bc83931ec1128e02884a29763358c79683931e512ebe096812f03812ea62eb8e24974b01c44478210973f01bc04e4b9d84ee38f2122ced1171e019c1ea8244973309cc8fe4b958392409a5c9c27f1cb92e467d38d9107123e725c7ced108363b3a24ec49d06f52e3600a8b66971718f40504b8981d200925c2c5ef1b812e0e18e824b0c7a0092530c2af14c12e0697b8981130a0ac44cb4b7596ea22d25bec30f16f34c441444b778e4e040601887070dee04025bac9d3087227b239fc0330e7d2dce329933e96db09fc7394b678a6a09524a9c43712a52d6e51f8a4b086e2962274c4e91687171c1e544e789ce06ca591c4cb09e12c3e2da83390ae61884838906a95ab0c742cb832481ff00c407f8c2894031b3433949d582a60092487d33d13a5053e0a9814f00492406339864f04a9128e2519182912b01ec1e4487b963a035243cc1a9227921de18f811f038121ce65d937e90cf041c0868a828f2b1e545b38e3690ab0b2c822485185fe4362426c57d2655212e5868849950608aa29dc2630a7521160d890ad201a17ec21648439a5e20f60958464907710cc4f648358af24462418c5cb02e20702414d32908e6120c740482780f207020c5c1cd02960c040c5481d93aa272440ac5d113b11ebe1e383c50b8e13ba3a7c57703d506b60d68b6c889b06b42264721835a2b522ddc1ad0b7513960d684e48e2f06b43d746f5835a243a374c1ad2069179e0d685e68daf06b437a46b9835a4e42358c1ad2569075e0d681d68c7b06b49b24629835a18a22e5c1ad2595162e0d692c68acf06b486d4535835a4582299c1ad168514c60d68b0e81e706b4079452f835a458a24fc1ad102911a60d6908681cb06b40724325835a1ae20e0c1ad03810b1681c9184839706b45b6837c837f00340028088817306b487987bb0b9601f40f2803f07fa426496a92e10bae02e48e48157039640dc8d7408780560fac06680868377152c12241b58b1615420d6c63d035a06d40df881d093e2ecc0dd8b95058a2efc84f83cf178906ee0da849f176606b40df881d213e44fc1e683db105211a45df41ad837606b409c8325093f039c8804325836a1c5c3a78bb8836b06d41c1863d037e00b440e852f0a66134c33191010e2e34d4073857b03de1c943f083250c82127c3a78cc4893f0e249454325864a18841c48cec836b159c24f852f0a62146c0df881d079a427c0da802d0af607bc39386ed0c7a1c5c83d8cc4836b18f42b3849f236e10141fc8827037e06d4016881d0af607bc39386ed239e473483d8c7517c233a40fd8ce2837f06ec0d68139037606b491485350cc62e7c40e8c01037e1c5c0738c3d18761b5c23a8389277914d65cf852f0d621c5c61e80492512300469a80e722ce30ec1c18c470ace127c29785310af214d45ee81850a3d14d606683e710250b162b3849f0a6214d491e41bf989a34d460041b5837606b49148c31175200b40df81bb0a5e14cc0d681b5058a329c41884d3070620d464d8717193a41ec40e86e90e422f5a41ac0e7181520c66058d35194a00b440e86630e2e039c64e8c9b0c420e2483042c5837606b4162482d8b3e15ba414cbcb08ea2eca413c5330a6a4a341cd85532529207e01691bd216a207a412c3f31e6511ae2358823872a0d3a40fc02d24f9207640e881f192a) (ReplayFast.packedGroup 6 0x30be87b85e484cb30bc1328c849c7f1cc417a80c106fd24be1ba851a825304a44974c5d98ba36326f4c5b71ba524be060933685e70bcc4974c099a4a37e46f4802f1811331e6638d24981316dc60443c980ee0f22718d3cf1c6125ce4b98e319b0a3dd47c58ec71c5f0e4c7994e2380ee0702708c41104621eea704c8ef19764f6a703c5250491327611b8017209a32748844e03846e005c61186ab11dd37f689f8fca9bf73dc484f8ec49bdf3af484f8f609bc306bc6eac1b100a5027e31e809e867f0cfc7c84dd38aee49d40f74dcf84fe34da6e2c2631d61370e13a82631a9136d67d084751f6536b67a4826b1d7d36361429259051535de1e68d77279e06141f44d7791ba22249e74d6d86fe148402783b50e6125ae2db896a91bb23747bc93931ee124f67ba8f331d8d0b7e11b8017063a308c3558be90a6a0b7a178c93d05e11d1615d874503dd35863518bf8951f102c0514a7b951e3d324a3ca7b128d355e0208b30894733bc09b8d1900e20744163442f894610ba6a1c1d3166134d62fc8237285a463268fc1830c4a2d2a68ec25b061d346e2db85709a33079401e8071241a2c2c24f4d178662300419245c38ade31ac2e14d138b222fd2106c20d045534460c180a29a1f197415542a782560de47dd85950555030e30180c2854b0a9c25182a48187030c1154d0da2b615ba685c6191c4933d6223841099b7082c6854cd1a1ca4dfa662c83d2439326e0d8822a988f03b412c4bd182b206b25c9c04127c12d0e0b792a4955f09ec7b14a9780e2089c9b14a8f84d63b1253fcd870d163622078c0f105c529ee13a82711dad29e65c98ebc928f3b1c13d8f66927f331464d8f7085eb2cb421342ef85de2a5a174c2e905ea29ea2b0c3e71f490bc64a38a7905e22aba17cc56119b628d2179c2f3151e0be449f494d882e10442708b429273159467a421994fe24e410c8aa685e70bd4179894c96db33441bf4803988e10422a3cb6d1da5092640182490a8d2ce6220938094ff29fc49c45478a8e3f5c1f68e18918338fc9da43d187a22ce45e888c09a172a0c4984b41970e244421d8b4089ff13fc4ad4d07924a04fc4da4a4b8866292a682c4751ddd340e6e583d51ce13406772846d1dc533fe23f846d1f3d33f64fc89c105ee248a11ecde10479251e49e894699a31a142264bd187e24f22520c15109e503b60768cd0905329042438828979f2f3c5e883e107e639f23cbd2cd0aca1e5a64bc0f101da325c12945c78c5a266211ecee1047a377a2e1c5c30b8d293626e84629183384c1ef8fbe917723042208433117523064608435149933ee52c9409117d33e618f86550b7533de36289ba97df0c7c5f7415d9f5e38ac0ae8e92985b0a2c616828897b710b44b3c6af0d5a18cc596495388222f6c20b48019002105a4a5c94b12a6259a49cc93912c20bb44a04cf58aae177a679cb2d08592b563648ad48173485c05c450b84ea142a678c38f20f500ae23c802a99df06a4840487d838a21f20ebc1c903ad1b6e1c286da99db110c8da4ccf846e4d22446c5770a4d067e21b819e865b1224196467d8cfa333a25fc4011119067625f819c817f047405f42db8c5e0b6a675c237002d33a626e83f90aaa0f2400f855708cd339e295919694af070c52b487d8a5221f2671cf7520e63e0a54acf451fca3c8c7fd85b91fe12a4654a8a970c6e2a42670c50312d1337e622895a99a73e2c70083d51f052ea61e68ba8843f087c7ea8e2f07ce3ff246eccd307ca2372669cf87079e3e3a1f4c3e919a52006400841097d308dc00b8be8973b2e748ed4cd7a2823f1a59cc3d11fda38ac1ed8fc887a30f4459c43e999ae0f8c1f48f7899bb3b141a78f7099b72a9c17c894099b343e42794a65854a0aac0f3865c94bb29741568a6499af3e3c7b883ef1f19331664d8cc507d637e266acf6b1ec60f947b04cd39f2e3ddc1f28f8c99a303c40e04ccf849a0b7a666c4891d252c763128b1c9993007c0a99276998f35ec1f98d88998b326c7bb4cc3946e28a44cb939712653116282850916bd305e2b285c918d60c925f4c5f5188929065f4910f105124be4978a3105ee290259ccb3921d6305a660c9bb13ae0acc4c34cbf93ae26ec158899e997b0484264813899733e2c7be8f751d8e0e147994cb5871a3db232dc65b064932c6336899294eb2a343ffc66d13321ffc4c2491da5ce29d2336c66d123a271a052c03d02160292657d2eb138d32b60478095004912de4f989d3096e281a496c2eb12591ffe17b89168d8b276417b891e8cdb0bd41798928864f192436283270ffe19b2655cfb11c160fcc7ce4c218d563082259c9f3140e12cc4fd4ca9821a041c0124ca787ca0fb47034ca5895e42944874ca3871a3b7261cc1471871328690a81ee8cc347242328c1088d315742b2866108d132464ec89bb123e0d0c4e84b399f9243ac70c4b1396722eba16dc2db01e20962577c68315dd0f461f583d107c638424a7cb13160213ec4a7438180320e02154c30f06160aa46484b39967232ca64ec6571845326e85c8f8d07ce380a64cc07f028e054c1854c97863a070264ac03d0b95324e01691ca97f3060c5fc830e80a3014409083809923091c1724bf985022fe261cc14f06150b1e61c8b30805700ac1634c7598ea3bac778838f1aa532361c990229917369c644c4751b85)) (q (ReplayFast.packedGroup 6 0x49c45f6839317350c9e0d380a122de07543fc920f206604c408d8326869702848b783cd0c36451443681d522fe1fe430c82370c0e020486a840123ee0d2c09684711cca096c06f826117ae15f484f872319ca1f645e9906b17750d2e05087f9046e45bc63d81a703aa483c81983278946107c86c8b80834f118c050916f079a07548bf87f90c32181c0d38d2f226619648198327103249348fb82bd100628f49878c2917622edc2bb834b18bd0c9e05081d5034e40cc69782810d89069e23180a122de0f348bf87f90c32181c2a28327103247dc4018a3d261e30a45d88be50b6e069c6e9862d25b5200e2088803235e1eea193c4630a8a186420880a1079a07548bf87f90c0e096c36282e712d608d460489cd139e26ec19389d692d704343dd90f310ce2f2a362c25b08c602848b783cd22fe186430390d90ed230244dd86c51bdd1da630c8e108a8b186420880a10c36451428981d522fe1fe430a8607220a21e490781311a2610b435c811b2226179425181a71479118e050916f0c3621b40ea917f0ff208dc86a91f70a8a40cc231454581020f3409684711cca096c06f8261174e339484f446381421fe430d91450a2608dc8b78c7b08c6185490785e509462d9c20f82671319128e30d861505160a2429a8c8504b106ae0858b68834f30a45d885b70355028605084a3034e16ac11a8619046e32945f485450ed24e522a2ca250c3208d42d581a7014232945f484a30c2a08dc2a28b790ed33a045c08d7713c1151630c82350b56069c0508ca517d2128c30a825b12d6134c0958769104e381c2a24827846e181c6bb8c0913911da611b8017104e1da483b8b2e904f2ea44f0479d94ba1e72287c075104d028625181a70b5608d430c8615046e028c65289730a1e4e54084812d09a60284095942d0c7a2e045ba8c9e944b16ac0d38a3092e704dc808810b170225ca4b5c1a70b564e523ceca25132d143e11b81a70946028c2d58a308947069c2d582350c36186430a8ca509464e540858109020a143c20b841117d2061c09684d302562e044e98bb3123a0c742998b6715061eec4ba450f846e005c9ca810b079a181c0498185058e2c4420684d30ed22adc0958b7517023e3c7628d8112d63cb2251c5ab034e329430a8619079a08d430d82370c0e1e745bc84a308222fa4269812b1702274c9878c2917ca15dc2d1859b046207b464e87230a1e2ec25bcc131220a40cc43c920f02422e04689842d16ea3dc47bd8d810712274a3cec5ab034e329430c823516f2104470885a30b362fa49ca84d31886306c185861b0c32185411b80171846303c3ce4c1b8b56134c09581070c2a166c2d181a70c36306c6514c43879a186430a8237002e181c0de8bed16ea10b43b48cb097db2fb46218d091a3631fa658cb2f076e1c12651c61b0c2a1b5c1424c1b825a08dc00b8c23171a126c0d8815300a62cba604cbb1261e49246144be9a3e604e486f90a51c62047c6898387197d2de62d581a7194a0f3411a823721aa166c5bc93951a6a04b42698b7506fa39940958c9f01be2f046728cbe96f304dc8f9813921be34d40e5811f070e32fc65c4ab79a3208943dd4a3182164e52390cbb904550b7e06f909f04c106ae9e7930f185215c460441a7839208d40d3830f034e166c2d181c9035606942d582350c36186430a8237002e0b7c55b8b8d1462028c269812b0e422e0413393cf131128c611b80170c2a186c0d285a30b360b7c5c681a7039216ac11a8cb1123a33045c08b791519289651282b114612e362978d0c956f069c0e485ab046a186411b8137156e2e345f48973043e26f64c489e5056626f25f4c90f02562e046bb8c1b13912e3630c82350b56168c2cd81a70c2a08dc00b8b8d096e25ca5c6ccc117020e1c5bcc12b226635b432e4ab7826e128e11b847198f6401216fc1a7046207240d581a50b56186c30a8237002e1eec16f84a31d022e3216fc6190822328a0d3c59b0b4607240d581a5046a186c30c861505be11c40d38237002e0c2c5ef85350ade303c292854984922782154c54920f21d3a0d3c47105be166c2d181c90356069c0d282350c36186430a8ab7025e0c2c11b80a3002e308c5ef82a90d5614d45df8be9092e100441489f2956f072411b847105be166c2d181a5046a005c09b828111bf2f7c185447185be08c42cd85a3039206ac0d481a50b5608d430d86190c2a08dc3dd87311b5e10446858471025e2de2238c23711be1eec00b8137020e149455b8b230e2e253c2388dbb072a3f226d7cd191aa305bc9004ca39a16278263dc01525dd0b7e16f812f0515304e63d8385072636ba24fc49f1946353a24fc3850726354216fc59b0b4607240d581a9034e16ac30d86190c2a08dc00b82df096e087c14285350ade303c4f042df826e041c30d86190c2a08dc00b84a3093e01cc16f82850dae304c8994cb193a632c45d94e838136024c5854e818256134a73ec12d1ccb18f48c64e5da79e17725fac0e90d611fb63f689c8877f0dfc5fa801902b10e061df838097372f4c5cd8de9174536ae23a8db7070a36aa23bc3e71ff211dc74a4e5797ca374a701c1c726e50a662cd85a3079a1b3c11b861504624f3c46e83e91aee028c14c87bb19aa380c145891c9cab0a2c2ee44e5892e139269ec3851a79321663582cf0acd2e365d28b8d207d) (ReplayFast.packedGroup 6 0x17b616491b10c7633ea190c3a106410dd649c93d90da62f121a5c96912b50c862f18a250642074c49c83330d4a131c26685e307fe44cc2f6851f06960dd46c6434b92720d2c401c25b17d917b649c8b6902164bd4133834a86430c842f1840f0b7716fc25045518bd617b42a843218bc61334263823907fe200c00b859f0afe0c8449c8b6f0da6147c9a4924b0b7608ac63581b1108611a2401c2390642200c5b44bf384ea3d825f7caab1465195e32b90fc85930b2447b4b5d97162d725f6c27d25ea099a5e3cf851efe3cc42dc8f0697170dbc5c54a79940a22d421d89ec948f3f2484f8ef2824b06bc0db8124909709344254a339f3a427c7694a31855606dc1154a25881e05862df8b6e81e30954078825282bb05840ae425181d24bd451882509323021445842d985b20c924b2c99113c1246e46089651a81225648d8984845308a499c448f912a388c2474991916a110450249839306263c4c4898d132228944c047698ed23372515c2751db10bb65238a3305da28aa13ec27d04ea09c413b8e3684fb29e413d827d1c692aae555827104ea3b4a557c2711f5d2aae5578ec492d73d1c7b448e795560b8a466c93712be0ac44a048c792d63692462cd7b113b11d46c147958f2a265a33ec8c50271092e33e824b178d0bae9cc88e70886233444e88c705d622925f4cc9b22b52af621384290d4e2af257dcafb088210d45a24b1b88e611f47d94afb963610ec57d41bd837a1adc3984bd59da636444768f0a8bff1cc421485ff06fd2f4e6689044917f22fc51f4bd1890e11cc7474bc7817a2ede596873091cb23e421b88e48c9b19345d9c031006e377a326ce3d006637420b0c1610c992e9e7fb84791d252e6e74d8479200123b62bd91cc886310f4218843f11d92e3679b8c8f1df92e2e05e842c917f296422188be970f0c74128415182a211a25bccf9d0fe23b4a5b6ccd71de12d7601280bd17ed2d3691681ea95df00b402b4aed8906450256ac0df15aa0e141c98bb495ab037c6728bc09593033463b4abd8352150a030cc2500c24fea55dc31f0a6a4684398416182c2058c6e8491188ea36fa11ec23d0049241e47b891109f2241a55bc8190b962fcc0884505805e00e469944ff8a0a13fa550c49508c92a1e03b8c4894eb2d0431c91b094e324442208b86817b02f45a64a6b97ca15ec0f791e70e0529a607686d6826705f40994a6188ea3bda0bec17d02ea070251dc44111a528de46488fd05ee2282092c07f02490cee2bd922d03dd0cd619a833b1f8925968e68e48913322644b24a318c5e23ba514c95d0886228246cc8d915da10ec5644a2791b211045764a2589ee0552509ca1309064ffa4a7cddb019a3b4a420c94f1081284e77c8ee692d7120c2398da0929f11f4241896a89ff13fc4a7489988fa120c7d04841908222624b2cfb508fe3e8a3c1c7831cf114164a784f70a0a25924decff708ea3f224b4c96909f22592425c24b109526ee66f8b0088b70c6422d42fb857a0bea4d1c0351bbd22562df889492e7325c12a496b88e63f32439c8732439247e76c8e3702be376a2a3c54704f609f471e4821962243ea0bcc1791715097612e826f18550b662e482d910421b5a234c4cb09e502862d480a0855f185456a42ad855e11a415982ad14d524264138bd4855f11a452f82af1549017e821805e904f12249e34803820a04240ba8a83175d1e6e5438abb056628ea1bac15706ea092c57747699ee211d47c4465d96da006400d8bd08c0f22d404289248947242458c4471954229a41588b5c85330a644cb8a37056228a2234c997146a0ac4513441f80ea2eba178c9c3140e0ac44d341cb835a07040e580bd00490a6653082ad056629c211ecb0b00a5069e32e91328143069c30d80a1228a0bc414c92df0c32397411a89bd047a09d41a5c5c713190c9e5598abb0c7628ea14cc2f10142075481981a70c320a641a58e5c853302840ea90330c360bc40d391450c3208dc051818921b239541a5829885e302843fc81d50c3621b48a28469021603e411b8615034e0c9c12d84f522fe186400b8523094608d42d1859b104e181c71284e30d8a0a145c6823b083e11c4546821905e218dc657447186fe013c689887708e2037a362c30b05023042303c9e513ba18dc4f3458f95662af431b8aba8947041c085812d0c36185411a82310f76128c10985e70616159492f44a3863a2ff435a4471868e118a234d20f206604c408d84a2864f451405181892715069e050916f22fe1fe419381a7103247dc51e823508930c3c53a434b846a2e020d3c32701f20d2c050861b228a144c8b783cd09ea07548bf87f90c32185411b80170c0e096c08381a7063e34bc899824704761aac2c783bf0b462fbc2d8841f08924bf472b93208893127c72b8c12883f247c4ec89ad142622aa0d3c61501421fe41a583270ed2096c30d91450a26345430c8411034e45bc1e6917f046e005c30382350b46166c20f828106160af42348bdf11fe106465f846308e22f940f4871f0e7a11242e192491ebe499c7fc45c39e823ce2224cbe503d21c9c3cd84490b8649245e383931915170e2e18deb019a359a2e1c3930a8b11d46b54471983e4e7c75585b720ca1f5c39990ef1bbe37741c98d2288c7268c4fb82b11381107e12d8237002e181c65f841f0b8614d4142441f81be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c3468b4c85ab1b14185851f05aa10349d586e883670f3427f81b30936354c5fb8d050906345426f8ef289370f348a08bd70e3e1c9c81686ed15de35a463284831b6210046dd413d807a32541908819027a059e8fb8ad4816f08cc05b8383056604b4059803d07d2034c04081d109fe04f412d8167031f302c052877501be098403991cd15020b7a0b3c2b301660fa405b8383025a0e7c26381d101a604f404883cd04b613fc063901918c615b431290f911020b5c5e28a13118e4ebc82980491e1904f60408c9517c60c7c18e80df04c20f3418785d7213d02de1598237139e4f9c09680b307d2034c04081d109fe172412d80b72032318c048863d26ce50b43ba826115aa29cc8e68bc0816f074405980d30566273c2e4812d007a02dc9ad8c0b014a1f5435b942c816f134c24d84950b220acc11b81d10166034c4e785c9020e096c1f4822f27ce0eec0f880f9010212bc0638091165e01141bb8605016e0a040c78259175e0af465d813d11fe103427a89f309d225b4554894b038a059c38787fb1122269a274c4ff0b8606cc6828bd70e3e324c39990e31b6106ce7708d9f18063c3a05bc1d1050a02dc813831d061502de14282e701f208dc09e82d7081a13a40d986bb016e27422e4c4af192a0c741878838856708cc15945598f1e0a2a27fc579217911c672c8c87216e396a159c0b307d211c426882b289634e3c46f42b385661894145827d186a14943ff89330f062942159c1d102620484819830f0512079c61a852508ca20a41598b0088e302cc1f481d1241e04c409091051a264e5406985a508e212c4145827d147d12c60e88131024208dc187825b0512079c2328c35103a0c2c292824d105233cc5398c1688e311c4546828b0ffd11c611b830f0512079c61a8c0f06162c541268cf287d30e849f2432b846e178c6038c34856711c41f440d59412141c49240b79552252c0e2916b065502ce0e880b7099a4e143fc84cf01aa02cc2fb90bf046e039c0f884a1046e20041e38e2513bd02de0e880d5016e02cc9c285f7217e42a4659823701ce0acc0f2933904521eec8d28ba90aba15542b285c908221ba40f884c7146643e427f851d10762bc2159c2372152074406a82b30ed2156405a80b3270a17dc119859f0962301c59744b1898e15fc0e890bf01aa4e142fb8cb3046e22541878625129a2a1c2588a330a392536187862507fe147c49c8a329073175c41c48e78c4a239a44ac5e30afe31642df85de9073225466147819556264a3b4c57f0cde19c460a42b3846625340e880d5016a4e142fb80e701660acc597862505ae0ee620b824910710ace0e885a7098e13441c190bf01aa02d43ea93850bee039c0e880d5016e02cc9c285f7217e42a465982370f02079c074846505661da441d84110a3e0ee43698d0f14ed1ebe2b2924c8ed31e043b48b8122661a9435586af0d620b8c17389d08567105c12487af09da13fc5788b17153625bc1598bc695e326f4580494d8466156433881d1217e035405a93850bee039c05b80b3215208dc4e78a77165e18949b786e905ae25342a44a778f0203a453b82548f030c3c13389928ab3074406a80b7016a02cc9c285f7217e08dc26993e704662cbc4e78bef0f020c3c133855895672acc5788b0315fa067c58249d5825a07940728baf13aa179a4e8c925138628145c289ec939f04ac9f984d2933f03cc9a78bfc922f15941e342d78d8a147a03cc07901da0b5c5e4454782ba151c48b4155935a27344cf89cf02aa27422accb5b0ab1296e1c48e88948b47dc1c340978122025c5854933948a24cc52d4c1987de1fc260bcdfd1de9304e65a8d7a981f43149904c099ace438c6ce4bf7805e0d4485a80568ab32e042ac4bef87764bd253bd34f16cd29ae109855d260929661358a6a9027204c6a64a4b8456030c53b49e398de3ea2029c053187125be5228a4b14b115664ca8917130a25bc2f881c50ab120ee4f0883b1409277e4ef89e51392278c0cf89da86eb4d249ef837481ef06dc07b80bc85df13cc6ea8a4085d30ba41774561994e15825f6c3e51a6115862b08e0c97bb3cf40328e1a978b427c50990f91c812e1e6ef827f1ba12d9e5c38b6689fb2d7c27e8b5282f3028c01e8178978704fc2f64b8b8022006c5c54bbfa3622d0431b82c880ff437c677807e971309ac7a449338a1224ca5c1c791074528ae7d984791ced219e0d481b710ce04d24b5c96b04e228aa5bfc6ed18312d8659388fb08762d8227bc4f70a062dfa229c39b08a518ee346863a893f127c97e45d7a35609f2132c5d71c11097612e8264841b0c048ae40bb81760832114c5c5045113a603d84e896d3079c5c44b5d83ca2f0a34bc0191931080634b820085370c5414d4a478d7a4dd2136c31d177d07d613681f49467132c66c40d1888603424b4c6af1841256e2e28c169063079c5c14643807a20c231dc5730c8517b618b8ce686430c6c5ee40bf8642178c20184090816131c26683cd070602fc18d822d03a6469c19989390d461a9c97f863b12b617b473e828a8bdb31ec80288790e6217b24adcaab17de291c1a5868f106e2d7a31dc4cd079a0e0c00b935f013643fc477810504ae2d741338cfb1466291c3478a5a817f0c842f1840b002e08e42bf839f269202fc31d8c7b24962124115803d10f118ee74181d721fd) (ReplayFast.packedGroup 6 0x189400e80b5020a042c04781b9063a0c7c18d8237018e02540408099195a011480c85e3004e13fc13085d7192624745d540df811e02d400e8183215102d604781b90bed0256854808f803a07440b28095011e042c06f408f803a05940478095016a189446a40b5803a05940c48177013202d4910808f012a074411b80c710f243ec46a9027023a15a40f3856d23ee43b40798829051213fc0d940b582ca007405a8625030604f409b40b5803a05940478099012a074405a413d803a05940478099012a074409e8625016b2d2c41088d518da02d4321413d8b4e1344266839f02ca0fa40e8939b003a023c04a8237018e060c0c4903311aa08cc0f38375051215b40f38879099a4e6c1c1813d09fe063a0ecca5314aa17445214165803a074411b81d9021204149c2887b02720594073824b27ce1da41dc424b83a24e1409c801d03b20414084887b01ce08dc42c855b02ca08cc2d68f11098e0dd41dc41d983a24e1409840df820a037a0b2c187163a05f206fcd1f0c8641fc58e40518912313200ec01d23e608bc028409785aa2984680405180a2092c5c98051049600740e8823702ca04e467790a50236047c9c28a45200a00f4119825b05ae079c1408b69012e01cc2ff80df03b229cc67b8bd481bf11941dd81f104b243b459980df0a46210216bc01d03a204e4119811b270a40140b28cef0a62437c14282d712aa2fe216bc01d03a204e4119811b270a40140b290a5148a047c677823727ce0eec56b8b2f012e03cc03985ff01be32fc19f424b803a04da028c01d03a208dc09c8cef21be429408d93850466169c2d68051073a4b54824837926d610ac16d84ed271101460e8801d02724e14040859f026e00f411990a502ca0e8c02882d703ce11945b4809700e61294291884104950b5e2cf85a70466074400e8139270a33bc09b8c9502ca14c486f8285077e12c404b82d71ac246fa16bc2d7108222021dfc1d1003a429409b8d1518220c2a1bcd385012e4862195c41707850b7e2bb911723d90b6e369899e85ab11fc68042b3889a0dfa12ec46d1b4106ce618885c831f11c4528413da41e03cc41440d3893e034c13a8c1304d60e147a540d3a6fa29ea05bc465051102ce31692dd13310076059801d01a6132426380b681a702cc069801d241a04f45d78b13045e48048d38c610f76055c2aa818f099e13449429378831f0074059822f18c2157490680d3027a07440968071230a14c40c784cd06f240620c7c4d3027a02cc00e920d01a607440968531073e406209ec233027a0a2c09e80b3003a0744882903301a608bc6308ba50aca25ca09ec0b3003a0c3c1178d50816f08dc0f8822f18c1007605980d3010212bc0e88237003a130c26684cf07d20eec9f38233016e00f4096818f027a06cc0838b130c7a2cbc59d901906f2452c648418f895e02cc069801d0986133426783e9046e08cc05b812d27ce0eec0e8813d0366063c31e9019165d063e0598237003a133426783bb0466074406983e9095e130c05b813d031e06ce18e830b24bd063e00e84cd0986148405991f726b6452c1e68237099e16440228419095e034c1f48233016e07441dd813d020e096c0f884a109fe43e404080c7175e0efc0d982bd0496063c20082b31d56097439a8ede8567324c0f5871f0e6630242a2873508ea36ca12ec39322d1063e0c788c6849727e44e089f10686248a05bc23703e24f9c1dd808103a207fc8198131186a03cc08d90ed016e33dc27f824b12362974617424b9512298c4a4939715a502de11b81f127ce30d487681d1010207fc8828d130262046c1dd903301e6031c24f844904b613fc1258463016e3502125cc29185e27e44ee81bd8ba227d20c7cc931425059e4e689d70c6e276206fcab31512298c56982b111b902de724804719250076059801d016e00f49e2812d0afe0fa4069808103a2031c0b3825b020e333c398818f26b6302c3ea877501be098456a857d239a2e8c5da8bc10db62eea0c7c25b07d2034c0408237079a024459d818f099213443b4837915aa0b7a0c7c57f046e16bc1cf9019180e318a0b3c03d278a0fa40408c95203620645f1877501be1c5413081bd079a1f5456a909f204609745d540b7803a0cac059401d8466074405980d307d20acc05b84c909a204f412d84ff025a00f40408167003a063c048886318c500760b382b3016e13444e7859d0b4a08bc0e880b301a60fa4264813d04b613fc331812d010208dc0638045003a4d6c80c83cd0a420b7c9598cf705aa0a1423282db0dd24eac596840d0c3a147c26a849b102613a20b3c0b709a21324159812d016600f41f481d104964d6c0b38c0a8497074405980d307d20acc05b84c909a204f412d84ff025a00f404080c7079a02442e480452032092c29086b701be09840de90132282324c2008d15118d172612d84ff018e2da463191f70ada127c87c85c919264e74023804907263c322e4c25b0b9236ac8a045c99af635746b9828f1349092e15980b301a62ebc1e680b709a2273c2ce85a5045e07441f484c9027a096c331812d007a08dc0638045003a4064290841903660b54142846505b61ba49d58b2d081a092c30e851f09aa126c27483931a9a355423a821889d313fc7668ee91d523b7c346829c893713fc649849b228232245a684750d1a364a24dc4ff1b4e)) (q (ReplayFast.packedGroup 6 0x12c10c82f905ee213c54c8a5f033a17b454e404b815605040e1804b164e221c552819d21c20d0c65b8a5710fa2d3c3b0808301b204543bf879709b5012e2f880ab0cea05040e184cd03aa012c386875902d244bc07c8a99033a45ec54e85ed14bd012e2f880ab0cea42ac3dc86e10e36434c37284db09b219243258c65009603843c281189103273440bc44313e91bc640b86f090f744bc464485b88f249e21bcc37905ad181639287e10c0920ee223855718d11fa62bd827f10751e5e19c8067246107fe8f281fe8a4f0fe43cb42af8afa00d40f687270ede1fa441283f30e461f6437b871f0e6631dc293885a83ff07fc157452783860fcc83292d318be216c29385070d7e12d48dd91d685bb125429042afa1520aba0ffc08105ba07fa431c0bd0851217e24a8a4d003e314a42ecd9707f2363a364c4870d91216642c839314b5216669e8d3e80b3033401486ef0df201640049074866f0e4c3de41b5866e06d218dd35706350e163dd85e718e64d5c1c28324844717c4111469780921a5a425c40725e51e5e674902b002600543cb483d80ee02f41e34005800a07ba41dc0370eca47f45bf8726907347f40058c92906b007405146db879a190e00e92f288bf117c3d487290ec911be393803704fe11ba010c0210c8517162e286da88930b7422443af85ba0eba24dc02f093506e61f281b882f30b740bc482d803a3462229c58108a514c616e8530870b1abc1c245fd803a4b8205dc5fd01750a6e161829a90432cb471f481d83ce212a409c659157513962728bfc8d8b1b14187447787e611da18dc31b1a2d018630c80608ff711fc48847d585ba3992176c59127b90ba617482ec8f2b110421a8ac48f1f143c10a46ff80821bfa3c1c3e507c60f3c7f947758b4e20b23abc5c116dd16569fc900a82b30c140ac44a98952129c2ca837c81ab03544f946f18b6a0f4c60686f1205a110c82c47359386282412589b48e2b4f5c28f44a3894626ea373cec50fe23dc227cd0c304710b261648b4109f2241c59a843b16f51b262408b9a8d6f0fe40ed429d89ae0f7414e469780ce00a406681bb0dcd19862c090488c2703341cb88108b2f15fc92e85ae86d306c40d4818c837740b43b98049083606ec1b4453381864b04525451b9fae371c1c48fe8865716a4132431d863a3e4c23a8f76863b120c2398f72840b16dc031820485bb0b7400e91fa85c303ac90142dd8b562e4c05042af814247ea132c57f27be1da42d7420d8d6e1a9c35786131875062e4c3898b114e26044ca8421131d01d60c58075026d062e10681c900ea0424141818b0216007400b8cef2022429413286610602060c34b85a90d0216b415780c319922e4c2b28939065508360e4807502120a0c0c5807104120834157c01d0b5208e2141c01d002e2cc20c5c10b020a01d40a5801d002e061c3af93f30316099420f81090392007400b8209166109960a5825105b9062e364859712020b8203ac14b063a007400b84cf099201d40c5810502122ebc05e8283030e24bc13284650d6a146a141c075003a13440c5810502960c745d7810915060d640968179041a028411c4229884e08a4214418b899e0074268814b03920c742648d13031619c443480170d021ba411393f10e29062e3388869003a005c157823880eb132426784d102960c740e4801d002e01d414185331d06062c8b98d130e2b005c1578239235e477c5ce8992855f19bc157428390f201d6268814b063a007400b810502122ebc54180bd0e2a145c0c2807509a21324084814b063a2ebc0828a83003a005c05e8283021625d49f9825080eb04b40e4911300ea143c8d2855519e91c5626884c90212052c18e8baf020a2a0c00e8017017a0a0c08581c921ea223c9f9825125ea159403a42838306061c8d980770f7619841e582830aaa111a387cfd108f23a1a37ac01d11611b6e11393ca850f0a1c3ca46d984d635ba349c033248d0c5e18b8313133919e612d929b04f9190e2b78b0d017515862b08caa8c7b1b3451746058c424a3a2fbc31509f619e4294885e8b931b1c18982b10c9647841d443af830a1122045d06d0e4e1bdc38f902d006616d403383af01161354929409f803a04bc096809e8adb122441a410384e6040a2b4c57b005a498a2adc3e7019a32322a2c58109d30e7422344b18c32492a252c38d24a9126e1ca927c88e30e4c44d4449825e1122226c01d020a31ea224c01d1cf910be37b9074883f007411c440d95e6102c8bb43bf9d860f6476543b9808e063a153c2a717f5066e019923f248903260cd80c902d50e160db842e86f326444ee4375a2823f4a0acc2ff02b1043e0878042863f0a0469742d785ae24a216dc35901410b5e49282d727ae249a16bc63712450b5678788971e2909861c2909e849726cc89742338af62d320f2c1f316d902c639580b083af1b0434941d19f963efc1ee8fc883730fbc4a24135826e07546ab40efa1ee43e4077813483670a0480d418f805a309a0a3c109020a07940128147083d01d60968109020a07240f2818f003201d40eb89d4831f085c10a8a830de905de41e887282cb2ae4467843b156104f655f843b11a503de0d880f681e70d1c62740df932a262c21b8986816b4f7c2c18c0724962f7a04ccbd1174d02569f487570731023e91789c6804f0cdc36c401d81be) (ReplayFast.packedGroup 6 0x1f609b8109039e508c00e81c9026645fc08f813721b208e42d6801702122c2c08e81b70216073c2f1807d04a225d4133891d088a061444c898c888b04dc08590d9023e07240e78133003a45fc2f181b7023a005c0848b0b0b5a08e403e825112ea247409091491a2a2e040ce407d8a6201f4104891d13c61772099d2c30a2a12a40908133088912a609b84a902164f5c51e44a9839212a40ba8485039e12a41ac83868953073c9109063023a29121bdc1ad06f511162558bff0cae1112099c121003a005c0e49063026604140848175009e02f40e584a90abe43f22e5c64f0ce5172635f880a8b1715dc88b81ec8a1f3a6428745358a6a08e22b3cbeb04d617ca025c383009514d6300822a8097012c47241c585ae07140e188a88a1f1b245cd84731d2d02b645e8a53146a02b45244385870a0f9c1f98f20870b379c1f28de483ff07fc1c2450d83fe311a280c1ff0ed109960ff8264813f07fc04f44fb83fe143a159c1ff0565051e0ff814680f307fc03c413383fe04ca247c1ff091d0b660ff82d882fb07fc0be44e583fe2ada26dc1ff14d113660ff84e4898b07fc5fa449d83fe19720e5c1ff0395124e0ff8bfc890b07fc68940ed83fe03b2235c1ff182911660ff895a889f07fc32d444b83fe127221ac1ff175d10760ff8b94835b07fc0d643d783fe1c5a1dbc1ff0dd10d2e0ff85e6868707fc36b432b83fe1ae2194c1ff0d610c960ff8628854307fc2e5422983fe409a110c1ff0b15078e0ff856683af07fc29a40e583fe03920e0c1ff064906e60ff81c0833b3d847b38ebd1af211ac7b2416b869646e441b8b528283004c814413d8ebe08e203ac0750611023e16b892d011d0466355870a822f110c21b88da822b0fbc8a04113881217f2070c1b91fde0f5c7ff40d9a35e1eec114405b81b239b402d803f003a038407fc3fd0a19038e21a923481c3391c06c8e6d1a72011c71b802d1ce639c40708383073a39bc227925681c3036473693e500b7372c69c8e3700b639ec8f6805b1cf638dc2bb87270dee39cc0669075001203841c1881081c31c9c37b805b1cf639cc8668e511c6e41d40048577006631e473883ed019a06fc046871f0f3e036473685810c26204473b838d1cde1644884861d24de036473691f723f2122c73a845508b213ec91083f91cf1036669c8e371ce60e4c06c827d213d036602d8e7b07ca39ca02dce730c32016c73680e1079a0362070cd3907260384723405ba456372c02d8e73073a39bc0718d390c320204a088e711a061a5a02dce730c3247fc73c8d391c8e011c9098dcb01c638dc01680cd07d6016c37586f30d261d5c72840e3870634e407f80e31cde0e3473940ff9a7239dc1cb8e7281c707fc30c859106564fea070ce370afa49fc69c40d9879e424473840c9803a1fb2041c1ff0f1d012e0258b2508862afa025c43b01c100c64fc81d50062454c28989f10192012c0ea803122a613d48bf81cf003a33f445880d90d82020a06cc04b1381020e0e18675225e0d0c8a787610eb6020c4e6877f0fe610e437891228193012c0ea803122a6131426184af22fe1b3c00e801727ae073c4508941129210e40e389510bf2257c4ab8649128233f42cd80a10b460ca41fc882110262332025c2350063036440b803122fa2732018c0d900964f5c0e7801d0062257c4ae89411452258435e843b038e25244a88b09216642ec8a584f50d4a255c4ac86490192088489988cc8193258433a8941062600043ac871b0c1233f48a7403193f200c489789c0806303640e1804b003a005c9eb81d500020f343ae87610eb21eb43a08713006203fc221843b022646bc8a590390c060d845668a9f16ae0edc58484cd21762e2c18982f709ea2d2406486490c72293c654917b14ce0ac408b82a10dc2124c313848501c604fc0f14113803a2c8409e8513161103fe06c8b550a26452c5848b2501c310e456840318eb61fcc3b0877f0e261d649eb801d0002050433a850109b62a141d2903916c21af4018888515462c9418982f7083a467438d8647161d00c6225850103860074221843b027a21c454c84cd21660bdc51686a5068632dc064803101ba43a443e8797022a2c7a06cd3d7039e007445088fb11fa03fc47a811322fa232451b80d901c1044e0ff801d01fe23d447e93d711f6073c450804b03aa234c47291af20720e9489187bf0ec6038436889030cba21445c840e1803a23f407088a081ff007447c851322962c24472813c81c3007443d40d98a0219d40a081c50ec21d6c389877f0fe628b40b584db09b2075c31c80dd01fd012e37a93d7039e00041e6888122fa2c2427a85130096257c4ae8941125625844ac85f10cea172457a89368097036485986a50d764f5c00081c300962a9c5b18a1f16ca2d6421d80e121c2088410c82f90562213c53640e1965206745a881410156070c3b081a3022e2bd4536404b8386036485986a30d4a1aec9eb800100962d5454f8a1916ae10ec89780ab0be22c843ae8759033a1d048558b4921a619240fe863923c6293c53e884f14ce0ac408b82a10dc208ec9a8404b81b242cc35d81410096286c55180ab05ee295c43e80f90226442a06cc31306322842025c43b0cea070c85986a50d764f5c000804b143a2854508819d05ee44bc65b8a170eb21824430404b8cea05040e180ab0be2))) (q (q (ReplayFast.packedGroup 6 0x18dc4cc434181ce05d41fc887906810f7e94c83de87eb451426943df89b2124c1eb8b23092e139a1e8c38d0d2d074607081d0878b134c20e851e8383132c0e043c38af24f021d6cff91dea3e3c74a81031f9509463bc82508757060c09b43a9802e0ea20cbc21b032e2c321d4c5f504710006000845a8537000414d438580021f421bdc001148d0d76000903086a300048f141a38002068a196c00110190c9600087d2863716ac91042e9839244140c642e5916a274c2218a0485ab3b241358f5085a3007445a42ad9d06418a06bc0d717310a7e30389e0834301f440c4001853e00045638acb03420ab41688ae308fe12245458ae5007a061400e809f15c212fc1e68adb159e2b0ca15835d0ad10ab61568ae305a3068414f866115950ab60d08001158e15cc14f8acb0a522b3c01d82d515820b441a88767205a0ab4561840107090b4616a8ac107b22b0c26e8a210aca43f457287650e4e1dbc17282d107b22b0c5108565079a230a172c3d915860f3426e90af14de217c54592cf15c10b5601d852908a21f3490f83cd08be2b0c9278ae485a3056c0c2818915ca21d4346832d15ba18c407a92bb10662c1c1ec8ac2834300045638adf05a20b5457183ef28621f1c3b681a085ab0a7c5658adf05a200045638581007e40ac80183cd0f322b0a168c001158e1a2c14f8acb08e6120c23e848715822b8c5458ae5159e2b84168911d06b2155c26390f885a300b41e683fd158616d42c542c58306112214fc001158e0a7c56f8acf07ea0b14572848702be1d9413f8b76858b0b54545868b05a22b8c1748ac1058a2ad41cd883a85ab0ba4560847d05aa1f2c3e387c90e521f6c3fa906d076220140be825b10ea2b6442a8adc858b1a2c1688ae30a5a14ac0738a8b08fa0b543e08b930ee60e0ca108ae0853f000456382e915820a7c5458acf064a2b8c1f982e515ca03ac1628ac31066293456e849504d62ad41e1909e858b15cc296831b05890c961748ac10a4e0c9456142e585d22b0414f8a8b010214a4295834509120b9426e886b16910a7e56783a915c611fc01a857307e60d443b88729010212bc1bd8ac305d22b04836826b053d0ea61748ac10a4e2b0c56783258a5a30343c587290df20f841748ac100661d948369237064a2b92174c2e915c60ea456183ad15be0eac545846d08a21e843d983f90a5648841c184ba875b0fd43d143ab87f2488a1d4c52d181a1e1c3d2845106362b3a174c03505d10e1626e8afe864b096c0ad86fe863730343c587290ae61e4a174c3f30f990b561fa94308003000416a82e915c615e41c18acb006a2be43e18ac3158216fc2bf8b6f041a33ac2cc8617064a15ba174c2d507420b541c180010a562b2c54582e9079a0fec2028ac315be0eac23e87b50f0d0ba6545858305aa2e5c56182e9063619ac56d431b870614ac25c87b1205a0eb462b8ad885d312048af8ae485ab0b5457182e915ca0c6c1d48579058a11d457c8385158218641e283c315690f1649c8c6887870e2457043a980022b2a1c2c31b05aa00041bdcacb15c62a2c2bc847f05890c6e2dd8ac285d30b542dd800105cb2b2c5618ae30af2122416242d58b7600042c18acb15860b548ff8ade85ab14a41ef83ab0f0e1f1c2238ae5090e509a168c5290e3a0fc424187c4858b0f6c1d5904f22990a7e4198adc83331304365829e800318640008ba10332178c1e6840b15b22b7c5618483075a40b43b381a1909a2b3a0ccc5e308122b8a000d1a70462173c040801d05a2000403885c1222a0b1420190ec8003000434f852d0332068434a88eb20de2cf2168d1a7003a02042e780010d3e14b4294819903421a5416a85e3080640e416888e920de2cda16ac231234d0b469fc8683003a43948948a8e855b0f64a1541f1870a0b520ecc21306360d2c2ae8565023e0b420bec68b08fa1c0a0b8cd891b020fb469241479d7e0fcc76540f380b61204515407d82fa051c03e84cd099e07241dd903301e605c48b98879039f1434144417180fa133c0e785dd01e60ba40a381c902fa01f426684cf2066073c0f890ed24420eec0b884c3095e389451e8845187e0f0c1e4842d12e61ab406982e5130503ce0e782e902fa01f426684cf03e242641dd84c308c205c40a381c903b2062426784cd206607c48769221003a21e4145827d21b210a42ee88bb11ba1e7407982ac83b3073c174817d00fa133426781f121320eec2618461028e0724876922102e200740ed854310522af43538239139a21e4025932104562e745a181d885d3073c03e817d02e2051c261801d0a2a0534575890b03b61a8c89484ef00e6417c11c90f7235e245a128d1af047105f603e81cf02eb488c050417180fa133426181c9090a0724881814780fa133426781cf0392042c0968359028e05d40b8814d04a217720a3c1cf00fa13341ac8109020a042c26184cf0392007400b8435017a05f428a8187030a43641bd844507522c440a3807711de0ba41e88e24875300641e283a90142178a222c07d02fa06140828109003a005c21a80bd039e13341ac84cf021614549ed83a907a318642cb43a99c4a1772174c2e9151a0c9a128c249091e0f420bec01d00fa041408484351506076c8c4823882670ea49aa92a880fb168409b8109020a01f40be8a83003a04cc8bf84f880fb04dc03e81870b41) (ReplayFast.packedGroup 6 0x1e02082c14902124f8408c807d020a178c09e81830a9104f603e801d039206440bc835b025a048429889d2820b042c0a48109023204140e4801d002e05cc0c18e8303722a0c059801d027905ce08493e10392105c08c801d002e15fc1328b6f249616fc33e4149829204240e4801d002e2cc40a58173021601f44e785d713250f7e14783de8a1f21043f2850e87c309d44b8419b87c2066a070c78301c106d60ef81b48b8310fc3ca4175807605d22ddc6150b8901e60d8807881170f8404544eda60e13b20ddc38d037516e613a8b88888b1114513409f807a027a03cc1a500f116be1f58c5d076d16ae13182771c6514b635082750a5916a654284791459168e0e993948b3716b4910415d82ba064c16b45478326151a011c023233d16662e885c88b2f09dc13a8e428ab73c3c0268fb684bb09746d145438be2425229acd2f0cb24932298c383148914be6228ce1137514b61318dd689231244272452b84ea29ea246c48d007600cc709448d93463b8222ac62108da123422a43bfa6d6005c43142d5877e2f946a780291bb901ee28f840e804b02f4012807b0e6108be11782d48a53007494f451587ca36020b2d1d100f701ec0dc411782ca045c57b843911c114161cf82dc89f3135491c44f18136010a059c0b325e113ae213886301d2259a0d4c1a92809139e00e91de89bf18143b2449b89364b3a163c013058d136e26d81d3026e04e4853811d1726291226dd0d913a5001e335828f05721d0c3a4873d0dda001c93e44d98af609d433591e90ad1130624a8d1509be47e4027843489371dc4377849a88bf164422f44bf8b2205fa25dc1931a420b5a25cc08505ad12ce2bf817e817f007405f44ab8ad6250a117c275127502460488d8482274f5c8ef4091845e02449f28f751f160e4c11781131f2a18648b88ce31279044e7ba8f8b07260f9449e4091845e3b1c0898f950aee0e0c78284ab1f0612cc04880c724d112ce7ba811311160e0c49e44ab82263e541c184ab1eea0f6449e44ab9e0a3b1c0898f950aee0e0c1ce8f8b1efa495c3bd872924e5044e1c1822f1d8e00b430c840d1e0a011c8b88f8309560e7401f840902263e2c7be93831e5e495c2dc84270ef62ce494e44ab870608bc7638f750afa18648b88f05008e338c638422f9e0a04647638e010dc63e2c066855b1eea12aca088f950aee0e2c1f68ac907060e347978f7d0f761644117817f115a0b941fc8c40895738047638f8b019a3e0c669873f0dee1c9c2bd927289530074048448fa63a37ea22fc39f2609116e36c8d4a82f705cc0bd81b888b300ec2824039807200dc97d44578aba15540bf42218d0a0882228c3b7044205fa222c43f087a2452217c4eb09d909e601b827924d510a614092f4881b007486186190afe492c2ef8cef055b24c411c417f823216ba051c01d002e4f941d0839d007e1604801921924560ab40519199207e25a2051d3e50742005c2c0921920922c2405183cd20060e7401f817e855b042c156417f870616b409b8cef0b3e4d7c41684b302fd0eae34d915b0ee905fe54a816b1646378427840a3802e4f941d0839d070600fc2c0884b25ca02440bf83ab014640fc1e6840d218616b42cf8b2302d62a5485384b2881b40fc97280ff10921ab45fc830b103a0a221d5d3e507420eaa0bfc03f002e4f941d0801f18f64a4c0bf8b7081ff046411c4091807e03fa036c09100e201b429a44038d163eba200c581155a44ac2d743eb8d020eda1f1cc7b207e21221efc72b0e7a24d48d143d79ba239fc1f98e94833715dc0cd43c59cc60f1472f83d71b920fa409b43d79a6e03341eb8e6b1c6a15dc6018e4487af0f7c30c80cd078a397ca088e6107aa186471a85811c8a011ca0986eb0de61a4c1eb43df878a397c71a86190b020e5c7338ae91cd20fac2bd8ac907af492c72743c5878a37241ef83d71cd50f7e1f28e351c5e34da1ebce351a6e0e4c7998d37072638d41a283cf07c6398473485bf081a28842f2827d227d0f1669b80cd07260f9c71a90231c89069e00e80170aa615740d3407580ea0c3a1dfc035005e00ec69143b5876a09d46e743b59a9609dc699438b819a15dc92288110e4e0024217420f811e1ffc0a9869b0ade083c8ad43418d1a3ffa18dc1d319790a9e232828782560652136c5b5067207b42c586350e3d001613d857b0c42176c26b87ef0fee1e7c394800508ad08de11b8d2d071634aa11bc397071e387208cc1190b56028411acb93026d08c61df8ebe8233046405041c18e4a153c36f4175805a4e8a08cc5a30b5216ac2cd8237002e039c30a861b02ea1e2400a81c1023244b40ebc1c9272907061eb8493092e070208cc5ab03ae168c1368789046e08c4248817507f2039c2d4859b002e0a9c08c910508d20f1208cc4c303ae08dc11885a30b561e24248861b0c2a08d407385a90b36005c269910503aa0d04143811909b50a9e153886509a509b630d85a90b560c6c1fa4119846e005c08c826c868311645be856f0a5e084a18dc4c303ae16ac11b80170b36168c30a861b07be039c5ba8309813227ca0ebc5a30b564a141a084af01ce08d430a861b04620c6c2d185a90c32166c11b801708260ed43dd856f03ae3154144830904fa064c4c089970ffe229c7018984861308dc00b830902324b5a143c289061e1ffc13e8287131a)) (q (ReplayFast.packedGroup 6 0x15742c880b11ee103ee17d8252819f389426e8248812b0464067855501f6086c6cf8f0f008e155c02b8fcb1dc215ec7b8809504ea15a47e3871f0e4a19ac39587e10e8e0ae451c81f9051a3d542a684d90c7e185434684291f3903ee02b8fcb00023ce47708ccb0f7631847df84111c4a384c2da82df0ae21a1c4bb89e50be214fc7b840959b3e3b847b885690e3e40b439584af00023ce40678555222a015c7e58f0f008e169c058836108be03ec10d822d03f207dc2c3828d051e3d5403c81b90bae32fc04a81d5140d03ee0008f390f7608546308fbf003230cc70940b19e1e367c77085690e461f6438f872b1f96000479c8fb701620364647821b0f764cc46308fbf1f3a2ea42da90ca819f3b846cf817f07063c3c02391cf1ee1015e00084ad1e71000677080011f963dc430c857b04ea4f7c02b84b307063c3c8e68d9e80af00047e5861927be00047e58f711dc2367c2b487270dda00b433182750af615fc30c81fd00ae3f1c2d68cf10e8a3edc7878323008e324c06385df01fe0ab4031c0c306c5015e0008fcb0013186428040019b3e000409385b71dc215dc01680571c2607b438f87270e661bb4103800900c6033c7ce927b2525033e7708127005a15dc0f6871f0e66438c7df85b7040e002400080571c263dc4770826f005a15dc0f687230fb21c943aa868d21960bf41e6815b1112031c6494069803a44da02bcee1005a049c2bb8c048003049c2db8ee10aee39fc01b8d9f1ee209cc0f7871f0e4e1c9439187330e0e1bb43a387d918be081c0f090e300120034057806924aa015c5cc80fb0386000406786fb0dfa1c04855878d0fd605142ea85d30a060fda0a2cced04460a5415c41279dc215dc15e8145024e05a47e2921d051a3b8473f87650e4a1d1c7b8827505720a347708e7f0eca1c7c3958f710cd6367c08c8f0f0bae468c0268587012a0ee20b4cee10f9e39fa093cee11ee209d40a282bd0b6e15dc0ee8ccb01d2049c8cd921d04b20a0419a861d1f3a0b04346874f04661c7c39187d903ea502a093c14502d2384c01e8ee11ee209d415e85b70b9e049c926824f203601cc0c2809303a22622093cee11ee209d43a787230fb21c943a387e1051a00f40f385cf05023e7486583cd04d206147e481d10bb601cc7e281270cfd09a67b88269013e3f1a134cee104ea05b633582b8828b3b847aa81451cfe00dc2bb826903de1c943f081691c260afc7ce82bd0c46203c7e4818902d905f61e6883482db0a2418641459dc205140168d9e828b05a470982bf1f3a060c15e830b02d2384c15f8f9d1dc2060c16b803d01f215dc7b8825f03de1c7c392902d0fc2188c2248fc7218605f43358fc902da19047e1870d08da3efc3dc8525028a0f3491c41f58aa214fa0b4c1691eaa07d473f8ee10066020415e85b70aee173c6658f7104ea07bc864871f0e4a1c8c81687e10fb220147e482c31f3a0b04346940b0be214fc9d284f91f8914fe333866906b90b0e074828104ae466c315913282d33b84019857704d607bc38f873d1ee205a47e2853b1e1d05a6770826b0daa3e740fa8e7f006615dc0f787230fb220147e4818705ae1c9c37b82c30102173c29f816903861a74349453f806615dc13581ef0e461f648648623010216dc2e787110fce14fc32b85d50d3b0f349088e248caf17c480f453f8aee07bc39287e10cae46d431f41f59dc215dc2db803300ca14fc3b287230fb220147e4871f205a02042e781f51eaa13e6419937f1f7e389427c41f59dc21d9438f827f01f208ec0fa8289105507d60fa8f0e8a7f3b843e78fc48a7b20cc1244209841232a40b740f781ee2eda0d4c53d035214fa34bc9c31e6a1a74503434b94d60d2a34ac39501210c469e7893f0afe186443f831085bb0e6c16e46858596331214cc1d505311a0e00e88828cff11941424615920a18542408e7e8cfb488c81e467b873e46ba33ac2631d71051e0a38dd880a706bc0d880528cbb237403993ce871f0e3c1cb8f7a8cb7041418746578aee3282325c7e3203d19267518c708c8f3ccc7624039807238e202ed39d00b906ae18281aa8ab73f2c058cd9f1dc23c3c7aa802d051e097c058855a8c8b41e40f746398912216231ad3d713e518a608290fa8c4f33144144617820a1bfa213c36d084d185623f89048b83170408b4613899a103225fc581073a12fa13bc3b504ea09dc71d83891c71181e0e9867c81fb1c2424480fc87eb04ac89986a50caa0fd2302c105220d180e90284431bd1180698f85d68bfb1254a1991f887ab0e742f943d187aa0f422fdccff1b6917e633d867f067917d633b91331a5e191411d889f06490e1609f86770709094e6c682528be7164425945ed81d2041408845e79a522fb484b45d7941a28149eb8a0b0c6e27d22e4c50916d517161e685e3049114ae53d852b260116ae0b084268b330cbc11c4427884e17ec5b745678ace09d42d5452f8b0650449a48426894714bc2514085838602142cc4549820a45d229ad12f2636448a1eecb2b076d069600e81a5035e1f548824303820a0c0c1454381820a0ba21adc105026d0b662ae8380855716b45c9425d81460e8a0c8c7fb04b905e630182d882e70f74a0a41498a6a0aaa085d11d073a4b22082c1050b5a042c059413d8232107a084d37d2639041608c807d003a041417281870216) (ReplayFast.packedGroup 6 0x1dcc39587e1016a11949bf86310916125c24c81bb022237942c2858d23460dac146818d04b2121c8428e2b0a6e0e9c0ebc61b0da506ee70980e7074237443b2871f27c200545c387250fc202d423284970c624dfc696801123f2387402487470b0215ec33186711bfe324c15c82bb018e0a341918259210a065c1d440b587424f8400891f91c3a039c6e8857b1be602d43118e2d101e38ac2938e210b6a06d46f2418d870605a46e88e130eca1c7c5d987270e0e09fc2bd885b1c4e40b40c681bb1be6036c8fe41bb870605a46e887650e3e384c5d987270e0e09fc2bd885b1c4e488c1e68e2d0f9240b49bf84d5037638841fc94371c5506ee26a8e2d079a505400691fc831b488c1e685810c3202d41fd937f1c42135491c924b1bd9008e2c083a100461e241db8013031906c609e812393a632fc6608123023e44cc0ea86af0362004c27d8848836344cc357811f10a61c840c6c457042d057603e810503ad037e18e89dc814f029c6be404b81be160c07b8789002a1f9405a91ff02ba50440ed8939009610bc872921d185a095a025c0f70fca02d49bf91ff03b6504411c9039031a143c02589cc831b03dc132415d8bc610142c1934901ee484ca0887e506d21cc403e91de81ef184c06fc01701be03dc0ae91de81ef178c20289390b064f649a4941105ea1cc48c9839d05da0f540db937f04ca224a06fc01d01be03dc0aec39d0c3214bc2d68bbe81ef184c06fc7e5016b186400e85e30812101417485e3080a160c9ec82890812492c07b806b031a037c0ed88bf0a8e0c3488280b481bf4b5c06f815c831b03dc2f18409080a160c9a49411051201ac81c873103620da405a830d02ba4fb445f40f78bc610242028583249624e49ec8c0728220a24035801d06aa184c0c6842717e203da0c6ccfb0a8e4b5c0c68bf1063602ca0c6ccfb01322632053c41b1afd01ae2b387e50ace039c12d916d045e14ac1338617008218642c1801d081a0e7400b941109d613b4164405f803a352402f83830c3215fc9258ea702c23ad403585e3079a029c1d0839f1d6e3ac4759857903761d9c3de40a78c32017c2d68ead1d7210343358e9d09363ac41ce8eb70b5646c202fcd491d6e15fc30c85df04ca3ae422b83971d3a126c758805f055638ca043ccef0e61017e2c1924b0bc63a9c20484051d6e375c75d80cd00be021a02bc5ad27c201040898137099221e400a8011031a150400e80170b0247dc91182890ace22fc0538057270e0cac5ed40a78ce213242a084930611015e0898541003a4f84020818d026e0a242b388bf244613248828879007e005c356858d00ae104c05385bb045a4b5c2a340578b1a1ab4911866f0b020fec1ee8b2300ad06362d68b93026e1344089801d002e04c488281e3031a3a0c48941e390f240cc08981370992119488281e303fa13442a0801d0cc60b945ce81c883fb044c2a0816a83c713bc8e4862f0a1907267498ef31fee15ec26f418b8392107424241138b5a08d425784c9099e4f8433780e72442004443c83f90bfe044c35681e3003a4fcc2eb89d3116a27ec4f68421134d044e26480e710f24f84008922107f217fc00a8119003a044c5ce8671099212bc00b93f307d60d0c144818a83f3230413a85e483eb120c00041e788ea3f720f0c047273a0e7c78e41d180024f3c32341b3868a04ea0cdcdad072a116a07ec0fd18f905165cb81450b061894020922b01ce18645b7924b020a437c8ad8607011d063e0388185803a46320a2cf631b220e747d380490706473c769409582d200041d080950002001c0c78185028a100a0c7cb97003a160c3128041245618645b7924b19de181c1564185828a3ec204ac169000e00048b68095030a0e743468fa6830b0e747f04095a2da0e0c04a8dbd00923bd42bd818e812b45b404a804907061a342b9818f1da505a65c9800082b7041422441458d1e0d02093c15b033504462c0817e800f001c00040ff8a26168207ac01d207d033e226907e816301042f640078b02039c058825b0502028c0038f1d012236e47ae8ef10ad20a3c38f872b009a13a47ef400781ce15140038d811abe35d46d48d531a5a0a3c019804d0e5a316a003c0cf203a03d47628ea51d6e31d400340f58af607bc39386ed01ea33c478b40f58af607bc39287470e4e1bb407a8cf114723d6207ac57b071e4732067c66b1e0636041c788ed1d8902c6082861701ce010415581b3022212fc6778d2f01ca0c8414c8f0301223e246c08f4d0ea23dea052c4290a5502566de868d1b21015e19586328003000479c81190eae3f2c7708f7100023ce413a857b012a015c2a786230c423d547e2874f0e461f64052868d0d0a3e72052c0710bb20f3466282a70596029414540579dc23dc413a80570cc608cc0008f39152e3dc402b8ee10af61a347ce8ae71e1e0edc7e38d9f09b2300c30a80c7253d025608c85d71f963b847b8827500ae198c0008f391996384c246906d0e3e1cf404a868d0d121a1c2e88f9d1e1e02c48f580cf1f7e43cc15e82cb1eaa0a3c12040cf8af6077419c826d0aa216241ae40b19dc23dc413a906d0e3e40b40008f391996188c30f8f5506ba0b2c2f790f3181a3efa04acfcb1dc23dc413a8e1320da1c943f0848d00ae198c2bd833b274a153c30e86231f8a44847aa80f5019e119a02bc057012a)))) (q (q (q (ReplayFast.packedGroup 6 0xe4600e8430871f00742e04379802e350a1b5c0170c0d0da600b85f886cb00742cc435f802e16ba11ec01704790d0600e8600867b0074248433b803a344219cc01709d50b1e00b82c6804b005c012432b803a12aa175c01d05d50c8e00b83ea864300741f1431d802e0eaa156c01d0559083e00b820e838b00740e240ad803a02b214fc01d053d0c2600e837885cb007417242fd802e20f217dc0170ee9045e00e8116829f005c0a742f5802e1a02177c017195104d600b813485db005c1774125802e0492174c01d12c90b7600b8a40859b00741b24151802e0542164c01d11b10b0e00e8a70817b005c05e42c1803a111215fc01d14e90af600e84e48577007463d42b9803a1f5215ac01717bd0ac600b84688557007486a4299803a33ea14ac017089d0a3600e929284e700745cf426f803a15aa136c01d14f109ae00b833c84d3005c265425f802e194212bc01d2359093e00e890c848b007446b409d803a0272062c01d0189090600e88b8847300744544237803a22da11ac0170add08ce00e88f0842b00744574207803a22aa0fec01d11a1078e00e88a083bf007447e41d9803a23d20e5c01d119106f600e88b28327007447b418d803a228a0bfc01d1229057e00e88ac824f00744714017803a005a080c645111903f6058826681e713dc27e40dd8062175c4ee843d1475016e08c85d6806700cc6a6403f8c622f62019c0331b16364401f8d9907ca016c6bc403f8066362c6c886191af200fc02d83cf22e2363a02dc0331b1609d48a0909f08fe120c23a8489151a36546cb8d930982016a01fc0331b16364469383e7262a3ccc3f8805b07222a3424184751b2a365c2608d928067364408080331b2200fc2c0911d00b61d9413f80f30e4d00ce01f8d271b220fb42bb803301ba016c3b2827f0e4e31e407e885c81bb03746bc403f9b2200ac6cc803f0b0236448158577079a101c1fe8d971b1e1a2c35987dd0fbe1f2439487650146016c07386171636364c26b9436820300ac6cc40f380b6349c1f681fb1b1e03f46cb83f90a4e277491180f281fb349c0af8487020103766a68d9101ba365c07e8b931612178206ec0410b02037207ec0410b0205fc6cb80dd81fa19841af80dd1a4e049c6c7417f81ce11f46ca40fd8b0219841af8d2703f6363a06ec25b04be406c6b840db84d63d4a033c2550acd01666a58d8902e2427c0fd8d7b1afe0fe492040298052063476d402980b200a45c9805a805303e401487ab1dad01661c1839d00ce3b643308ed31d9e00a476b8d4d1bb6036c1fc852724823b5402d80dd00b21ea422a40db9d9e0f44768406780523b5c6a68067129e13d423e868b11fa10ac5af4067a43600a476b8ed3073a0ff45c783fd09ea11f43458b5f157a2ca2014c02907d2376a015c619009500a691180e7010200a420280fc8053039c0408d4d1db600a41fc894f1db2064c48f868b003a2292014cedb0ae6039c02d85810742353401480811da2036c19c80670b6a3b54015817f097e16147508ea303be1c62015c66300563af206dcedb1da216d46ed80db181a106416e82451da5036e0e58ddb1da2019c07c80290f0a06f406d8eaf05160a9a0e5c0471d4106f676883390dba077c75040fd923e0f340c680fd1d99063630c804b1da503f602d827d01f905e64ee8833082105ce1f989dc809700740254103803a181207dc4d502e5035e0e981d8818f11d42448e8e816b3bcc666834e8143096c0594043808602d41a280a0808737fc05a8ddf0afa09d402180c71a5a324c0238de48087010c696404d88fe4502021c0b51bbe15f41a2848d04ea07bc39287470fc21c9c3b781bb259e38747148043057206346f2828f154237ca021c0b51bbe15f41a2848d04ea07bc393876f259e38a40dd8e1d073e010c38f872b0cc60ac42f9804d016a4b3c7148ddf037638741a281032096389c1e690a110be0922021c043016a377c2be8345091a09d43a2866b1c5234b40dd8e1d073e377c13a80b50afa0d1424681ef0e4a1d1c15a828d037638746f2828f1be61d143318755077617cc71680fb1c1610a40f14043816a377c2be8345091a09d419187450cd638a40f787250e8e0ad41468663002e1d540bc8d2d037638741cf845f0be616446f283bb1c5a0a3c6f980fb1c16166421482cd1ba2010c0e5848901ad03ee173868d01f505e60bc8e29016a11fc05a8e291bbe34b41ca881f1bc906ee1c4896282f306ec0de8663016a377c2be8d2d1bfe117c33786711bca21bc13a85690e4a1f843a3818d147214146f98179018506f610d81bb1a5a08b405a8ddf1bfe0e7c1dd8de50ad2011c38f872b03ee0a340de81e39ba2122423141bd816a0d1463486a908c506ee70e80b51bbe15f46ff8d2d1bca09d41c491cc809b37446f28119016a0d148d1804d0b0a38741cf84b3077638b46348e270d52142c0de9140831b02d41a28e270d5249b205acddf016a38a40c68dd10902384c0dd8663097e34b411b87e8837706346e88ddf0eca1c9c3838b87016a38a4240922501b637cc3db846f1c4e119424584bc831b001c7058dff04e202d4714866b012a384c0b481451c5a15cc0208ddf0b2608cc391854f0fb2432c1e69422816b377c70980b51c4e039c6e8864d170e1e9a05ace1301ce0e849f08dd1170e34b400880150eca47e438f87251c3a) (ReplayFast.packedGroup 6 0x42842ee400f810e054c04f812d099e041c086835904b61fe40ea807d08ae48cc08c81c70776389416b90f713ba017c16a815d00c2107c041885113be02f42ff8045001e01962eb89c90886057a007c4ff01f2001c2e18043066a341463b8065001e26bc4f389a1038608fc9a2415da1b204f4030d03913bd017e0a98087099e48cc1ac809f020e043422b81c71c4a27743fc8119077643dc03e831f21b2246449080610752017a0a9c087099e04b4083810d07ea115c3fc81d502320eec0ed813d177206e40ae82851b1a01e40a98533047905766258533002d04960fa89bc810f16840ea810d05064f5c03e81250eee0d643fc90c30a62148c65f808724661972077c1c301a1021e043924107464f5c1c3858e810f21b435386cb02ba03bc1b785a1026e021c4ee81d509c610941de84dd10ee0bbc09a8b81067d03be092837f02c2157c2a981d513ba0d5c0778e4c82c304941bf855f0aa6057443686cb0d46420c4ee90f9078217fc1de82ef0a621e6c19f415d83aa05747dd813882bb1e4408e8f1082a32a449eb8a92828b11040214125802200640ea8282822f37044e140f381e6158a087c2c3163103de3098008813f041404f406b84b601aa078d0c3001103b6004907c81bb19e42b340bf801223ca058c1190559026e173820e80ff370c22d400588e60012024c049094901ee2bb906d03824482031c40d001101860b4801f88ea3eaa004c619003e0024132404b82d2079c0fe4009803e131c004402183860b4200fc0090242007c00492330c3201840258373026e0bbc03180210812504403f4021803e018409b800900960dcc177861912720dc403d809b0572074c20f85a70041026e9198619144a0184004804b06e6018c00f813705de48cc1ff807e80c718642d3924a8097018430c8009094e24e403d801f2466169c92585df0b7e0e8c12e804b06aa04dc1b590fd0d8a0512030c00900c217cc00486190ca619cc2bf8c252496177c3418063126101ee00f8303003e186403d841f060a48cc04d840b26bd026e30c801f00f606ac20f407b803e002403d812b0c3224e46c6407b80121864095807b1272007c0c08187013608940e7409ba46601ec20283ff030e102c004862909e2049203dd23300f6186492585830b2901ee1068721003f002400f861904c60db42d54009801202b2029c2ff06620cbc24e40098c3224e406e809b01da186426880bf05fe0c1402984490011014e0e980b110f220bc286400981da037404d861909a202fc1828009068a014c0034009801248cc30c816100f5026e06e86190afe03b492581612466026c204835506d5026e06e861901da12840b0923307460b6407881cd01360a0a078c009246601ec0c2813681bb0024230861901ba140426940dd81ba1f9409b40dd81e2243c12d800924660f340ae851f02d60372078c0ed00121a6431a851f0a1d03b630c80ed083d037642080dc81db18642bf924b041a1c8204dc09b021d006e137801a801300242bf861927be09a449c816125fd03761ba8efa803703dc19540098c3224e4004801b21f21194058c289015900260048619127243dc05880ac801348cc30c893921ee0ffc00480dd21be0da427940dd801248cc30c893921ee4f7c1ff84b321be169c1584009a46602b40868619127243dc1ff812d0012134c17d839f0b7a0bb2058c01b24660ffc35a86191272145c144828b04b20c2c1979032803748cc1ff861927be005400d857f02a102b60c982630c32007c1cf85aa81331194460401f8c32007c0db4081810205fc21c8b448103110c21b8232803f064c26886190102007c0c984cd057d020630c801f0326133414c405f822e0e4406e85d6803f15fc30c80f100be24e40408331065e4c0c2ef85bf24664d2400f84c525ea02c40d781b9045a0cf200fc61901e2017c49c808106620cbc9a4801f065209540d78130803f03c402f8081065e007c00d822f01d902060789233061e020420484050701020602f80f10c3248cc2ef85bf061e02c45ce93d926660b9c00080810a324dfc0638a508103103c0408bd3013202b2058c0b103063142078c57f0c3224e402f81932692177c9ec924b01e2098c30c80bf19f21954518868284c718640db422f845a031202fc61900be06de132819280bf06dc1c181930c3200041cf852b0bc60f34247909f00be354c752872f1dd506de1d08193881a264c035c57f036e1864133856727be01ac117818724960c3486f82b480d706dc2b38267081a033c1e4852b00d614b41318dad08b611ec066819284c709d4131805e879302441f08674833709d40cd83e0836f06dc1e443cf8c3224e2151c0c3027906de84581b6835f186492593df035e0a8c473833108d506de0db813721be44cc08f8629034e169c0a48659061e2d7447341b78c320ee42bf85df09620f24437863d036e0ab21e4c61912724bd409b43b98c322b5a06fc93f01bd0eae0828834875340e420f438f8c7200020f3c1e7071236aa0fec0e702d2450424f402980523b320f1c0c70001077e2448e8883b31224725417582ea179c1f68da68397078c0ef81cb0a6a07620e3d2a705fa10d20c6c4dd17b2159495383c9086905d62f383e7212d03de0e3818c807311640ba803881bb0e3c08b843303f9007600e80dc80a7007407b4017802e014a104c0170411)) (q (ReplayFast.packedGroup 6 0x8a40d6806080ef07040b58077137a27720e6c0090a3e14942718410804b0ddc0124083a1b20e0c26d80fd09a604b40e983330d4a08b48b3812b08ae052c041887281fb0e0c86c85a281bf074c1c190d9272a06841c190d901be02e455540df8706136c0d081d306661a9486c80df09a6459c143826681bf0e0c26d806f020a068486c84d3092a03f407d852500ee488c55780de81fb01bc08281a121b203f4076408580fa21444db805b046e283c16b808513c9001e0038b9c838f024c0e841c18012105a0d1c6bf0882174428481a2836f024c6de40f59c3600040668c80809313fc07a909f000201247bc41af84ee0f1413f8ec083570c8c18541a59b5a16e46e2418985fe06820c2c0bd1739052e14282670341040e42881a081b709d406d40f58b2e001476540a98c6e02a2078c2890ace068204ec1a100de159c033809d03120fa482288290c6a4bc204ec1a900df00f4082844901ea0274861807300de03764f98a070c6e2822037c0f11402169432f89550b9a097a033c0670d9a01bc17f81a106020c6c9f981d300ae040c2248635034a037415d814b04aa43dc60887151051052e0d08c1d0c6207e2081c2c705ea03d404e85cb1991019e03782ff00ce0c0415d907e80cf01bc17f81a106020aec4178103028604540334103826e0fa4037882f05fe06842b3819503f227ca037c06f029621a435182e3020606a2037c1a9030a063c03782e30d460d9a0d4c27d051606820d1c5c90fd6202430741a1931a264c9eb85c6832f19dc09f8315032e0a5c14981a32695065e33b8315065a065c3a9829122f1065e0e1838480933ef474380491b4d060e484847700020fb43874145897205120c0c05b00ca1104103417f84020d420a3c345028e08c41f7941f1d91028e20a87fd124222644ee40938012184c00493d7077101c602d86f5087627a2036c13d00e2024c036830b061e0ad4167824d032e028a0bcc009099a0ee20b9d179096a08ec9bb40a5900602945ce4171826e04341414119843604f2015c1190055019608c8064803b046400e40578232015a0b5c1190b89058608c836482bb04641a0415382320baa036c11900d9053608c840082730464128412782320b9208ac1190775043e08c82e881f7046416640f3823209b2075c11904ad02f608c824e8173046427340a982320912040c1190592046404040a78196463a051c5cd0469027e05580a925a1021e1df80eb067101fe5e5830a80f704bc02082bc806f0e7c2c8803680ef13d425180f3029a1522030c077018901660ea8060807f05a409b403786c608aa00dc35b003500ae2eb8341139610ec103400584fe0f12001cd811a9600fc6bd802b00b229fc00280031b0e021c6c480371a4a027c073809108fa01ec03f82cb21e600dc692809f007e35ec015805914fe36242b985811afe029c223409f807e35ec015805914fe361c0438d89078a0ed4243807a806f00fc6bd802b00b229fc6c480050006361c29480b9078a0ed46bf803724a1001600180591b0e00fc6bd802b1b12358c6a58577000a349404f83c503064b546bf80a30c2e29fc14e8d82813f352c01b80f9007e35ec0158d890aee358c02c8087076a29fc08040059a9600fc6bd802b1b12358c2db8059010e29fc16f4003807e35ec0158d89013e35fc2da80591b0e00cc34880871a9609e413d90cb078a001492887d71b06000c816861701f6090a04fc033007e35ec04f83c5017a0ff402c8d871a4a058c01f8d7b00563624348808701ce024423e85110f961ca41d88d4a817b01646c3803f1af600ac6c480330d22021c08c859b024e043c57d80e7097e06a204fc05901f200fc6bd84a90975016601f8d7b0cc2027c01f8d7b008202b46a5802b1b1234940fd80591afe0e0c1fc8358815b096c2f6807e80b3349401f8d7b0056016404f40a797ce0e74053409f878a027c043803f1af600ac6c484072082190c04880331a96120431d409f9a4a0f14043803f1af600ac6c48d4b076a07ec6bf83f90a4e360c23c89dc810f00fc6bd802b1b120f4c0b884a91afd00fe01f8d89013e098c12d8d4b24660f348a0803f1b12002404392330a260f3c1a28489118a43f41e2409f807e03dc6c440879a9600fc6c49233079a021c12d8aed1b0d021e01f80ad1b1100fe1a2809f010e349401f8d870aea173c6a58a7f09061c7452c81150ed635bc13d87d9006640ec16590f31afd027e01f8d871a96054c60c403f807e02f46bf83d9013d02f601f8139068a507c05e403f913a0d142e7815d198e00fc0bc8d4b00fe45020aec139283e0b846a58d7f04b60f648a0803f868a05746c0847f012204e4692803f1afe266c2608d7c807f36041a285cf198e04e46a5847f118a0244260803f1afa01fc1304139868a0f146a581391af505766bd81538912120c23f83c51b0e0ebc04841398a2a4c5205ec5cf198e35ec04fc7f11a95021e6928d631af6173c6638d4b262a0aba030c11f008a04c202fc3f30085011616d800f0ff2075403e93d7008a04e43bb81932186168408e83590a6232fc1798327279e190c66a4045a7ae003c1ac809f008a48cc12485dc808b003c02293d7003a177431682c0808b14dc00781a1013e0d649eb87f902d2010c022818d00be138491982b3147a079c0b9932080bf01f42914045813e05a400793d72466) (ReplayFast.packedGroup 6 0x36743018c671acd01466d3838d01ce3ef200ac417079a00e427f81ef0e4e1dbc00a884d082220cc018c0c71a8211c44844015879a00e427f81ef0e4e1c1c11d80010822319c09385130a724dfc06e80311a76373400a8e528063037c1c6803100a2039e22f813081bf1f3c6d040dd9d0e216c7e840d99c4a20cc0c140d5808a034e07d8168819302ac07740c18dea070c06040c585ae05542fa89ac8183016c4e686f501a227da05ec0eb02de030a05bc20b17d101b602d8443039500f641a806f007a0a34139807300d902ce1168086815b049c34b40a9813604f2053c6f5138204cc4f4409b8b5a45f406e4095940e18dc4f9408b81263fe2043c08727ae25ea043c97f12fa18dc4bc4085860a0682041c091003e0f12040c01f211501ee04281a080ef1a640d040718342251c020c01f0351001e038800707420d1409b8041012a2822020c07101e6001c1d0813700820e742c080d90546042c1bc4071800e0e741d090c3027a46bc02d808101060b5c043808b087601c44f789bf00f601da045c0070742430c1ce813d235e020c16b85ad0b3e16041a2808b013627bc04a81368137016c2f78dc1138e271431b89c08117026c09a408785ae016c41a814500b605444ed89e7087617bc17b8dc08107001c1d0835a8103001c1ce83a1218604f48d7821506b6016c2f790c30472090416b82f71b8210cc0af86f500f603fc0de407ba25e1d843bf871305ee141c2d4407781fe27aa003cb93000e04da011c02b009e319c15140158af607bc39187d90e4e1bdc38f87330202481462f9207100a029a003cb930b0206a407880070c1a008c00a807703421c842d1813c80ef008c5c981271739008e5c980070b02183425f802303422e74910802b029a1adc09c4023800e04445c981a90b02183407880150e4204f40b086d110a2076c33e8513044100561658022800f4f5c00a83b701260fa400384532446108c0898412800f2e4c1a28663024e001c0d083e910ae044c1c080b701aa072200ac66f0ce22e4c07885810d5a0bd43c4801522660d0a034c169235e00aa003c007155500fe1c38345070601a405e803e80d3197c677842c80c309c4019839504ea00a2027c13d2072057201ac363084a104200fc04f006a041440c801f0342018403484c923ed01a602d8115046e47dc221812b0149018600f8105103200d40d08663022a47dc3fc812b024e029201ac04f016600d4020801f0342133c0938108809f007c51e804b899e274a01ac01f034217b401a84cf024e14aa01ac0e70bda00d41e681a1015a06940bc84ff01a63ccc3244035803e01140828525020a056c00f804501f6010c18480c906b2068429581091542049200fc01f099a056c0878105053e010a00fc3a1003e13340ad804b079a0e0c2668009000206cc0218035069a1dc43778f33073e01746a9404b8cf603ca00fc4cd0012056c00f83a1082d007e082801f00820d4c1cd807b07f2021a00fc01f020a20640a084cd02b60c3428f80ed02ae013a00fc13d020a20640a084cd02b604bc19986a301aa007c28f804b01da0734027c0c50869012e020861707f20b7200fc96b034100660548061004a0e0c0b4804b068e04540a5801d155601dc0d0812b1b1a007c0408177009e0064104813c809f00cc1ca8fac803f0e0c08a80610152012c00e8169068e01dc0958aab03423634086812108ae024c082812f009e00640948a8d0a0a007a027c1f5155606840a580e916d2053c41881b90086474417e804e809702a41c1816900c2009403483cd0fe2127c02591f70256037a034c9dd070601140548093020a01840128aab034201a400c935b0ac101a61c182ef0cba118c0d389cf02560dfc1c34019815200740828061004a0064025806900860c2400c806900860b541c18457022a2aac0b48009068e2a4c16b892100ee0c4c17b816302520f1c0278b47261a0aa42c586c70bd616cc2da835d1fd6199458b404f955606841c181690012013c12185fd21ca127c98e9321011636c40dd8fd8809f26f435a851c809700641c18457022a02a455581a102d2018400e8009029604141e68077025204ac6c680830182012c097804f0896055c1e5937881bf118c37340c1a61a02043f8408382ee063c4a9408183220e540f94077955606840b4890f09a619fc0f2401d829604140548061070600940ea808100ee1fe4022841902d20f348a5801d26fe020c0f391f7035a049406f82a2815301841c180fd015204740d48077008a1fe48fb849f25920bbc060411d8706049a054c3830152049a060c27b034102a607e80c1023a00941c1807d03aa01dc0a981b902ae052c9e680a881fb0e0c04080b881bf138c9e640a987060a8c0154083879a0e0c049816902762aac2088d0514460d240c7871f0b8640b46328fef0d1a040200ec07d003a0be410c86e71232118a040c061035201dc1c187f9022a43e41c18045079a14841c3849f04f6012c01880a9010101de0d4806102961fe45468033070601141e681d500fa14848fb84850be6452c00880c1279a13fc68a82a11aca096c00f83931e1200a403b8c02803f05a400f8b7880ef00b41c984431bd23e92030d291035100961c181d3066608b486c84db0d4e037c07e810500de04b4083810d09a6020c5c984950012074c1c18025017201dc29281cd0822))) (q (q (ReplayFast.packedGroup 6 0x1c016825b27421c9c37b80f900b600342f880a9015e0044157820321561f8c9f4901f141e4f5c50440af800a00c4005814b070604f419882ff014e003416280428153002c0a582c505ce12bc016800504b64e8439386f700a20e64008807321ce1df2053cc0126ae084c2aa84508147002c0a58031010e0b1400380f9001a028c02182af1e7d028e005814b058a0b9c016800504b64e8438f872b00a201cc77e8f291e6e206c792400d8706002c0a5800d00c9027684f809e811300b4002825b27421c943a3807300f10206003803100160204041839f27a200fc412838b0ab5020e40a805a807f001c016800504b64e84393876f0e3e1cf43b980310016010c0f8824921a24eb4071803e8103001412d909f005a027c028c00504b64e8438f873d0aee002c6f88deb00a2378c31185b7036a00fa03cc00b1dfa3cec79280671e5101ce016800504b64e8439386f700220c6439187d90e3e1cac399857718be481c8328101240a19dc09f85f1203e1afc06587e306ba42ac3a5822323820a6c2c491a280d7002c6f18df91be2385c033c66b1471018e02e806300020e541578f4280c74334641405d80860e4c1cb8e1680a315dc6f58e190d160402006c031058a001400380f904b60f3420b800d0002010c8a082af1e7e13042e1400d805a001412d93a10e4e1bdc38f873d00160e4c1c6803f20ea43340068efd176250e4792403f9bc637e46f88e0f0a76130470a4031801603c2011d2cf043d004e19b8042800b0684002801f0326008c03780070025008e0d0800b04ce068432d80048027002c29680db033620940d24011815602bc044400b800e0044005801303510046005828b01d20044116803f021a0414011805100ba018c018824d19b60bea018c25b00160044116803f0516041401180e9021a014402e806301ee13fc0f587250fc248740188463011e17ea031c25b02462734001809111da11fc780405d80160062028d0df045a197c4aa872100ce0d0c19090f300c64874365805080470044116800b0516041416b810d177200fc12d821b02b610d45f2807903d20a8c39386ed00d6008c0b380f7073e1334079805d256d008e1c1801d004501ae11d85a5099e207439a40318016094c90e861d033a0cfc1a7803080cf093405b826a807f0044116800b051603a41238bb922664fcc0868105023e1aac357884306422124879803f21be1ddc0318051a626028a01fc10d025e10d427d8c3d047a0e7c22b403b896e02b201cc13d0152136a018c8071ef10046005813d21b20042011c0b9003232fc0e340138342004c01d801f032613fc03881ed0e4e09ec3b792cf0065004e13d8bf2802304f43af80a9004a274a005c00b00460044009842901360452009c00b05020202008c00b050217b40098031019e2f941538023003e03e4008813d0546086c0d0806b09fe4bdc0f6805b0006020c19f871f014e208c3958c8f1e0100c614082cb0f5e085a008c0310256002c14085ed0022007c1518b828063008c0058281003e045492682cb027a33bc8ab91328047002c140801f01d216b432f93f3032a2d9c1988023061e061c42089cc8047002c0748281003e197c9f98b670662466c16581950b3a16b401182a316e5008e0058281003e4fcc074865f16ce1b2c2f680110b5a47dc01f400b826e024c005802309fe00e4018805100ce002c1a78f330db6189a028c13d04360144266839f235e07b41a780f30e3e077c99181d880a3016c1a78f33040e120c1e684410c8602d2018c0050342008c0008031013600044ec812727ae275c024c637139900c6018802b099a03ca018c0bd0279008e018800b0046019c0248051013a0c32028c25b060a05f48a04049998a35041c981e280470e0c0118049173a0682024c25b0706002c0188023009245041c78aa103c5012609e83cd0c8603840398c6711961c82018c05b07060004221812704824f5c013c237002b18dc37a400b8126002c00a857d070600e40f6834f1e661c9c3b780270a7a00c2013c56d179d002e00a800b02860022005c13709fe00e400281ef0e4e1bb400a838303ba0e7c00080491c4a017c63380c707160334a178bdd1f7a002c0134049802a00041cf84ff007200140f787270dda0e0c02480510716031a028c01507060e7c0248001000a00e4173823b1a5207ec6ce8c671ace01446f440c79b9a4a5c7074015802a001613a800480bf05d484b4015826e024c00a805f213e44fc06c824880bf024c00a805f1a763734743809f8716000202fc093002a017c0c0800080bf024c00a805b079a00e427f81ef0e4e1bb4173823b00021044633805100be0e2c94b8e0f0fd22a84413405f9c362b2479e405189fe07bc39287470e4e1bdc38f873300062eb46948da71ace182c3048101240a317c903809f0d0e070c8bc824b032e1d3415b86670649005601c84ff03de1c9c3b7801500a2017c06e82490072031c1e186310bfa2f3206ec05f00a2092498a405f80a2005401c84ff03de1c9c3b7805f10b22a84018914107ae0e4c0ba405f81ba4c541f2805e81bb4c5471280dd07264c8442f83ac81bb05d40db40c790522772028c051002a0004124806480a3005400080511b9a3a1c1f6806480a3005400080fb0a72014406380dd09fe036421f883881bb019400040c7800200e4694817503f6) (ReplayFast.packedGroup 6 0x68203cc25b060d01ce34d81a080db0014986406b800a127a034d1af010d019e12381a080cb089c04340638416021a02fc2810341017608381a080a300146a2404f800a3afa026c0051a8d011608681a0808700146a7403f800a3a9201ec0051d9500de0028e9e806b00147504031800a356a016c0051dd500ae0028ed6805300140144013800a354a008c005013203c2006c0ad00b5002e002868b1ab10016049800d000a002c0a5833b01e10036002800b001a169c0a580f1020a00f2006c007079a0034002800b029603c4294806f054600ac01b400d800a002c0a582c501e10016049800717ca0034001800504b6002c27f81ef0e3e1c943958747002200b46ae8d7300260e7c0338da2805b00441c18007001a001412d805f213d0046008800b005a001c5f2800504b613fc0f787270ede1c7c39e80f1001a017c022800b01e2001c5f2800d0006034c07d8d5f1aea00dc29d83c31b6e13046dd4011879a00b400580f10296001c0068005082e10440c383a50062144c0088035218600dc0c8806d139900d600384170a2610442c8803508be133c29c816508ae03940dc8801189605641514031800e104420b802d0b2200d41e6800b01e2052c0188127006f0034002825b000201346dc4031830e117c09781b909c6147a016c02d000e2f94002825b09fe07bc38f872b001a017c032800d0006002c6af8da9103635d2016c00717ca001412d84ff03de1c7c3958013001603c40a5800d079a427c8a08023800e105c2088dab030e137400880be80270034001800b1aba35cc40d8d9a802343f468a8199022900360498013079a00c41d5802d000a096c00384ff03de1c9c3b780110026008c0088007001a00b4002825b09fe07bc39287470016010a008c00700260f340068031005a001412d800b007e00440a584ff00b60b140f7871f1c4a07c412493cf0e7a217c9d7804f088244fc23a808a802300fc018800700260034016800504b6002c78c814b09fe414c16281ef00221c7c066872b006e4f3c0f88fe10e5e3d7a01fc031000e004c1e6800d005a001412d800b029613fc16281ef06221c7c39e803f1c4a07c4124885f009e0e4c7af853b011500fe016800504b6001c018800d002613fc0f7871f0e7a1cac005814b058a0c441e68037002230dc98b83db07e20e2429d8fdb0a3606347f14013801a00c4016800504b6002c0098007029613fc08282c50a5207bc155806f0e3e1c9c39282a30e561dbc3a3803f00861c141c191c280270034016800504b6002c003801309fe07bc39387250ede1d1c02191c3001a2d1a021cf791eae3c547ea828f02d900fe002825b00163f9c84f80368027001c006800504b613fc009909f1ef23c5402380f48027001c01f800b0062003427f802d000a096c0f7871f0e4e1dbc00986f70085013e7ab8f150a763f42021c73d177a010c79080011ebe14ec1e18ff909823ffa021c393019a3d5c78a81bf07bd004e0098e1a807f001c006802d000a096c00584ff03de1c7c393872b0ede00dc8e18337264100de7bc8f571f7a206c78a40119bce386c6fb8e050e5e387a006c011079a0034003802d000a096c9d087270ede00c4005814b0676008c0188011079a002c0a5833b000e00dc006802d000a096c9d087250e8e027c0354037870600441e6800d000e00c402d85d101aa0e541f983470016052c19d8a591be9004601b800d000e00c4008821b001600b4002825b27421c7c84f814b0e4a1d1c399804f00d614a4146820500f10046005814b05ce001412d909f005a4e8439287470e4e1bdc043813d00de0bfc035838b00220224039805b042617c42d882030b1642ac3254037801a001c01880370b220e0c005814b007e010c08282ab0a52030c1be4043807e08b410d802d000a096c9d087270dee1c7c395800b00ba010c000839501222cfc0578f5c8087010c046403f8016052c1c1802d000a096c9d087270dee03e409e816100de0cc417f806303fe084201bc007070e00360068037007e0e7c041403f806e0034018800b02960b14003806900a2209401f4069806e0034018800b02960b1400380810f76389201bc383001a0f34018805b0ba20114504400d8062001c002825b001a427c01b8051073e274c267816680a3086c005814b058a00b4002825b27421c7c395809f264900de002825b213e002c0a582c5005a4e8438f872b027a058417f804f00a200dc1cf834a809f001412d809c806f378c7078df9103637c2006c00b02960b9c0188007005a001412d93a10e4e1dbc1c180a3043608b40068225006e0a9422f831702f60b5c02180012282013c1e184751e3e130478d404f80b615dc016804708ba152c2c485870b16370480f89c30fc6133c1bd89c48087016c1c1804f02ba019422183a50766090411c8535037900de051821b070600c4003802d000a096c9d087270ede1c7c395857700d20e2419b800504b6002c78b939d091e02a47ac400d8706028c02d8031045a002c0a582e7000e030c00680430b22117c01b853306c605ec2f482d71b82130c4e140438436002c0a582c5005a001412d93a10e3e1cac39980a70712010c9698f2b1dfe3c9c057c04701530a3c0fb40a78016052c162800504b64e8438f872b0e6601449698b8c8147002c0a58383006204f4198800505fe029c0518361010e)) (q (ReplayFast.packedGroup 5 0x1b9439d873921561c4c3a687e3001626dc01989f68017016c6768048800b000400184cd21b2021416b80b305ce4f5c002800b00f6005402d85f10156068c0e180d11391002e000805b000602cc86c808505ae133400286bf27ae040c04b84c30be212bc18c800702f2010c028804d00620874345800b0182144c0088053018a01bc011400980b61afc4db89fd135219dc5e1400580b617c49eb8241141e03244ec400385a20004059805b0be2002400384ff0156211c50486bf000a281c04d812713a6009439b93e905ce02140c487e305ae341c4da874b06a2000c02a8200800b000402d86bf016617c44238009000e13fc2d6875f00ee049c4e982e703120b5c3088543136a341c01087e3202a42ac3a5835100aa080437240038002026c01089d305a2016c2f880ab01a2281a000c001000601f43368d1d008200a2001c00900020464009800709fe04dc67780030b4e16b400292f7023e299404f80630161000e02d80030026006c003811900da021c01d40038026000400380750006274a009c001003e001c00b84c70025005e0008041003e03c40038879220a274c0c281af0546062c03c4013802227ca000c01300fa07540008119011604dc86f80a3008a022400b801d05f6006402f830b00fe307200ed0df000e00ac1c38166802f26ac13540138012000409b800709fe005c002859f0b4e004c02e835b21be04640eb801900be0c2c69782b500c60b4c2318065052a124c046401980020d6c86f8029011e0264031807305f5005e009800100360464003845700b600ec01a81b0802700042d6800700da274a000c1190102000426684cf0986075403e8167001a004c0228435003201fc04980168027001c098801108be118c041400d90ca34bc02f801c8003046400384af001a0e0c1cf806901e6004c01f802d00020784647802f17c1003601b800c806b0bc401a806a806f001c314845f00d6274a006c4af038a00dc4e9800d007a00640d4403d86160bc40338d2e806f049c08c800727e613240258037013a0194049806a806f0b5c17381ab0bd2045c02d403582560a948fb809300ce435a001c07100c2000a019c507014d000e0018695009d00ae0ea87f9090900161c18003007a013c01b800524fd00a601980290056126c01a4039843600e2020c25b0081029e0b981a0803f096c00f407184b601c2043c123010d00160028146814705c40d0407f80fe021a029c053034101d612d8074801f003c0d0409f84b6052204ec35f0341026618e81a0812f086c06b40938a66021a048c5590341023600280968117021c43381a0811302ec0434083800a3b02040c0871772) (ReplayFast.packedGroup 3 0xc00093d7014100065048001000a02cc01c80030082001604a800501360002002c005024e000419893f3000619cc32780a4800b00041978057063618d4001801f0021000e00080032186000400193d7099a00140078059074e045408d8090800b000400184c3099a02cc02d85f121b2021416b810327ae001450789d9137227e44ff86c3033e17dc5014005800a000c26184cd27ae001c0bc84ff004e000400193d70206436417380b3010a0b5c02d85f10156070c00580470012012402d8ced0fc618dc3a5805b0d7e17c44d8883f027e05fa004c0010006436404282d702064f5c4eb800d0011002e02d85f10386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28450 : (runProg 6 (evenMask 217) (s28450,get4 s28450 0) p28450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h22 h48 h58 h76 h84 h86 h88 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z7833,(R u1 Z3 1)⟩,⟨Z1038,(R (R (R Z5408 u22 22) u48 48) u86 86),Z1038,Z1038⟩,⟨Z1959,(R Z6104 u82 82),Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R Z6977 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R (R Z4658 u48 48) u106 106),Z247,Z247⟩,⟨Z1320,(R Z5694 u48 48),Z1320,Z1320⟩,⟨(R u58 Z2152 58),(R Z6323 u104 104),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u127 Z3165 127),Z7131,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,(R Z4890 u48 48),Z484,Z484⟩,⟨Z1529,(R (R Z5798 u48 48) u106 106),Z1529,Z1529⟩,⟨Z2358,(R Z6631 u104 104),Z2358,Z2358⟩,⟨Z3397,(R (R Z7333 u83 83) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z713,(R (R Z5327 u22 22) u86 86),Z713,Z713⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3661,(R (R Z7660 u92 92) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z5509,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2002,Z6155,Z2002,Z2002⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7009 u104 104),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4761 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1364,(R (R Z5734 u48 48) u106 106),Z1364,Z1364⟩,⟨Z2230,(R (R Z6467 u92 92) u104 104),Z2230,Z2230⟩,⟨(R u63 Z3247 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5079 u22 22) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u126 126),(R Z6713 u68 68),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3489,(R (R Z7381 u83 83) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5343 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u116 Z1858 116),(R (R Z5966 u68 68) u83 83),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2684 116),(R Z6842 u68 68),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3699,Z7692,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1257,(R Z5550 u126 126),Z1257,Z1257⟩,⟨Z2046,(R Z6203 u82 82),Z2046,Z2046⟩,⟨(R u58 Z2989 58),(R Z7049 u82 82),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4823,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1456,Z5762,Z1456,Z1456⟩,⟨Z2274,Z6534,Z2274,Z2274⟩,⟨(R u63 Z3268 63),(R (R Z7229 u82 82) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5141 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5834 u48 48) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2503,(R Z6742 u68 68),Z2503,Z2503⟩,⟨Z3575,(R Z7468 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1917,(R (R Z6002 u68 68) u104 104),Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R Z6870 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3742,Z7744,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4568,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1291,(R Z5604 u48 48),Z1291,Z1291⟩,⟨(R Z2130 u106 106),(R Z6254 u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R Z7110 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z421 1),Z4873,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1496,Z5781,Z1496,Z1496⟩,⟨Z2329,Z6563,Z2329,Z2329⟩,⟨Z3325,(R (R Z7250 u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z690,(R (R Z5177 u106 106) u126 126),Z690,Z690⟩,⟨Z1765,(R Z5850 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R (R Z6774 u68 68) u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3618,(R Z7633 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5386 u22 22) u48 48) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R Z6040 u83 83),Z1934,Z1934⟩,⟨(R Z2802 u86 86),(R Z6915 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3823,(R Z7780 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u126 126),Z1063,Z1063⟩,⟨Z1969,(R Z6122 u92 92),Z1969,Z1969⟩,⟨Z2862,Z6984,Z2862,Z2862⟩⟩,⟨⟨(R Z270 u22 22),(R Z4668 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z5710 u106 106),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u58 Z2156 58),Z6410,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 Z3188 58),(R Z7138 u104 104),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u76 Z496 76),Z4896,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5802,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2368,(R Z6646 u104 104),Z2368,Z2368⟩,⟨Z3420,(R Z7343 u83 83),Z3420,Z3420⟩⟩,⟨⟨Z717,(R (R Z5331 u22 22) u86 86),Z717,Z717⟩,⟨Z1822,(R Z5875 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2609 49),(R (R Z6827 u68 68) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3668,(R (R Z7667 u92 92) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4258 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,(R Z5517 u48 48),Z1171,Z1171⟩,⟨(R Z2025 u104 104),(R Z6174 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7017 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4788 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u92 92),(R Z5747 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,(R Z6476 u92 92),Z2238,Z2238⟩,⟨(R u127 Z3252 127),(R Z7192 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R (R Z5822 u106 106) u126 126),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6721 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,(R Z7424 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5350 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R (R Z5984 u68 68) u92 92),Z1892,Z1892⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6849 u68 68) u104 104),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3706,Z7710,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4300 u22 22) u48 48) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1264,(R Z5559 u106 106),Z1264,Z1264⟩,⟨(R Z2054 u48 48),(R Z6210 u82 82),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3024 63),(R Z7058 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z357,(R Z4852 u106 106),Z357,Z357⟩,⟨Z1471,(R Z5767 u126 126),Z1471,Z1471⟩,⟨(R u76 Z2278 76),Z6539,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3295 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5150 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1727,(R Z5838 u106 106),Z1727,Z1727⟩,⟨(R u49 Z2510 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3586,(R Z7568 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5373 u22 22) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1922,(R Z6007 u68 68),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R Z6889 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3747,(R Z7750 u104 104),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4584,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1296,(R (R Z5634 u48 48) u106 106),Z1296,Z1296⟩,⟨Z2135,(R Z6270 u83 83),Z2135,Z2135⟩,⟨(R u58 Z3084 58),(R Z7114 u92 92),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,(R (R Z5785 u48 48) u126 126),Z1501,Z1501⟩,⟨Z2341,(R Z6576 u104 104),Z2341,Z2341⟩,⟨Z3352,(R Z7255 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z694,(R (R Z5189 u48 48) u126 126),Z694,Z694⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R u113 Z2536 113),(R (R Z6786 u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3633,(R Z7639 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1938,Z6062,Z1938,Z1938⟩,⟨Z2806,(R Z6934 u92 92),Z2806,Z2806⟩,⟨Z3830,Z7792,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),(R Z5457 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1973 u104 104),Z6131,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6993,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z277,(R Z4694 u48 48),Z277,Z277⟩,⟨Z1344,(R Z5718 u106 106),Z1344,Z1344⟩,⟨Z2214,(R Z6423 u104 104),Z2214,Z2214⟩,⟨Z3197,(R Z7153 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4900 u48 48) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1553,(R Z5806 u126 126),Z1553,Z1553⟩,⟨(R Z2374 u48 48),Z6659,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3455,(R Z7356 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z721,(R (R Z5335 u22 22) u86 86),Z721,Z721⟩,⟨Z1829,Z5939,Z1829,Z1829⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6832 u68 68) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3686,(R Z7673 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4266 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5532,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2031,(R (R Z6188 u82 82) u92 92),Z2031,Z2031⟩,⟨(R u113 Z2958 113),Z7032,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,Z5753,Z1401,Z1401⟩,⟨Z2244,Z6502,Z2244,Z2244⟩,⟨(R u127 Z3258 127),(R Z7217 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z5108 u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u88 Z1647 88),Z5826,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6729 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,(R Z7430 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5991 u68 68),Z1897,Z1897⟩,⟨Z2700,(R (R Z6856 u68 68) u104 104),Z2700,Z2700⟩,⟨Z3725,(R Z7716 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4310 u22 22) u86 86) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,(R (R Z5568 u48 48) u106 106),Z1282,Z1282⟩,⟨Z2104,(R Z6218 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z7071,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4860,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1481,(R Z5771 u106 106),Z1481,Z1481⟩,⟨(R u76 Z2288 76),(R Z6544 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3300 127),(R Z7240 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5165 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,(R (R Z5842 u106 106) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,(R Z7574 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5377 u22 22) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1926,(R Z6016 u68 68),Z1926,Z1926⟩,⟨Z2767,(R Z6894 u104 104),Z2767,Z2767⟩,⟨Z3765,Z7757,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4621 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u58 Z1301 58),(R Z5648 u48 48),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2141,(R Z6286 u83 83),Z2141,Z2141⟩,⟨(R u116 Z3114 116),Z7120,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4882 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R Z5789 u106 106),Z1510,Z1510⟩,⟨Z2345,Z6587,Z2345,Z2345⟩,⟨Z3372,(R (R Z7273 u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z702,(R (R Z5314 u22 22) u86 86),Z702,Z702⟩,⟨Z1799,(R Z5858 u48 48),Z1799,Z1799⟩,⟨Z2541,(R Z6807 u68 68),Z2541,Z2541⟩,⟨Z3641,(R (R Z7645 u92 92) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z934,(R (R (R Z5398 u22 22) u86 86) u106 106),Z934,Z934⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z6961,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3845,Z7808,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5489 u106 106),Z1075,Z1075⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6997,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z288,(R Z4716 u48 48),Z288,Z288⟩,⟨Z1355,(R Z5725 u106 106),Z1355,Z1355⟩,⟨Z2219,(R Z6455 u92 92),Z2219,Z2219⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5075 u22 22) u86 86),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5813 u48 48) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2389,Z6675,Z2389,Z2389⟩,⟨Z3464,(R Z7368 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5339 u22 22) u86 86) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1839 u52 52),(R Z5959 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2679 116),(R Z6837 u68 68),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3692,Z7688,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4278 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5541 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2037,(R Z6195 u82 82),Z2037,Z2037⟩,⟨(R u58 Z2978 58),(R Z7043 u82 82),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5758,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2263 u48 48),Z6511,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3263 127),(R Z7222 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5131 u106 106),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5830,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,(R Z6737 u68 68),Z2493,Z2493⟩,⟨Z3538,(R Z7446 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5362 u22 22) u86 86) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R Z5996 u68 68),Z1905,Z1905⟩,⟨(R u49 Z2719 49),(R (R Z6864 u68 68) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,Z7735,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4362,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1287,(R Z5581 u48 48),Z1287,Z1287⟩,⟨Z2109,(R Z6227 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z7097,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4867 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1491,(R Z5775 u48 48),Z1491,Z1491⟩,⟨Z2318,Z6551,Z2318,Z2318⟩,⟨Z3319,(R Z7244 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z5173 u106 106),Z669,Z669⟩,⟨(R Z1760 u106 106),(R (R Z5846 u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2528 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3614,(R Z7598 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5381 u22 22) u86 86) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R Z6034 u82 82),Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R (R Z6905 u82 82) u92 92),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3813,(R Z7769 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4642,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1305,Z5661,Z1305,Z1305⟩,⟨(R u58 Z2146 58),Z6306,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u63 Z3140 63),Z7124,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4886 u106 106),Z459,Z459⟩,⟨Z1519,Z5794,Z1519,Z1519⟩,⟨Z2354,Z6615,Z2354,Z2354⟩,⟨Z3380,(R Z7279 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z708,(R (R (R Z5320 u22 22) u86 86) u106 106),Z708,Z708⟩,⟨Z1812,(R Z5862 u126 126),Z1812,Z1812⟩,⟨(R u58 (R u49 Z2549 49) 58),(R (R Z6818 u68 68) u92 92),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3647,(R Z7650 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,Z6088,Z1955,Z1955⟩,⟨(R u127 Z2840 127),(R Z6972 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3854,(R Z7821 u104 104),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5411 u22 22) u86 86) u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1960,(R Z6106 u83 83),Z1960,Z1960⟩,⟨(R u127 Z2852 127),(R Z6978 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,(R (R Z4660 u48 48) u106 106),Z258,Z258⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5706 u126 126),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u58 Z2153 58),Z6336,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u127 Z3166 127),Z7132,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4892,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1532,(R Z5799 u106 106),Z1532,Z1532⟩,⟨Z2365,(R Z6635 u104 104),Z2365,Z2365⟩,⟨Z3399,(R (R (R Z7336 u83 83) u92 92) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z714,(R (R Z5328 u22 22) u86 86),Z714,Z714⟩,⟨Z1818,(R Z5867 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2573 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3663,(R Z7662 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4046 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),Z5510,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7012,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4764 u48 48),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1383,(R Z5735 u106 106),Z1383,Z1383⟩,⟨Z2235,(R Z6470 u92 92),Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R (R Z7179 u82 82) u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5819 u48 48) u106 106),Z1606,Z1606⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6714 u68 68) u82 82),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3491,(R Z7388 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5970 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6843 u68 68),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3701,Z7693,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4294 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1259,(R Z5552 u106 106),Z1259,Z1259⟩,⟨Z2049,(R (R Z6206 u82 82) u104 104),Z2049,Z2049⟩,⟨(R u58 Z2990 58),(R Z7051 u82 82),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4831 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R Z5764 u48 48),Z1464,Z1464⟩,⟨(R u76 Z2275 76),Z6535,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3269 63),(R (R Z7230 u82 82) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5144 u48 48),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5835,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2504 u104 104),(R Z6744 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3581,(R Z7469 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5369 u22 22) u48 48) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R (R Z6003 u68 68) u104 104),Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z6872 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3743,Z7746,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z194,(R Z4574 u48 48),Z194,Z194⟩,⟨(R u58 Z1292 58),(R Z5610 u106 106),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R Z2131 u106 106),(R Z6258 u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R (R Z7111 u92 92) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4875 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z5782 u126 126),Z1497,Z1497⟩,⟨Z2330,Z6572,Z2330,Z2330⟩,⟨Z3326,(R Z7251 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z5179 u48 48),Z691,Z691⟩,⟨Z1770,(R (R Z5851 u106 106) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2533 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3619,(R (R Z7636 u92 92) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5387 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1935,Z6050,Z1935,Z1935⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6922 u83 83),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3826,Z7785,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,(R (R Z5415 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1970,(R Z6124 u92 92),Z1970,Z1970⟩,⟨Z2873,(R Z6985 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z272 u22 22),(R Z4678 u48 48),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z5713 u48 48),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨(R u58 Z3194 58),Z7141,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4897 u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5803 u48 48),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R Z2369 u48 48),(R Z6647 u104 104),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3425,(R (R Z7346 u83 83) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z718,(R (R Z5332 u22 22) u86 86),Z718,Z718⟩,⟨Z1823,Z5879,Z1823,Z1823⟩,⟨(R u49 Z2610 49),(R Z6829 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3670,(R (R Z7668 u92 92) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4259 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u83 83),Z5523,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2027 u104 104),(R Z6182 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7018 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4789 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5748 u48 48),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2240,(R Z6479 u92 92),Z2240,Z2240⟩,⟨(R u127 Z3253 127),(R Z7196 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5095 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),Z5823,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6722 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R Z7425 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5352 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,(R Z5986 u68 68),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6850 u68 68),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3718,(R Z7712 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4302 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1267,(R Z5562 u48 48),Z1267,Z1267⟩,⟨Z2083,(R Z6211 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7061 u83 83) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,(R Z4855 u48 48),Z364,Z364⟩,⟨Z1478,(R Z5768 u106 106),Z1478,Z1478⟩,⟨Z2285,(R Z6541 u104 104),Z2285,Z2285⟩,⟨(R u127 Z3296 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5153 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1733,(R (R Z5839 u48 48) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2514 49),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3589,(R Z7569 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5374 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z6008 u68 68),Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6890,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3749,(R Z7752 u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4594 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 Z1297 58),(R Z5636 u106 106),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2138,(R Z6278 u83 83),Z2138,Z2138⟩,⟨(R u58 Z3087 58),(R Z7116 u92 92),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4879 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,Z5786,Z1503,Z1503⟩,⟨Z2342,Z6579,Z2342,Z2342⟩,⟨Z3353,(R (R Z7258 u82 82) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z5191 u126 126),Z695,Z695⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R Z6787 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3635,(R Z7641 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z5392 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1939,Z6063,Z1939,Z1939⟩,⟨(R u63 Z2808 63),Z6936,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3831,(R Z7798 u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),(R Z5469 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1974 u104 104),Z6135,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u116 Z2886 116),(R Z6994 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z282,(R Z4696 u48 48),Z282,Z282⟩,⟨Z1345,(R Z5721 u48 48),Z1345,Z1345⟩,⟨Z2215,Z6436,Z2215,Z2215⟩,⟨Z3201,(R Z7154 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4901,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5807 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2376,Z6660,Z2376,Z2376⟩,⟨Z3456,(R Z7357 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z722,(R (R (R Z5336 u22 22) u48 48) u86 86),Z722,Z722⟩,⟨Z1831,(R Z5954 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2632 113),(R Z6833 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3689,(R Z7674 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4267 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5533,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2033,(R Z6190 u82 82),Z2033,Z2033⟩,⟨(R Z2961 u122 122),(R Z7040 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4794 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,(R Z5754 u106 106),Z1407,Z1407⟩,⟨Z2245,(R Z6506 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R Z7218 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z5111 u48 48),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1655 u92 92),(R Z5827 u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6731 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,Z7434,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5357 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z5992 u68 68),Z1899,Z1899⟩,⟨(R u49 Z2705 49),(R Z6857 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3726,Z7718,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z4312 u22 22) u86 86) u126 126),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1283,(R Z5569 u106 106),Z1283,Z1283⟩,⟨Z2105,(R Z6219 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z7072,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4861 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1482,(R Z5772 u106 106),Z1482,Z1482⟩,⟨(R Z2289 u106 106),Z6546,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3316 u126 126),(R (R Z7241 u82 82) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5168 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1750,(R (R Z5843 u48 48) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2525 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3596,(R Z7576 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5378 u22 22) u48 48) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1927,(R Z6022 u68 68),Z1927,Z1927⟩,⟨(R Z2775 u22 22),Z6895,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3773,Z7759,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4622 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,Z5654,Z1302,Z1302⟩,⟨(R u58 Z2142 58),(R Z6287 u83 83),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7121 u104 104),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4883 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z5790,Z1512,Z1512⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨Z3375,(R (R Z7274 u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z703,(R (R Z5315 u22 22) u86 86),Z703,Z703⟩,⟨Z1800,(R (R Z5859 u48 48) u126 126),Z1800,Z1800⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6808 u68 68),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3642,(R Z7646 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z935,(R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106),Z935,Z935⟩,⟨Z1943,Z6079,Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z6964 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3847,Z7813,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5491 u106 106),Z1129,Z1129⟩,⟨Z1978,Z6147,Z1978,Z1978⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6999,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z291,(R (R Z4718 u48 48) u126 126),Z291,Z291⟩,⟨Z1356,(R Z5728 u48 48),Z1356,Z1356⟩,⟨Z2223,(R Z6456 u92 92),Z2223,Z2223⟩,⟨(R u63 Z3239 63),Z7163,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5076 u22 22) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5815 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6683,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3465,(R (R Z7377 u83 83) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5340 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1846,(R (R Z5962 u68 68) u82 82),Z1846,Z1846⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6839 u68 68),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3694,Z7689,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4282 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5542,Z1235,Z1235⟩,⟨Z2040,(R Z6196 u82 82),Z2040,Z2040⟩,⟨(R u58 Z2981 58),(R Z7044 u82 82),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u79 Z340 79),Z4818,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5759,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6518,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3264,(R Z7223 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z5135,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5831 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2496,(R Z6738 u68 68),Z2496,Z2496⟩,⟨Z3542,Z7448,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5363 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z5998 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R (R Z6865 u68 68) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3735,Z7736,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4366 u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1288,(R (R Z5583 u48 48) u126 126),Z1288,Z1288⟩,⟨Z2121,(R Z6234 u83 83),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7098,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5777,Z1492,Z1492⟩,⟨Z2319,Z6555,Z2319,Z2319⟩,⟨Z3320,(R Z7246 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R Z5174 u48 48) u106 106),Z671,Z671⟩,⟨Z1761,(R (R Z5847 u48 48) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2529 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3615,Z7603,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5382 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,(R Z6035 u82 82),Z1931,Z1931⟩,⟨(R Z2779 u22 22),(R Z6906 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3814,Z7774,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4646 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u58 Z1306 58),(R Z5679 u126 126),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2147,Z6310,Z2147,Z2147⟩,⟨(R u127 Z3162 127),Z7126,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4887 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1522 u22 22),(R Z5795 u126 126),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2355,Z6616,Z2355,Z2355⟩,⟨Z3392,(R Z7283 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z709,(R (R (R Z5323 u22 22) u48 48) u86 86),Z709,Z709⟩,⟨Z1813,(R Z5863 u48 48),Z1813,Z1813⟩,⟨(R u58 (R u49 Z2550 49) 58),(R (R Z6819 u68 68) u92 92),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3651,(R (R Z7653 u92 92) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5404 u22 22) u48 48) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u127 Z2846 127),(R Z6973 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,(R Z7823 u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5412 u22 22) u48 48) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1967,Z6110,Z1967,Z1967⟩,⟨Z2855,(R Z6980 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z262,(R Z4661 u106 106),Z262,Z262⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z5707 u126 126),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2154,(R Z6402 u92 92),Z2154,Z2154⟩,⟨(R Z3175 u126 126),Z7133,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4893 u126 126),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1538,(R Z5800 u106 106),Z1538,Z1538⟩,⟨Z2366,(R Z6639 u104 104),Z2366,Z2366⟩,⟨Z3417,(R (R Z7338 u83 83) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z715,(R (R Z5329 u22 22) u86 86),Z715,Z715⟩,⟨Z1819,(R Z5869 u48 48),Z1819,Z1819⟩,⟨Z2594,(R (R Z6824 u68 68) u92 92),Z2594,Z2594⟩,⟨Z3665,(R Z7663 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4126 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1158 88),Z5511,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z6162,Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z7014,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4767 u126 126),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5736 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2236,(R Z6472 u92 92),Z2236,Z2236⟩,⟨(R u127 Z3249 127),(R (R (R Z7181 u82 82) u83 83) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5084 u22 22) u48 48) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1625,(R Z5820 u106 106),Z1625,Z1625⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z6719 u68 68) u92 92),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3493,Z7413,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5346 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5978 u68 68),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6844 u68 68),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3703,Z7695,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4298 u22 22) u48 48) u86 86),Z88,Z88⟩,⟨Z1260,(R Z5555 u48 48),Z1260,Z1260⟩,⟨(R Z2051 u48 48),(R (R Z6207 u82 82) u104 104),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3018,(R (R Z7056 u83 83) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4838,Z349,Z349⟩,⟨Z1465,Z5765,Z1465,Z1465⟩,⟨Z2276,Z6536,Z2276,Z2276⟩,⟨(R u63 Z3271 63),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5145,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5836 u126 126),Z1712,Z1712⟩,⟨(R Z2505 u104 104),(R (R (R Z6748 u68 68) u82 82) u83 83),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3582,Z7479,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5371 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,(R (R Z6004 u68 68) u104 104),Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R Z6876 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3745,(R Z7748 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4576 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,Z5615,Z1293,Z1293⟩,⟨(R Z2133 u106 106),(R Z6262 u83 83),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z3074 58),(R Z7112 u92 92),(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4876 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R Z5783 u48 48),Z1499,Z1499⟩,⟨Z2338,(R Z6574 u104 104),Z2338,Z2338⟩,⟨Z3328,(R Z7252 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z692,(R Z5183 u48 48),Z692,Z692⟩,⟨Z1786,(R (R Z5852 u106 106) u126 126),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6782 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3620,(R Z7637 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5388 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1936,(R Z6054 u92 92),Z1936,Z1936⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6925 u83 83) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3828,Z7787,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1065,Z1065⟩,⟨(R Z1971 u104 104),Z6126,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6990,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4680 u48 48),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨Z2191,Z6412,Z2191,Z2191⟩,⟨(R u58 Z3195 58),Z7150,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4898 u48 48),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5804,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R Z2370 u48 48),Z6655,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3451,(R Z7353 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z719,(R (R (R Z5333 u22 22) u86 86) u106 106),Z719,Z719⟩,⟨Z1825,Z5915,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6830 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3672,(R (R Z7669 u92 92) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4262 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5525 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2028 u104 104),(R Z6184 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7020 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4790 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,(R Z5751 u126 126),Z1395,Z1395⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z595 76),Z5102,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1631 u24 24),(R Z5824 u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6724 u68 68) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,(R (R Z7427 u92 92) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5353 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,(R Z5989 u68 68),Z1894,Z1894⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6851 u68 68),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3719,(R Z7713 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4306 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1268,Z5563,Z1268,Z1268⟩,⟨Z2084,(R Z6212 u82 82),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7062 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z366,(R Z4858 u126 126),Z366,Z366⟩,⟨Z1479,(R Z5769 u106 106),Z1479,Z1479⟩,⟨(R u76 Z2286 76),(R Z6542 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3297 127),(R Z7238 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5156 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1735,(R Z5840 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2515 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3591,(R (R Z7571 u92 92) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,(R Z6011 u68 68),Z1924,Z1924⟩,⟨Z2750,Z6891,Z2750,Z2750⟩,⟨Z3756,Z7754,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4598,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u58 Z1298 58),(R (R Z5637 u106 106) u126 126),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R u58 Z2139 58),(R Z6279 u83 83),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R Z3096 u52 52),Z7118,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z5787 u126 126),Z1504,Z1504⟩,⟨Z2343,Z6580,Z2343,Z2343⟩,⟨Z3357,(R Z7260 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z5192 u126 126),Z696,Z696⟩,⟨Z1796,(R Z5856 u126 126),Z1796,Z1796⟩,⟨(R u113 Z2538 113),(R Z6788 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3637,(R Z7643 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5393 u22 22) u48 48) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1940,(R Z6074 u104 104),Z1940,Z1940⟩,⟨(R u63 Z2811 63),(R Z6939 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3832,(R Z7799 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),(R Z5481 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1975,(R Z6142 u104 104),Z1975,Z1975⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6995,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z284,(R Z4710 u48 48),Z284,Z284⟩,⟨Z1349,Z5723,Z1349,Z1349⟩,⟨Z2217,(R Z6452 u92 92),Z2217,Z2217⟩,⟨(R u63 Z3235 63),(R Z7156 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4902 u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5811 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z6666,Z2378,Z2378⟩,⟨Z3458,(R Z7360 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z723,(R (R Z5337 u22 22) u86 86),Z723,Z723⟩,⟨Z1833,(R Z5956 u68 68),Z1833,Z1833⟩,⟨(R u113 Z2634 113),(R Z6834 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3690,(R Z7680 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4270 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5535 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2034,(R Z6192 u82 82),Z2034,Z2034⟩,⟨(R u58 Z2971 58),(R (R Z7041 u82 82) u92 92),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4795 u22 22) u48 48) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5755,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2250,(R Z6507 u104 104),Z2250,Z2250⟩,⟨(R u127 Z3260 127),(R Z7219 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5114 u126 126),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5828 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,(R Z7437 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5359 u22 22) u48 48) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,(R Z5994 u68 68),Z1900,Z1900⟩,⟨(R u49 Z2706 49),(R Z6861 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,Z7723,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z148,(R Z4342 u106 106),Z148,Z148⟩,⟨Z1285,(R (R Z5571 u106 106) u126 126),Z1285,Z1285⟩,⟨Z2107,(R Z6220 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z7095 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4864 u48 48),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1483,(R (R Z5773 u106 106) u126 126),Z1483,Z1483⟩,⟨Z2295,Z6547,Z2295,Z2295⟩,⟨Z3317,(R Z7242 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z5170,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1751,(R Z5844 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2526 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3602,(R Z7590 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5379 u22 22) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1928,(R Z6023 u68 68),Z1928,Z1928⟩,⟨(R Z2776 u22 22),Z6899,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3774,Z7761,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4634 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u58 Z1303 58),(R Z5656 u106 106),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R u58 Z2144 58),(R Z6288 u83 83),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u63 Z3127 63),Z7122,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4884 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,(R Z5792 u48 48),Z1513,Z1513⟩,⟨Z2348,(R Z6603 u104 104),Z2348,Z2348⟩,⟨Z3376,(R (R Z7276 u82 82) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z704,(R (R Z5316 u22 22) u86 86),Z704,Z704⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,⟨(R u49 Z2547 49),(R (R Z6811 u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3644,(R Z7647 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z937,(R (R (R Z5400 u22 22) u86 86) u106 106),Z937,Z937⟩,⟨Z1944,Z6083,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6966,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3848,(R Z7818 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R Z5492 u106 106),Z1141,Z1141⟩,⟨Z1980,Z6151,Z1980,Z1980⟩,⟨Z2912,(R Z7002 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z4756,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1357,(R Z5732 u106 106),Z1357,Z1357⟩,⟨Z2224,(R Z6460 u92 92),Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R (R Z7175 u82 82) u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5077 u22 22) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5816 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2396 u106 106),Z6695,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3467,(R (R Z7378 u83 83) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5341 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u116 Z1847 116),(R (R Z5963 u68 68) u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6840 u68 68),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3696,(R Z7690 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1236,(R Z5544 u106 106),Z1236,Z1236⟩,⟨Z2042,(R Z6200 u82 82),Z2042,Z2042⟩,⟨(R u58 Z2984 58),(R (R Z7046 u82 82) u104 104),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4819 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z5760 u126 126),Z1447,Z1447⟩,⟨(R (R Z2265 u12 12) u48 48),Z6519,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u63 Z3265 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z5136,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5832 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2501 u104 104),(R Z6739 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3553,Z7451,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5364 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R Z5999 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2731 113),(R (R Z6867 u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,Z7739,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4394 u106 106),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1289,Z5598,Z1289,Z1289⟩,⟨Z2122,(R Z6242 u83 83),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z7107 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4870,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R Z5778 u126 126),Z1494,Z1494⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,⟨Z3321,(R Z7248 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z688,(R Z5175 u106 106),Z688,Z688⟩,⟨(R Z1762 u106 106),(R (R Z5848 u48 48) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),(R (R Z6769 u68 68) u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3616,(R Z7613 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,(R Z6036 u82 82),Z1932,Z1932⟩,⟨(R Z2800 u126 126),(R Z6907 u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3816,(R Z7776 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4652 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u58 Z1307 58),(R Z5688 u106 106),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R u58 Z2148 58),Z6311,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u127 Z3163 127),Z7129,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4888 u106 106) u126 126),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1525 u22 22),(R Z5796 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2356,Z6623,Z2356,Z2356⟩,⟨Z3393,(R Z7297 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z710,(R (R Z5325 u22 22) u86 86),Z710,Z710⟩,⟨Z1814,(R Z5864 u48 48),Z1814,Z1814⟩,⟨(R u49 Z2551 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3652,(R Z7655 u92 92),Z3652,Z3652⟩⟩,⟨⟨Z1023,(R (R Z5406 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1957,Z6095,Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6974 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3861,(R Z7825 u104 104),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5413 u22 22) u48 48) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨Z2859,Z6982,Z2859,Z2859⟩⟩,⟨⟨Z269,(R Z4665 u106 106),Z269,Z269⟩,⟨(R (R Z1337 u92 92) u122 122),Z5708,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u58 Z2155 58),Z6406,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z3182 58),Z7135,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4894 u48 48),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1547 u86 86),(R (R Z5801 u106 106) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2367,(R Z6640 u104 104),Z2367,Z2367⟩,⟨Z3418,(R (R Z7339 u83 83) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z716,(R (R Z5330 u22 22) u86 86),Z716,Z716⟩,⟨Z1820,(R (R Z5870 u48 48) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2607 49),(R (R Z6825 u68 68) u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3666,(R Z7665 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,(R Z4174 u48 48),Z35,Z35⟩,⟨(R u88 Z1159 88),(R Z5514 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),(R (R Z6170 u82 82) u83 83),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7016 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4785 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5737 u106 106) u126 126),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2237,(R Z6474 u92 92),Z2237,Z2237⟩,⟨(R u127 Z3250 127),(R Z7189 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5086 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R Z5821 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2401,(R Z6720 u68 68),Z2401,Z2401⟩,⟨Z3495,Z7414,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5348 u22 22) u48 48) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R Z5982 u68 68) u92 92),Z1873,Z1873⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6846 u68 68),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3704,(R Z7698 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4299 u22 22) u48 48) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1262,(R Z5558 u126 126),Z1262,Z1262⟩,⟨(R Z2052 u48 48),(R (R Z6208 u82 82) u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3023 63),(R Z7057 u83 83),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4848 u126 126),Z353,Z353⟩,⟨Z1470,Z5766,Z1470,Z1470⟩,⟨(R u76 Z2277 76),Z6538,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3273 63),(R (R Z7233 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5146,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1723,(R Z5837 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2509 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3585,(R Z7567 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,(R Z6006 u68 68),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z6879 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3746,(R Z7749 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4578,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u58 Z1295 58),(R Z5633 u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R Z2134 u106 106),(R (R Z6266 u83 83) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z3075 58),(R Z7113 u92 92),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z5784 u48 48),Z1500,Z1500⟩,⟨Z2340,(R Z6575 u104 104),Z2340,Z2340⟩,⟨Z3351,(R Z7253 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z693,(R Z5187 u48 48),Z693,Z693⟩,⟨Z1787,(R Z5853 u48 48),Z1787,Z1787⟩,⟨(R u113 Z2535 113),(R Z6783 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3632,(R Z7638 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5389 u22 22) u86 86) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6930 u83 83),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3829,Z7789,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1069,(R (R (R Z5417 u22 22) u86 86) u126 126),Z1069,Z1069⟩,⟨(R Z1972 u104 104),Z6130,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2883 u24 24),Z6992,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z275,Z4688,Z275,Z275⟩,⟨Z1343,(R Z5716 u126 126),Z1343,Z1343⟩,⟨Z2212,(R Z6422 u104 104),Z2212,Z2212⟩,⟨(R u58 Z3196 58),(R Z7152 u104 104),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z502,(R Z4899 u48 48),Z502,Z502⟩,⟨(R (R Z1552 u86 86) u126 126),Z5805,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2372 u48 48),Z6658,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3454,(R (R Z7355 u83 83) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z720,(R (R Z5334 u22 22) u86 86),Z720,Z720⟩,⟨Z1827,Z5931,Z1827,Z1827⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6831 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3683,(R (R Z7671 u92 92) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4263 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5531 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2029,(R (R Z6186 u82 82) u92 92),Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7029,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4791 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1398,(R Z5752 u126 126),Z1398,Z1398⟩,⟨Z2242,Z6495,Z2242,Z2242⟩,⟨(R u127 Z3257 127),(R Z7216 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z604 76),Z5105,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u88 Z1646 88),Z5825,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6727 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3505,(R Z7429 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5354 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z5990 u68 68),Z1896,Z1896⟩,⟨(R u116 Z2694 116),(R Z6854 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3724,(R Z7714 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4308 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1277,(R Z5567 u106 106),Z1277,Z1277⟩,⟨Z2087,(R Z6215 u82 82),Z2087,Z2087⟩,⟨(R u127 Z3045 127),(R Z7070 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4859,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1480,(R (R Z5770 u48 48) u106 106),Z1480,Z1480⟩,⟨(R u76 Z2287 76),(R Z6543 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3298 127),(R Z7239 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5161 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1736,(R Z5841 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3594,(R Z7573 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5376 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1925,(R Z6015 u68 68),Z1925,Z1925⟩,⟨Z2753,Z6893,Z2753,Z2753⟩,⟨Z3763,Z7755,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4606 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R Z5639 u48 48),Z1299,Z1299⟩,⟨Z2140,(R Z6280 u83 83),Z2140,Z2140⟩,⟨(R u116 Z3105 116),Z7119,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R Z5788 u126 126),Z1507,Z1507⟩,⟨Z2344,Z6583,Z2344,Z2344⟩,⟨Z3359,(R (R Z7272 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R Z5313 u22 22) u86 86),Z697,Z697⟩,⟨Z1798,(R Z5857 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2540 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3639,(R Z7644 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5396 u22 22) u86 86) u126 126),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1941,(R Z6075 u104 104),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6959 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3842,(R Z7801 u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),(R Z5488 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1976 u104 104),(R Z6143 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2896 116),Z6996,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z286,(R Z4714 u48 48),Z286,Z286⟩,⟨Z1351,(R Z5724 u126 126),Z1351,Z1351⟩,⟨Z2218,(R Z6454 u92 92),Z2218,Z2218⟩,⟨(R u63 Z3237 63),Z7158,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5074 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5812 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2383,Z6667,Z2383,Z2383⟩,⟨Z3460,(R (R Z7363 u83 83) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5338 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1836,(R Z5958 u68 68),Z1836,Z1836⟩,⟨(R u116 Z2678 116),(R Z6835 u68 68),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3691,(R Z7683 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4276 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5538 u48 48),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2036,(R Z6194 u82 82),Z2036,Z2036⟩,⟨(R u58 Z2977 58),(R Z7042 u82 82),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4797 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1416 u20 20),(R Z5757 u48 48),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2256,Z6510,Z2256,Z2256⟩,⟨(R u127 Z3261 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z5120 u106 106),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5829,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2492,(R (R Z6736 u68 68) u92 92),Z2492,Z2492⟩,⟨Z3536,Z7444,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5361 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,(R Z5995 u68 68),Z1901,Z1901⟩,⟨(R u49 Z2707 49),(R (R Z6863 u68 68) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3730,(R Z7734 u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4354 u48 48),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1286,(R Z5573 u48 48),Z1286,Z1286⟩,⟨Z2108,(R Z6226 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z7096,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4866,Z406,Z406⟩,⟨Z1490,Z5774,Z1490,Z1490⟩,⟨Z2300,Z6548,Z2300,Z2300⟩,⟨Z3318,(R Z7243 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z5172 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1759 u106 106),(R Z5845 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3613,Z7595,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5380 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,Z6030,Z1929,Z1929⟩,⟨(R Z2777 u22 22),(R Z6904 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3810,Z7764,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4638,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u58 Z1304 58),Z5660,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z7123,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R (R Z4885 u48 48) u106 106),Z455,Z455⟩,⟨Z1516,Z5793,Z1516,Z1516⟩,⟨Z2353,Z6611,Z2353,Z2353⟩,⟨Z3378,(R Z7278 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z705,(R (R Z5318 u22 22) u86 86),Z705,Z705⟩,⟨Z1809,(R Z5861 u126 126),Z1809,Z1809⟩,⟨(R u49 Z2548 49),(R Z6816 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3645,(R Z7648 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1946,Z6087,Z1946,Z1946⟩,⟨(R u127 Z2837 127),Z6969,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3849,(R Z7819 u104 104),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z5493 u106 106) u126 126),Z1142,Z1142⟩,⟨Z2001,Z6154,Z2001,Z2001⟩,⟨(R u58 (R u49 Z2914 49) 58),Z7007,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z295,Z4757,Z295,Z295⟩,⟨Z1361,(R Z5733 u106 106),Z1361,Z1361⟩,⟨Z2229,(R (R Z6466 u92 92) u104 104),Z2229,Z2229⟩,⟨(R u63 Z3244 63),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5078 u22 22) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6696,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3488,(R (R Z7379 u83 83) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5342 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u116 Z1852 116),(R (R Z5964 u68 68) u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6841 u68 68) u104 104),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3697,Z7691,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1247,(R Z5547 u48 48),Z1247,Z1247⟩,⟨Z2043,(R Z6202 u82 82),Z2043,Z2043⟩,⟨(R u58 Z2987 58),(R Z7047 u82 82),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4822 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z5761 u106 106),Z1452,Z1452⟩,⟨Z2273,Z6526,Z2273,Z2273⟩,⟨(R u63 Z3266 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5138,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5833 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2502 u104 104),(R (R Z6741 u68 68) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3560,(R Z7454 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5365 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,(R Z6000 u68 68),Z1913,Z1913⟩,⟨(R u113 Z2732 113),(R Z6869 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3741,(R Z7741 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4564 u106 106),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1290,(R Z5601 u106 106),Z1290,Z1290⟩,⟨Z2128,(R (R Z6246 u83 83) u92 92),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R Z7108 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4872 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1495,(R Z5779 u48 48),Z1495,Z1495⟩,⟨Z2328,Z6562,Z2328,Z2328⟩,⟨Z3324,(R Z7249 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z5176 u106 106),Z689,Z689⟩,⟨(R Z1763 u106 106),(R (R (R Z5849 u48 48) u106 106) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),(R (R (R Z6772 u68 68) u83 83) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3617,(R Z7616 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5384 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z6038 u83 83),Z1933,Z1933⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6910 u82 82) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3817,(R Z7777 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z244,(R Z4654 u106 106),Z244,Z244⟩,⟨(R u58 Z1308 58),(R (R Z5692 u106 106) u126 126),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R u58 Z2150 58),(R Z6322 u104 104),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u127 Z3164 127),(R Z7130 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4889,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1527,(R Z5797 u106 106),Z1527,Z1527⟩,⟨Z2357,(R Z6630 u104 104),Z2357,Z2357⟩,⟨Z3395,(R Z7298 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z711,(R (R (R Z5326 u22 22) u86 86) u126 126),Z711,Z711⟩,⟨Z1815,(R (R Z5865 u48 48) u126 126),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6821 u68 68) u92 92),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3658,(R Z7656 u92 92),Z3658,Z3658⟩⟩,⟨⟨Z1037,(R (R (R Z5407 u22 22) u86 86) u126 126),Z1037,Z1037⟩,⟨Z1958,(R Z6102 u82 82),Z1958,Z1958⟩,⟨(R u127 Z2849 127),(R (R Z6975 u92 92) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3864,(R Z7828 u104 104),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28450 ok28450)
