import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s32552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 8117369124431514189862) (lf 57349)) (node (lf 6509830173) (lf 7084369458605781860368) (lf 6509830173) (lf 6509830173)) (node (lf 61028331806795) (lf 8265069192104676802624) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941733) (lf 1099000918718709842) (lf 1941733) (lf 1941733))) (node (node (lf 10268778631) (lf 3424633) (lf 9002983983354093436978) (lf 10268778631)) (node (lf 15771984011) (lf 8264961083723387158552) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003799) (lf 738665112055087112) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130803) (lf 7453331357280361742344) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 105557613084712) (lf 8707854102468317904964) (lf 14161436819)) (node (lf 66524279136297) (lf 8855446047466539712540) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 860288694903832612) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 1062970465587003404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7969822190145161576584) (lf 1080981571400237142) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 9150548926545760272430) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1004421476508172344) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 990873288056635412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3342675) (lf 8707745999584586399782) (lf 1597575)) (node (lf 15101075617) (lf 981863889644453904) (lf 15101075617) (lf 15101075617)) (node (lf 1513262256791076880) (lf 9298239982621621616704) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040714415) (lf 74772159496200) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3506559) (lf 945857082321141816) (lf 13624500363)) (node (lf 1071961176664260774) (lf 8265105198911463276568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603545) (lf 990866691188293640) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130805) (lf 1098953083654373384) (lf 16712130805) (lf 16712130805))) (node (node (lf 702645114753925252) (lf 13087801408) (lf 1062960569982255178) (lf 702645114753925252)) (node (lf 136352328261784) (lf 14630469672) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 1062939679261450276) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 7748380189865518874644) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 6420151563962208682000) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 972885278027612228) (lf 1892551) (lf 1892551)) (node (lf 3359007) (lf 747687703466000420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9002812842170206535722) (lf 4630814725)) (node (lf 125355399856260) (lf 702645107438092312) (lf 125355399856260) (lf 125355399856260)) (node (lf 981902380672499858) (lf 9298140911126400680014) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 6789140484234552836104) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 9002920938456868274236) (lf 11745222795)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 6375997452) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255135803) (lf 747687700647411724) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 107214598209590) (lf 8117540285406610391122) (lf 12282159251)) (node (lf 68723570860061) (lf 113255335444520) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 990896932522786854) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969217) (lf 7305739396888977145876) (lf 8657969217) (lf 8657969217))) (node (node (lf 846764701413228692) (lf 8264843985735028801552) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13356277897) (lf 16107044948) (lf 13356277897) (lf 13356277897)) (node (lf 8255283307) (lf 1004418178912763974) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 7748461263454904713252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 9002839868166017318962) (lf 13355786375)) (node (lf 22542605918217) (lf 7895990173451506008088) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076821) (lf 9298140915524447191126) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936101522781798484) (lf 765686708812726280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10738606222) (lf 13087506460) (lf 8117459212916736180292) (lf 10738606222)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1004411578487455764) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 945863679390810124) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715094462613) (lf 981897981551394894) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 1135039055815114792) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1004413779524010034) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 7600842263873569800208) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 138555109113976) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 115455096930384) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 945846087204864036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 7231952430489609371686) (lf 90119)) (node (lf 4362346513) (lf 864770298930003984) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 963875879145603136) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1062968266563772504) (lf 7584210991) (lf 7584210991))) (node (node (lf 684626317392527492) (lf 3187075) (lf 7231970454783723536440) (lf 684626317392527492)) (node (lf 15906349227) (lf 9150449835259330035736) (lf 15906349227) (lf 15906349227)) (node (lf 119311441748167) (lf 1004403881100640264) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 8707709954294892953608) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 13087653934) (lf 945864778902536262) (lf 46731190509587)) (node (lf 66524816023577) (lf 819750793317302312) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406669852) (lf 1004410480049553444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056887) (lf 6789140490831622602772) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 9150593962542034059310) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1004410481660166204) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 8117513229723985657876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3490133) (lf 945847186716491814) (lf 1597587)) (node (lf 352291) (lf 1134986279256752144) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 1008919572671791182) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211053) (lf 1098953083653816328) (lf 7584211053) (lf 7584211053))) (node (node (lf 1206973497100812292) (lf 878297594512916496) (lf 1098979471933440056) (lf 1206973497100812292)) (node (lf 3154452497) (lf 9150593950447406153752) (lf 3154452497) (lf 3154452497)) (node (lf 66526963769429) (lf 1062972116733624328) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 8707836055084459556872) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 14631329882) (lf 9002956974950468698186) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 16912449576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 6789167512429386874900) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 7600743184681767469072) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 136352327729216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 7748515309948968140842) (lf 13221666949)) (node (lf 56628540137479) (lf 8855139800492854706200) (lf 56628540137479) (lf 56628540137479)) (node (lf 51133264076883) (lf 981902372551442516) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 7748371176069194350600) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 878301993096364056) (lf 1062952873400860732) (lf 13892968591)) (node (lf 102816619585683) (lf 117658213859356) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711884953) (lf 122610042732556) (lf 16711884953) (lf 16711884953)) (node (lf 16980598971) (lf 891803990382395404) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 8707854113463434182744) (lf 14429905047)) (node (lf 106115557187741) (lf 117653516222504) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564909216) (lf 1004400584847409194) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 7969822183543728963604) (lf 17249050849) (lf 17249050849))) (node (node (lf 990895282651873428) (lf 819734300642836496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14564237449) (lf 123159664394326) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 1062958370959122502) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 7969840206738331500580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 8707746006181656166450) (lf 13355901063)) (node (lf 3825541157) (lf 100065759117336) (lf 3825541157) (lf 3825541157)) (node (lf 64327672045637) (lf 9150666042126304673878) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 7748434226463977652232) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 107212853379100) (lf 8117477227315245695044) (lf 3422724115)) (node (lf 100617327796375) (lf 8043708243428550230044) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1004418175557320724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 108857020432396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715631349909) (lf 117660831105108) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 11677630510) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1004421476105519154) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 9297942718657935556624) (lf 1564827) (lf 1564827)) (node (lf 14832722117) (lf 9150512902146787754038) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 120952655151184) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522881) (lf 1098968476817162276) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 9002839861568947552294) (lf 1106053)) (node (lf 10805813393) (lf 9150449830861283524624) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 8043744292016778559552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 1098999263142838335) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3416479) (lf 9002857885863061717048) (lf 2885787659)) (node (lf 15839084708) (lf 8265069170114444247064) (lf 15839084708) (lf 15839084708)) (node (lf 9076798002144061571270) (lf 909801897895477256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7969876220142187741192) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 963877534318641198) (lf 7969939304621831503942) (lf 10182728842672787832836)) (node (lf 136902151184567) (lf 1116988373152940072) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 90165322702884) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 7748371182666264117268) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 1117015863829921888) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 909834889686761540) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 8707836061681529323540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9002956955159259398182) (lf 1409359877)) (node (lf 1400995) (lf 9150548910053085855760) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 8043744299713359953998) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 6936642379230459625480) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 13087408144) (lf 8707836081472738623544) (lf 1171471)) (node (lf 7583686673) (lf 864776894657396764) (lf 7583686673) (lf 7583686673)) (node (lf 12691900407449987498068) (lf 90166329114636) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641107641) (lf 9003074032256896827400) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1677910023) (lf 16107044931) (lf 1062964968028782672) (lf 1677910023)) (node (lf 138001260109995) (lf 864793387331960872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 8707628896098669903892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 9150269686876188377104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503843527) (lf 119860592590926) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 1098986074036666436) (lf 2040039) (lf 2040039)) (node (lf 3309861) (lf 6936777502612443775012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 972870983906623530) (lf 1006706695)) (node (lf 100617059360903) (lf 927825091356852248) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995625029) (lf 1008926169741606996) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 963859940656201752) (lf 9002956967253887303740) (lf 1140957193)) (node (lf 837769598262853778) (lf 136349911810076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694859) (lf 738671709124853780) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 97861903990796) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 981891933633462330) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 138546787287080) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 1004418177033715754) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 7305757411287486660628) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 79170474672144) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 111057050402890) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 7969876235535350530084) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 945853783786258482) (lf 22541666230281)) (node (lf 1400875) (lf 10201235480) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 9298239996915272777818) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138555110105316) (lf 9002812823478508863496) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 1098986069003206724) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 963856087936303132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1062954525352886292) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 118753162035212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119309428007061) (lf 123158389325908) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197728441) (lf 138550143057966) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 1004410481391730744) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 8707754996888236507156) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 129757137682628) (lf 8265006138411358617658) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177963) (lf 134155384815696) (lf 16175177963) (lf 16175177963)) (node (lf 3227973) (lf 8117540260117842952228) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 9002857875967457067046) (lf 1597573)) (node (lf 12953329817) (lf 8043708236831480463376) (lf 12953329817) (lf 12953329817)) (node (lf 53331750412305) (lf 8265123235300205346880) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 666607512983797768) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3359103) (lf 9002893914660080746552) (lf 11476787339)) (node (lf 3154468903) (lf 1080947480969510936) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 945830694914506760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 945830694042075144) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 1116999921649516590) (lf 8707854103567829532742) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 12885426216) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1004418176631062564) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 6789149498030877360148) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 123157785346106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 122608700489796) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 9003074038853966594068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 8707854085975643488294) (lf 2483134469)) (node (lf 1315106069458231330) (lf 9150593946049359642640) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410953375891) (lf 9298122896727891165262) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 7969660047360073564168) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 107212048072720) (lf 8117450201319434911804) (lf 9731956875)) (node (lf 7583834129) (lf 95667980976156) (lf 7583834129) (lf 7583834129)) (node (lf 15101272279) (lf 107764957872140) (lf 15101272279) (lf 15101272279)) (node (lf 2056315) (lf 81369229328396) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 16643981379) (lf 1098997064119550032) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 963875879145439272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 945860936248999974) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034801) (lf 8707664924895688933396) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 7084252365015470014480) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040049) (lf 1004413780866187334) (lf 2040049) (lf 2040049)) (node (lf 3309863) (lf 9002812838871671652388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8707854088174666743850) (lf 4765048839)) (node (lf 1035923583015338118) (lf 1080947480969150488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 1135030259721961556) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306045013) (lf 7969741112153366380552) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 82209907356971112272592904) (lf 1080953530968047640) (lf 9003002003250161090620) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1004403881905946644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 972878680487821324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252196339615170568) (lf 1080969474624847936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 532543) (lf 1008926169741606952) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1004403883919212594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482761497348356702400) (lf 7969840197942238478356) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 86441664369572614215221262) (lf 1116971880478474256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 136354475212896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 891802891542118436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3342709) (lf 8117513246216660074546) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 131951596797976) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 105012487356424) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7969822176946659196936) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1335336) (lf 9002956971651933814852) (lf 12013723795)) (node (lf 35737953558569) (lf 8043744272225569259548) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 860278799299035172) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 972892974139195404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6789122479188201341064) (lf 981902379597906006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 122607895183416) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8707773011286746021908) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 123154966773776) (lf 1318945) (lf 1318945)) (node (lf 129757137682628) (lf 9298276008120105762874) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 1004423677276291154) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 6789167522324991524902) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8707664934791293583398) (lf 90117)) (node (lf 2214797329) (lf 9150404794865009737744) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806791) (lf 8855365002464456196160) (lf 61028331806791) (lf 61028331806791)) (node (lf 2072813) (lf 990910671653404760) (lf 2072813) (lf 2072813))) (node (node (lf 9731907717) (lf 3449251) (lf 8707854092572713254962) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 7600923333064909127704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151174) (lf 1004392885984198664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 846751502105542664) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 13086916648) (lf 9003002007648207601732) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 9298167905236374257692) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1004403882979688484) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 1098999263142838284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822190145161560200) (lf 1135024766928781398) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 581699) (lf 8265123225404600696878) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1062972119954849848) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 1062930883168305172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3375445) (lf 9002893904764476096550) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1008885487811330064) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1513271052884099088) (lf 9298276011418640646208) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 972852292208394248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 909820593553129611) (lf 3539327) (lf 972878680488017976) (lf 909820593553129611)) (node (lf 1071961176664260750) (lf 8855401009271242670104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769431) (lf 1004423672310235144) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554777) (lf 8707809033486695284744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702645114753925252) (lf 13826023502) (lf 1098989367538090058) (lf 702645114753925252)) (node (lf 1531963) (lf 15033172008) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7969741118750436147220) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 83572547584016) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687948871) (lf 12885590080) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892519) (lf 1004421477313478724) (lf 1892519) (lf 1892519)) (node (lf 3440927) (lf 7969741127546529169444) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 828755795293700138) (lf 10000343173)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 9150593980134220103758) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 6936714436824497684488) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 878287699444989976) (lf 945859281344397372) (lf 13892706443)) (node (lf 63225878470707) (lf 105563585773596) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950553) (lf 115455096930316) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 90165322481676) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 981891933365026870) (lf 8707836095766389784658) (lf 14429642899)) (node (lf 68723839311901) (lf 1008919572671741992) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764448) (lf 1004423674323501094) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657838145) (lf 7453313349478921994260) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084564) (lf 8855139796094808195088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1777863) (lf 16643981396) (lf 1777863) (lf 1777863)) (node (lf 7315742795) (lf 1004421477447696454) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 7969822192339821985828) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 8707709977384637136946) (lf 11208351879)) (node (lf 3825541159) (lf 8264925054926368129048) (lf 3825541159) (lf 3825541159)) (node (lf 64327403610181) (lf 8855446079352376918102) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 8707628889501600137224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170760) (lf 878301993364799516) (lf 8707755023276515573828) (lf 87970662170760)) (node (lf 135802102669491) (lf 9150449837458353291292) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 972885277557686284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715094462601) (lf 1008919579315667022) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564859) (lf 100067235512366) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 97862910869554) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 882786896194338836) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 783705505637187600) (lf 1826977) (lf 1826977)) (node (lf 15772246155) (lf 7600923349557583544374) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930661) (lf 122609640030288) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 972867685371740196) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 828753596270444582) (lf 155655)) (node (lf 6509830161) (lf 7896071233846752313360) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 1008911876090396736) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 1062972122102333528) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 3219847) (lf 846777890384609336) (lf 1138699)) (node (lf 15906349221) (lf 927825091759816728) (lf 15906349221) (lf 15906349221)) (node (lf 135804250415315) (lf 846751500964691976) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 9002857859474782650376) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 878301994572759086) (lf 972886377069412422) (lf 15944596496389)) (node (lf 66524279021593) (lf 95663149137960) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492374438441861148) (lf 891802892548751396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 6936714443421567451156) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 103360469008444) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 8707809040083765051412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 972868784883367974) (lf 7158066364012550996100)) (node (lf 417827) (lf 8043744265628499492880) (lf 417827) (lf 417827)) (node (lf 63228026200147) (lf 1080977167783460942) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194641) (lf 6051198663690790535176) (lf 7584194641) (lf 7584194641))) (node (node (lf 1206980094371930122) (lf 9663963152) (lf 7969939296925250109496) (lf 1206980094371930122)) (node (lf 7583686697) (lf 9150666008041444212760) (lf 7583686697) (lf 7583686697)) (node (lf 53332287332377) (lf 1098953083654496264) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283577) (lf 9002983960264349253640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85772108734596) (lf 15033983072) (lf 9002983996548232970314) (lf 85772108734596)) (node (lf 103916399648939) (lf 927841584031383592) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 6936741465019331723284) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 7895891089861657165840) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 138551351017536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1062957271447494724) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 765702101975515172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3342685) (lf 7969876238833885413418) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 783709901133512728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369477) (lf 1008923970718318676) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 7969732104954111623176) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 878304192119652376) (lf 1098981670956695612) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570648) (lf 122610311200780) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846315739) (lf 91264834125836) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 927848738104918074) (lf 9003002018643323879512) (lf 1253401)) (node (lf 139101174472891) (lf 123151745450024) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 882810541734133802) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 8707691946493453205524) (lf 17249050817) (lf 17249050817))) (node (node (lf 990895282853224596) (lf 837748699420753936) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1613961) (lf 131955757547606) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 1098987168514752575) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 9002857874867945439268) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 2751766537) (lf 102264782405656) (lf 2751766537) (lf 2751766537)) (node (lf 51132995510293) (lf 8855446081551400173658) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555110105330) (lf 7969795155348894924808) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 9002920942854914785348) (lf 5570207763)) (node (lf 135801968418983) (lf 8265069172313467502620) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 1004421474092253204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 1062958370958917644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 119307817394325) (lf 119857706909780) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575929) (lf 123156980039726) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 1062972119552196658) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 8707745989688981749780) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 100065222246416) (lf 1826971) (lf 1826971)) (node (lf 15906463941) (lf 8265123229802647207990) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868452) (lf 122610311200848) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3547567) (lf 7969939285930133831716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 7231970444888118886438) (lf 1138821)) (node (lf 12953329821) (lf 9298023783451228373008) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998018190) (lf 8265105220901695832128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 1099000919389798492) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3441021) (lf 882806687403638840) (lf 5033271307)) (node (lf 15839232170) (lf 9150512885654113337368) (lf 15839232170) (lf 15839232170)) (node (lf 8191327264458147414166) (lf 1004413776705437704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 981891932828155950) (lf 8117513257211776352326) (lf 83418980732527781374738436)) (node (lf 136901614297241) (lf 1135002771930857512) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353243) (lf 90166329475108) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 7969732111551181389844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 131953610063926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906676901) (lf 1004413780731969604) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 9002983966861419020308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 8117540261217354580006) (lf 2483101701)) (node (lf 1466531) (lf 8265123208911926280208) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 8265105228598277226574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 7231790284410349322248) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 9002983986652628320312) (lf 3154255887)) (node (lf 4362412049) (lf 85767544438812) (lf 4362412049) (lf 4362412049)) (node (lf 12691792317210438565912) (lf 122606552645644) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249018041) (lf 828743699054886924) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691192343) (lf 16107724912) (lf 1098993765584617552) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 1080966172666970152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 882810541465698342) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 9002776801278559600660) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 702640709391581200) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893165191) (lf 123159127523406) (lf 13893165191) (lf 13893165191)) (node (lf 16712081637) (lf 1098986069003329604) (lf 16712081637) (lf 16712081637)) (node (lf 3326245) (lf 801730898994544676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 990885382684540970) (lf 2617319431)) (node (lf 127005875364007) (lf 83568521183256) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045651) (lf 1135026961187029076) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 6936723444023752441864) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 963877532842246168) (lf 8707836083671761879100) (lf 44531361882121)) (node (lf 1089973376620322978) (lf 138548935098396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961290) (lf 1004392886789505044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 1062947375842476044) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 1008913531397734458) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 981902372551442472) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 1004423674591936554) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 7453331363877431509012) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 963849490866176016) (lf 778267) (lf 778267)) (node (lf 12175328519692063694914) (lf 131956025983066) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 8117450188125295378468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79790579942186610048679940) (lf 3178869) (lf 972875381953134642) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 117657945423896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762089264516544363790356) (lf 9150666047623862812768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 6936804508817045258248) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 7969939303522319876164) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 981870486714220572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 1062930883168428052) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 120952453726220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349897) (lf 131954482479188) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197695649) (lf 7084369475098456277038) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990851) (lf 1004411580903374904) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 9002902902068126203924) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 9664364560) (lf 1564815) (lf 1564815)) (node (lf 14765605060) (lf 9150449853951027707962) (lf 14765605060) (lf 14765605060)) (node (lf 16980484331) (lf 972892974609006674) (lf 16980484331) (lf 16980484331)) (node (lf 3260741) (lf 9002983975657512042532) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 882796791798988838) (lf 1138823)) (node (lf 15100813465) (lf 8265069165716397735952) (lf 15100813465) (lf 15100813465)) (node (lf 62127843434513) (lf 8855446067257749012544) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 738665108095467528) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3383707) (lf 7969885253729721565240) (lf 13624270987)) (node (lf 96218744414351) (lf 1116976278525345816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 1004418174752014344) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 972852292208951304) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182981046451145187332) (lf 1135014320159031342) (lf 9003002008747719229510) (lf 10182981046451145187332)) (node (lf 1116998273120780440) (lf 13825065000) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 139103322218653) (lf 972867685841567780) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 6936723450620822208532) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 131953878499386) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 9003074048749571244070) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 9298167898639304491024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092909203) (lf 8265123242996786741326) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 8707746011679214305340) (lf 9731956871)) (node (lf 1369129474180055056) (lf 6862972507520915324956) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 123709622509721) (lf 107758515421196) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615707) (lf 945837291111350284) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 16644595832) (lf 1062970465587003472) (lf 10268893319)) (node (lf 1548349) (lf 1008911876090232872) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 1004418176765280294) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 9002812830075578630164) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 7600761199080276983824) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 14362001492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855972) (lf 108858027147334) (lf 136355549855972) (lf 136355549855972)) (node (lf 3162411) (lf 6936804524210208047140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9003074050948594499626) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1116976278524985368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158293) (lf 1117024657037197396) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300565) (lf 8117315064743311228936) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87970662170760) (lf 1080971123154092056) (lf 9003074060844199149628) (lf 87970662170760)) (node (lf 1499191) (lf 864776895999770652) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 882810540257738772) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 103359462211596) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107210760) (lf 113260637093966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 1080987063388209192) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 882810542271004722) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8117414150532183326740) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1134986279256391696) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 138553498501216) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 1062960569982378058) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 7969885242734605287460) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421958) (lf 3252619) (lf 9002956961756329164850) (lf 9740061028098951421958)) (node (lf 15772016811) (lf 136349643374616) (lf 15772016811) (lf 15772016811)) (node (lf 48934106587207) (lf 122604673400840) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 8707691939896383438856) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1597480) (lf 8117540277710028996676) (lf 14161207443)) (node (lf 35737953558553) (lf 8265105201110486532124) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 1004393987374891044) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527037) (lf 1098993765584617484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7969714099905612644488) (lf 1008923975214694486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1153027620231151776) (lf 1080959575597416494) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1004418177973239864) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 9002920916466635718676) (lf 3195149) (lf 3195149))) (node (node (lf 2214830105) (lf 131951059927056) (lf 2214830105) (lf 2214830105)) (node (lf 15839494340) (lf 927847081992372288) (lf 15839494340) (lf 15839494340)) (node (lf 16980517101) (lf 1062964968028889170) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 765703201487142950) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 9002812839971183280166) (lf 155653)) (node (lf 4362346521) (lf 8855274904083629555728) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 9150512907644345892928) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1004423677678944344) (lf 1957999) (lf 1957999))) (node (node (lf 10268778629) (lf 3506553) (lf 9003001997752602951730) (lf 10268778629)) (node (lf 12684976293) (lf 7896071238244798824472) (lf 12684976293) (lf 12684976293)) (node (lf 103367511432038939215151126) (lf 860278797419986952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7748479262460251439112) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 131952334995496) (lf 9003074065242245660740) (lf 1220629)) (node (lf 35737953443865) (lf 9298275991627431346204) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 882810541331480612) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 1099008059235991564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 1008926174237950042) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 9298140893534214635566) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1099000916973879352) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 1098959680724140052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3391829) (lf 891803991053746214) (lf 1597579)) (node (lf 303139) (lf 1080943082922999824) (lf 303139) (lf 303139)) (node (lf 1513271053890756624) (lf 963883575726997582) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1974385) (lf 990866690986311688) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 138551552344099) (lf 990893079265935416) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 9150548914451132366872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348761) (lf 1062954524547579912) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130745) (lf 9002956938666584981512) (lf 16712130745) (lf 16712130745))) (node (node (lf 85772108734610) (lf 1597524) (lf 7969939306820854759498) (lf 85772108734610)) (node (lf 33539064487979) (lf 16107044904) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1098968476817285156) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8707610881700160389140) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 6715299469142098378768) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 123158187999296) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 8117315080136474017828) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3178845) (lf 7969822195638356869162) (lf 11074084997)) (node (lf 30239724216359) (lf 7084252369413516525592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 9298167932724164952142) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 7231862342004387381256) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 972880879511273532) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 113260167282716) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272217) (lf 122609640030220) (lf 15101272217) (lf 15101272217)) (node (lf 16980599019) (lf 972867685371379724) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 9002984000946279481426) (lf 12282159239)) (node (lf 1423205656064114716) (lf 1080977167783411752) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9445746397716005191840) (lf 1098983323579875366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 828743700665794580) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 9297861653864642740240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630345) (lf 16912449620) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 990900776048754758) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 9002839860469435924516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 2751782921) (lf 8855220865286147522584) (lf 2751782921) (lf 2751782921)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028069) (lf 6936777487219280986120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10738606216) (lf 878304192388087836) (lf 9002902928456405270596) (lf 10738606216)) (node (lf 101717107859607) (lf 927827290783072284) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 81370236452884) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 1062957271447273484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119309428007063) (lf 1080977173353726030) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564855) (lf 102266258800686) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122607492530226) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 8264925050528321617936) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 8265006136212335362102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 118753631862864) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3440961) (lf 990882084149657636) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 7969822193439333613606) (lf 155659)) (node (lf 6510092321) (lf 8265006115321614434320) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998051014) (lf 1080969471202066496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449927727) (lf 1099000919121363032) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 3375485) (lf 7969840217733447778360) (lf 1006739467)) (node (lf 12617859236) (lf 7896134288639582126104) (lf 12617859236) (lf 12617859236)) (node (lf 119311441748119) (lf 882810539452432392) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 882780299124572168) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 990900775847329862) (lf 46731190542357)) (node (lf 94300641436780481776779288) (lf 963865983540641832) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 15101305051) (lf 1004411579561197604) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 7231862348601457147924) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 1080987066810892384) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 891820491177246788) (lf 1876133) (lf 1876133)) (node (lf 3293461) (lf 9002956945263654748180) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3408215) (lf 990883183661285414) (lf 1089541)) (node (lf 1351843) (lf 8265105194513416765456) (lf 1351843) (lf 1351843)) (node (lf 102158438020456222141603906) (lf 1117005965339295822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242064) (lf 6124985639985762959368) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206980094170578948) (lf 10939924496) (lf 9002956965054864048184) (lf 1206980094170578948)) (node (lf 4362461201) (lf 783712100156768284) (lf 4362461201) (lf 4362461201)) (node (lf 66526426865689) (lf 1099000913752653832) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114393) (lf 8707854069482969071624) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 16107044899) (lf 9003002010946742485066) (lf 1237015)) (node (lf 103916399583387) (lf 1008906378532012072) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7231889370199221420052) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 8264825971336519286800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 13825114190) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081639) (lf 1062972120760156228) (lf 16712081639) (lf 16712081639)) (node (lf 3227941) (lf 7969759141945038684196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882795696851320965) (lf 3318163) (lf 8707746001783609655338) (lf 882795696851320965)) (node (lf 88859811084653856798556166) (lf 10200875032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610195) (lf 1080981565829988436) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 8117306057544056471560) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 927848735823216664) (lf 7969939299124273365052) (lf 1187857)) (node (lf 133602945163411) (lf 123155772080156) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 134148203995148) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1062940778772611084) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 107214866645050) (lf 9003074076237361938520) (lf 13745439023113)) (node (lf 12685107357) (lf 131948912214056) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 1004410480452206634) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 9002839851673342902292) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 864770297587630096) (lf 270359) (lf 270359)) (node (lf 1777801) (lf 136353804124246) (lf 1777801) (lf 1777801)) (node (lf 16846266603) (lf 1098987168514957382) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 882795692287361060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3285391) (lf 9002902918560800620594) (lf 1122313)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045589) (lf 9150593986731289870426) (lf 64327672045589) (lf 64327672045589)) (node (lf 136355885498596) (lf 8117369107938839773192) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 972885277557784644) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 8855364982673246896156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 990873288258060308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 1098989367538040844) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094446217) (lf 119859854393428) (lf 101715094446217) (lf 101715094446217)) (node (lf 96718788228421268288241696) (lf 131953073193006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1098983324385181746) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 9002893894868871446548) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 102264245534736) (lf 1237135) (lf 1237135)) (node (lf 15906611403) (lf 9150593966940080570422) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091627) (lf 129749620613200) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 8117513238520078680100) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 846767994779959334) (lf 1204357)) (node (lf 15100813469) (lf 927820693713305616) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 8855401031261475225664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1099008059235991647) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 3506557) (lf 7748515317645549535288) (lf 2885804043)) (node (lf 15839232164) (lf 981868287690965016) (lf 15839232164) (lf 15839232164)) (node (lf 9076798002144061571222) (lf 74773166686216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 9002893888271801679880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046451145187346) (lf 1008913530592428078) (lf 9002956972751445442630) (lf 10182981046451145187346)) (node (lf 136902151184537) (lf 12214255656) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 122606553006116) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 8117306064141126238228) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1135030262339436640) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 136351656640566) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443547845) (lf 107764957970500) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8707854076080038838292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 8707836071577133973542) (lf 4630585349)) (node (lf 1351717) (lf 9298140877041540218896) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222074355730) (lf 8855401038958056620110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 666607517010395144) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 882808886426894396) (lf 5301739535)) (node (lf 7583834153) (lf 1080949679992406044) (lf 7583834153) (lf 7583834153)) (node (lf 103972048137830297584173080) (lf 122607492284428) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16711884985) (lf 846758097832804364) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838675991) (lf 16643981347) (lf 990910671452045392) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 927847081589604392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 1004410480183771174) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 7231925398996240449556) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 6420169578360718196752) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909063) (lf 131955220676686) (lf 15503909063) (lf 15503909063)) (node (lf 1974501) (lf 1099000917779185732) (lf 1974501) (lf 1974501)) (node (lf 3162407) (lf 7969795170742057713700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1098971775352045610) (lf 4764803079)) (node (lf 819750800901554310) (lf 963853888912687128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995624981) (lf 1080987063388209236) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5435957261) (lf 981891931351760920) (lf 9002983988851651575868) (lf 5435957261)) (node (lf 1089971177395601554) (lf 837755298235498524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104575551798932480008470554) (lf 860278798225293332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 1098976173398310924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846089) (lf 1080971125435793466) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 1008923970718318632) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1098971775352168490) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 846758099175309332) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 1008885487810969616) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 8707745998485074772004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 1062947375842721842) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 119856968712216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102762974726248130400632852) (lf 9298240000213807661152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147507) (lf 7231952413996934955016) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 8117513256112264724548) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1008892084881096732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1098983322371915796) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 129749620490252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 119309428072601) (lf 136352529055828) (lf 119309428072601) (lf 119309428072601)) (node (lf 869299194305118368) (lf 864786791604420654) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1004413779926663224) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 909808493958610964) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 117657408552976) (lf 1826959) (lf 1826959)) (node (lf 15839346884) (lf 1135009369000935482) (lf 15839346884) (lf 15839346884)) (node (lf 1941739) (lf 1004421478253002834) (lf 1941739) (lf 1941739)) (node (lf 3293509) (lf 9003001990056021557284) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 7748515307749944885286) (lf 1204359)) (node (lf 12953329809) (lf 9298086833846011674640) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192721) (lf 9150593972437638709312) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 828737101985054728) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3408255) (lf 7969903268128231079992) (lf 11476885643)) (node (lf 131403384971431) (lf 1134990677303263256) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348821) (lf 972852292678778888) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872528070710259286072) (lf 990866690986868744) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 86321931657363) (lf 13087719478) (lf 9003074066341757288518) (lf 86321931657363)) (node (lf 136351858475160) (lf 688168) (lf 136351858475160) (lf 136351858475160)) (node (lf 16980353181) (lf 1004421475165995044) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 7231871355800711905300) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 5756068777307456864272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1876165) (lf 136351925076026) (lf 1876165) (lf 1876165)) (node (lf 1958119) (lf 945863680263340100) (lf 1958119) (lf 1958119)) (node (lf 3490077) (lf 6936723459416915230756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 801734197529428010) (lf 2483200005)) (node (lf 1315106069256880132) (lf 9150666003643397701648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361344659) (lf 8855419053356566134862) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 9002893916859104002108) (lf 11745239183)) (node (lf 1369155862459121680) (lf 7084333436405832597532) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 16711885015) (lf 122608700391436) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 1062930883167813644) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 16913031292) (lf 1098999263142838352) (lf 12282175639)) (node (lf 35738222026781) (lf 1116998268757737512) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 972882534013272102) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 6936804515414115024916) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 702640712344371216) (lf 121508719763613) (lf 121508719763613)) (node (lf 14564253893) (lf 14630469716) (lf 14564253893) (lf 14564253893)) (node (lf 1925227) (lf 122608834707526) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 7231952429390097743908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 7231952437086679138354) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076869) (lf 8265123247394833252438) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936103172250681444) (lf 8707610875103090622472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170760) (lf 1116999920173121560) (lf 891820483728162884) (lf 87970662170760)) (node (lf 31339772796967) (lf 8043645193033766928412) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004410478975811604) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 1062952873400696844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 113262784577614) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 1117015860944044072) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8707709960891962720276) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 95667175669776) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 136355548954736) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 1098989367538040895) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 909817290051633188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3375481) (lf 8117540267814424346674) (lf 9740061028098951421956)) (node (lf 12550758539) (lf 138548666662936) (lf 12550758539) (lf 12550758539)) (node (lf 65426781003847) (lf 666607518017028104) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798647) (lf 7231970428395444469768) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 105557411561507) (lf 8707836088069808390212) (lf 12013756563)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1004396186398179364) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 1062968266563715084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7969822190145161576596) (lf 1008923977362178134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1153027620231119008) (lf 8265105211006091182126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 972878680487878712) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 945837291111841812) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 136349106503696) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 7896134310629814681664) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101)) (node (lf 3227975) (lf 8707628905994274553894) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 6936804525309719674918) (lf 286725)) (node (lf 6509830169) (lf 7600923328666862616592) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 9298086860234290741312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1062968266563715135) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268844169) (lf 3539321) (lf 9003074055346641010738) (lf 10268844169)) (node (lf 15906201765) (lf 8265006119719660945432) (lf 15906201765) (lf 15906201765)) (node (lf 103367511432038939215052822) (lf 1004400582565707784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 7969840191345168711688) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 11678277678) (lf 9002920943954426413126) (lf 15944596496403)) (node (lf 66524816023593) (lf 11677319208) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492374438441861204) (lf 882795693293994020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 6125057704176870785044) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 1941733) (lf 882810542942093372) (lf 1941733) (lf 1941733)) (node (lf 3178773) (lf 7969939277134040809492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3424597) (lf 8707755006783841157158) (lf 1335443)) (node (lf 319523) (lf 1116971880478834704) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 981897974504915022) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 1062924286097981448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887580933094851559428) (lf 878285499884830736) (lf 1062950674377605176) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 8855446045267516456984) (lf 4362461225) (lf 4362461225)) (node (lf 66526426882073) (lf 1062924286098661384) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018101) (lf 8117540244724680163336) (lf 17249018101) (lf 17249018101))) (node (node (lf 83572884127876) (lf 14362894422) (lf 8117513259410799607882) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 16643981352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1099000915631702052) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 7084234350616960499728) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 131954281152576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 882798990822244394) (lf 11074183301)) (node (lf 56628540153895) (lf 8264843990133075312664) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 738665111048454152) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 13087473688) (lf 990895278289190972) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 10469670940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136904298930329) (lf 118753631862796) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599003) (lf 828753594659684364) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 12953559227) (lf 1117005965339246632) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 7748461254658811691028) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282853224602) (lf 9664004112) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1777861) (lf 119861129461846) (lf 1777861) (lf 1777861)) (node (lf 7449960523) (lf 1004423676470984774) (lf 7449960523) (lf 7449960523)) (node (lf 3326257) (lf 846766895268331556) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 882803388868755506) (lf 11208417415)) (node (lf 31338833174537) (lf 9150368770466037219352) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327403610133) (lf 9298167937122211463254) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 801715505831755784) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 927848736091652124) (lf 7969903274725300846660) (lf 1204243)) (node (lf 135802102669479) (lf 7896134290838605381660) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 122605479264276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 1098986069003108364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88520954912905) (lf 1135020368882270286) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564847) (lf 105564793733166) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1004418177570586674) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 9150368766067990708240) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8855301946572114755638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 122610042732624) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506497) (lf 1062939679261327396) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 8855301925681393827856) (lf 10805813401) (lf 10805813401)) (node (lf 999912930287337614) (lf 1135012667535818816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 1062972122370768988) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3391869) (lf 8707709980683172020280) (lf 1812045835)) (node (lf 129754989936804) (lf 8043708241229526974488) (lf 129754989936804) (lf 129754989936804)) (node (lf 118211661586583) (lf 1004410478170505224) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7748515291257270468616) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 107214061338670) (lf 1098987168514834502) (lf 46731190509573)) (node (lf 106115288719513) (lf 1008901980485435432) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218715) (lf 1004413778584485924) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 738671708118220820) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 1080987068958376032) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1004411581708681284) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 8117540251321749930004) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3424599) (lf 1098969576328790054) (lf 872488965)) (node (lf 1368227) (lf 8855401004873196158992) (lf 1368227) (lf 1368227)) (node (lf 102157552558725185994768402) (lf 1135020364117213262) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194349) (lf 6789068426640514777096) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206980094371930116) (lf 9664225296) (lf 8117540271112959230008) (lf 1206980094371930116)) (node (lf 7583834159) (lf 10469310492) (lf 7583834159) (lf 7583834159)) (node (lf 66526963769369) (lf 122605478772748) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114361) (lf 9003001974662858768392) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910035) (lf 16107462768) (lf 972892974139195472) (lf 1677910035)) (node (lf 138001394393259) (lf 1080963973643681832) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 765693305882492948) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736280084) (lf 8855121781696298680336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430101703) (lf 117661569302606) (lf 14430101703) (lf 14430101703)) (node (lf 1974503) (lf 1098986069003108415) (lf 1974503) (lf 1974503)) (node (lf 3260709) (lf 6789203550022498926628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3375457) (lf 9002893906963499352106) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 864774695634141208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369429) (lf 1117010363385823316) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 107212584943640) (lf 8117513251714218213436) (lf 1140973581)) (node (lf 133603213598867) (lf 131951865233436) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 134155384815628) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1062942977795899404) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 963877535123947578) (lf 9003074078436385194076) (lf 31337759285257)) (node (lf 16980091067) (lf 136347495596072) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 93464864358442) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 7231970434992514236436) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 927820693310341136) (lf 778273) (lf 778273)) (node (lf 118760544960648) (lf 138552827412566) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906726091) (lf 1099000917913403462) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 7748515306650433257508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164741) (lf 3457393) (lf 9002920932959310135346) (lf 22541666164741)) (node (lf 3825541129) (lf 113259898847256) (lf 3825541129) (lf 3825541129)) (node (lf 64327135043605) (lf 9298167939321234718810) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 8707664918298619166728) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 1062957271447371844) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9298086840443081441308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 115454224498700) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119307280490633) (lf 123156241842260) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557171361) (lf 136351119769646) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925315) (lf 1099000916571226162) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 105562780467216) (lf 1564823) (lf 1564823)) (node (lf 15906611397) (lf 864793388674187322) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 134148203995216) (lf 16175177963) (lf 16175177963)) (node (lf 3195205) (lf 9002956954059747770404) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 8707709970787567370278) (lf 1335429)) (node (lf 10805780625) (lf 7896134284241535614992) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192783) (lf 9150548936441364922432) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1099008066416705644) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3539325) (lf 7969876246530466807864) (lf 5033517067)) (node (lf 1433647) (lf 1008889885857841176) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 122604673957896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515480) (lf 909801896888844296) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10182981044251920580612) (lf 1080971124630487086) (lf 9002983994349209714758) (lf 10182981044251920580612)) (node (lf 105565532897432) (lf 12482723880) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980386013) (lf 945846088077295652) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 1135030264486920288) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 105565599039546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547813) (lf 107758515519556) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 9003001981259928535060) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 9002983976757023670310) (lf 1409392645)) (node (lf 1315073083908046852) (lf 8855446040869469945872) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605361377491) (lf 9150548944137946316878) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 7748299118475156291592) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 7969876248729490063420) (lf 5301985295)) (node (lf 7583637521) (lf 1134992876326158364) (lf 7583637521) (lf 7583637521)) (node (lf 12691900403601495457816) (lf 122607894986764) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854497302812229816) (lf 882786895388639244) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838921751) (lf 16644333688) (lf 1062968266563715152) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 105558753935400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 1004413778718703654) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067521) (lf 7748434233061047418900) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 85771570872336) (lf 121508719730843) (lf 121508719730843)) (node (lf 14430036103) (lf 136353267253326) (lf 14430036103) (lf 14430036103)) (node (lf 2040037) (lf 909835982755938374) (lf 2040037) (lf 2040037)) (node (lf 3211559) (lf 8117369123332002562084) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 8707836073776157229098) (lf 2617368583)) (node (lf 1035927981531652258) (lf 1008889885857480728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327135158341) (lf 1117015860944044116) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 747672310303211528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5435957257) (lf 1008913529116033048) (lf 8707854098070271393852) (lf 5435957257)) (node (lf 1089973376418857106) (lf 8264979100320919928860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 828743699524943892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 101160438923276) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 1135014320964337722) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135012671898730652) (lf 1117010363385823272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876579) (lf 1099000916034355242) (lf 876579) (lf 876579)) (node (lf 17248821441) (lf 7748479269057321205780) (lf 17248821441) (lf 17248821441))) (node (node (lf 778263) (lf 1080943082922639376) (lf 778263) (lf 778263)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1004421477716131914) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 9002893903664964468772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3309941) (lf 1098976173398556722) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 123155503644696) (lf 12550791339) (lf 12550791339)) (node (lf 102762974726248130400518164) (lf 129755190755423) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 828737103596027912) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 95668450738216) (lf 8707809066472044118084) (lf 14161191059)) (node (lf 1515577) (lf 1134992876326518812) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 134148203872268) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 119309428007049) (lf 138551552344148) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 101161445752888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 7748542319452104507412) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 119856431841296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15839494346) (lf 9298167921729048674362) (lf 15839494346) (lf 15839494346)) (node (lf 139104396091621) (lf 990907373118521426) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 9003074047650059616292) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 7969876236634862157862) (lf 1335431)) (node (lf 15100813457) (lf 963849490866536464) (lf 15100813457) (lf 15100813457)) (node (lf 1513271053890756686) (lf 9298167925027583557696) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911023) (lf 846751500762972168) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3441023) (lf 9002920936257845018680) (lf 13624369291)) (node (lf 855780147877691534) (lf 8043744270026546003992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882133) (lf 1004421473286946824) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710125068344) (lf 1062924286098538504) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86321931657349) (lf 13087752250) (lf 990902974870585418) (lf 86321931657349)) (node (lf 1116998273120780440) (lf 14362001448) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1135030266232520860) (lf 1004423674189283364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 747678907372978196) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 684626310882066448) (lf 1286173) (lf 1286173)) (node (lf 1613957) (lf 138550948364346) (lf 1613957) (lf 1613957)) (node (lf 2023655) (lf 1004418178778546244) (lf 2023655) (lf 2023655)) (node (lf 3522845) (lf 7231871364596804927524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 8707664936990316838954) (lf 4630683653)) (node (lf 15369281669) (lf 9298239956233342550032) (lf 15369281669) (lf 15369281669)) (node (lf 1089990970954113218) (lf 9150566958536455831630) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 6125057697579801018376) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 891816085681651772) (lf 13892722831)) (node (lf 1369155863667130384) (lf 8855220867485170778140) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 14564384921) (lf 108858027065356) (lf 14564384921) (lf 14564384921)) (node (lf 8255266907) (lf 1098959680723648524) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429659287) (lf 927848737836482614) (lf 1099008059235991632) (lf 14429659287)) (node (lf 68723839311931) (lf 1135012667535654952) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 1004421475300212774) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969249) (lf 7231952420594004721684) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730837) (lf 8043483056850111528976) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630405) (lf 15033172052) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 945864779774967878) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 828752496758816804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8117396152626348228658) (lf 11208302727)) (node (lf 2751782949) (lf 7084333434206809341976) (lf 2751782949) (lf 2751782949)) (node (lf 64327672078421) (lf 9150566962934502342742) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724918087124272316500) (lf 6789167505832317108232) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731948680) (lf 1135014318682636312) (lf 7969885260326791331908) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 8265006121918684200988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 891794096455729172) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 107757508788236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84122774184073) (lf 963883583041880142) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 1117024657037197352) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1004411580500721714) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9002857866071852417044) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 6715398548333900709904) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613)) (node (lf 3326269) (lf 7969903257133114802212) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9731907719) (lf 3408249) (lf 8707836078174203740210) (lf 9731907719)) (node (lf 15772115115) (lf 7600878297068635340824) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 1004384089891045384) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7305757404690416893960) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 105564055535656) (lf 9002983993249698086980) (lf 14161240211)) (node (lf 31339772715033) (lf 9298140883638609985564) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 1004400584444756004) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 1098997064119549964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7969822186296669536392) (lf 1080981569252753494) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1597507) (lf 8855401021365870575662) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 972882535221231672) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 972858889278717972) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 8043708263219759530048) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974509) (lf 1098993765584617535) (lf 1974509) (lf 1974509)) (node (lf 3260743) (lf 7969795171841569341478) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p32552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1e7c3845b08ae3d9a7c3cf8708de43ca221c38f08854ad680e901f08de3c8a80ec46708c63c72790d2b51e4211bc80e52b588b6115c78e52b386ce02f48c152b183fe0cf40c281aea55f1cec29392ab085220ec41e889b1122213c4169227039a1212956c73b0952140494d820110b606bc3cfc7eb0f3d4aae0c486c10852135a7e9c087042e036c03180bd04a93c5678a8fcf1e1a11547e952a98952127c609453f8a4614fa953c4a9093e2d52952c4ad0952127c55052a38c2618442bb52a18402140494fc5230e76489c34b929d90a622064418880a537148c10085010a754a662d185baa52f017c0218088820f0e0401f810707324a56162929381ca1fb2948cf6d21fe113c87c528f9f2e440c22c9146a51b0e0401f811724560e62221c64f08854a2e022822d00be49cc0158211251306340e052878e8e17f438052858a5e1a341da8496a50714bc8af92630d1a125a940cf2720621164811527f9ebe434422c90bca4fb086c262817c88870404221527b8e8e475492f8576a4f3061c21484d4a4ef0e342ed8576866b0d8c19a527583b607940bc5273808a017c0445271888a10fc0a184bf092d1f062e280910ab209cc43087e10f8149be07b8444a4db00640108088a4d700740445269a4d211442248fd0a4d33fac22e8fcea4cf14bc29584caa4cb1c642e58702a4c7017c12d52618a5a14bc21f525f8b52169c39842c584560b1292ec20f02f1496e1c780f708853fb636483349e2b3fb478884511e293fb623584591fd947563a391d4a4b30e3c2214775909a1dd2872d0e521d60ffc8785257845e168c12b433786c60cda92ac3630d920cda929c18f038d494610880e0854b0d9c152524f86c2084c1ba524d8542187e30f861b0aed492e068899e872b0e041ca52498452024413a52478ea61522922c75706f9490e3dd8778a483035406b8e1ca47f48fc9208b8f06122e52920c2fb06062ea291fca7b14d20bf4536523d827e125291dc3630c82191419c523980760e6a91bc1db03ca05ea1cdc57d07351fd642687f4a46b076c0f28180a46716640258240a463165c334478d909a1e32917c30b0cbd48b637e866aa4571fdc3c7c7e10f1d48a62b285670da9457e2d5915ea44f12a429d522586c21d5c1108378a4471d5c2a352218e961c0a90fc7570442458a90ec0bd01c1486e39b836ca43308748b15217870215f41cb5215812246e240ec57b1039484e3dd87a8a42318e423380e9022e0b143c3c0e50f0d483e36187450e6148163ab9204a41b1a943598730a41705442338116a413025c13940e591121f2206fc0e503be037a903c22d008e0902902c52b044215227eacfd50b0615fc8824fd59faa15ec7eb520384d609947cf4183830643bc2c0913e830715ec2be90f082ff05fc0ee8182888f04042235201806a0e5c8ffc07523fb1dbc3f751fb806a0e5a8fcc38b00ca03241dd51f785c2457a8fac02b22ce0b3417851f38872309a8f8c5230a7a06b48f7c85123db22443cd51eb827e0602361c6c50d8615da8f4c0bd01c509661178258a2bf08bc8af51e786c21d44188837ca3cb0d841be51e38b121abc2dd51e1843a03928efc18709b1104629880c9082147763f3885790b2215a8edc7510d86198c8ecc3530e01475e1b186d123ab184439851d38a5a0d8c3698730a3a3193c08082d4a39f02f40e5c21d01b507260e481db039546de2ac91b70bd1473623780e90231472e2cd80590759472613091c7847601dc8e2c7ab0edf222c3b751bd8c2e18ca3b4c5790b1a162c7e19097044a010411e87b10ed21fd42c590970b1a0e047e180412379470e06880a8a3831b2439851bf90ca1eb23c8c82b11361e428dec579072d46ee36e85e8a37300bc06980a8a36f218c444885ca36b0fa484e51b3844a00e411e51b18b8617928d7c5c50bc946b636f85e6a357083c0be51a9872e17a48d3c7f110cb21ec43251a58dbe19828d1c69102920bc2401c80311121fb28d0c0d11cf1057e0b3815f03ed467e2c0803f08de0e6a8cec64d0da60b5a8cdc45b01d604628ccc5830479465e34881490929465610081d90a761e8444d884ea3270e1c31b80eb086546463d7878b90da1e2a8c7c80311121de28c6c6a10d4e1cc28c5c1a7015d462609a867902b61a748c3c79710b222128c2c6150c65460e30b82a4a3030d74099867b05be1a743e6889b10f904ae36384ea824b04ac00a8124a2ff14ac2a445eb8b460b94033825a8bcf17ac2a685e6a2fb170c2f4517b8aee188c3208730a2f303cc07881f688231884208517786ce0a8a383c5310c421052382c7050e2a1c1a8acc23322b145d629884109003213440047f99112200a3aec75d0ff11eee44487ba8ec31d844024007800e000c2e28272903b1b7c2f447fb827e07da3b2c76510391d863b087faa2e700cc0178ec2a2e317a4401888910c51ede44587b6853f0d9c14f516f877e3ba28b6c7b711161ef23dac8890f6945ae07b81288f0b21c43c251698286051c0155167828a05040155165827604e4015516386c20dea8b0c5870c65457e035825aa2bb14b41ed84108ce31f5444d888c8cd719c42af866a954b12ac254849d1549456e5138a230946287a8acc0f50c8a0b528abc20f027a06028aac1df03ce071a11dc2250475454e1c084650729386e0188037007a386a8a8c20d06d9) (ReplayFast.packedGroup 6 0x14c420644138a62104a177c36505dd0bce1b282f285eb0d9417a443f871e10fa19cc3630671096e117825a84af08bc12b425d845e0972168c23305a10b5611982d488830e3c2204255845e095224cc52f0931125e2978496892b14bc24a42ed86ca0bb2178c36505e10b6611982d885a708cc16942d784660b5a141c23105050eee1c583ba888b0e3c22244918a5e1242249c52f09250dde1b0837686f30d841bc437586c20dd22a2c52b0a89474630a915c89df14b427744eb8a5a13aa274c52d09d113b629684ec8a8714ac2a145418a5615022a3c52b0a8d468e1c592bca32f0c4c95c4f9f871e49827cec597240d24de11692328f9f14bc8cb4655846647422f5c3652345152611785ea82170d445f08635126e042c53d830f172a19ac5e18655068e2e7416982c31f710df61878ad106de05b41b083470f9e2e72085c14b15a22f843358bc3024a043432a8f16819f1624334406f80de033c7cf8361021629ec3e685491e124b24568821306f9152603780cf1f3e042c3e68a7b06de152494592c91f394b3e07482c50f0e0462964c10d17854a2e5938f07079a38ac96785a3239e038e0718fb180c609622a4cf9f00de042c06787cd06a229ec7d8836f15a22f0c0868f1309561522941c1571f8b214c3cac8830f293ec6297852b1a3a4b4c5e645498a922f62085cf9f06c20864085837c8fa33ef42378fc482173e7c1878b9500de08641b080cf06762f841a38351173a2b4435e8185021640747d887cf830a0cec5938081010e27f40fe87cf19f63e9c15482b716de2f740649247176e2f6420c8fa08f9f2e541ae893725062f34293867f026e0b7c3e887cf10b2220c3d287d903b20ca40588271054540761ae849b098a12fc5e18bd9179a1cd4945929a9f632e541ae8937164e05ec09681ed027e04ec5e6867f05be1f3c44187d9065209c449d82a384aa096c2d382a282170d44187893702e2042c7d185a304b60044964410b82da0d441878937021638fc760801120393b063358bc30252393c07b844d1c91042e18789371d820044024866b203a042a760c35102da0c3c9648ec101a23ec2085c10b1f514b2649b8129003a40762d1825a9f3f2ea4067806f164e4b7c19083339a020ad415982a7203a2f744fe8b6f0512185c05e82a282170ccc7cf40cf80de033c08592c906c22c9c142837d03be08744fe92dd85520adc5b78bdd0c2e0a8a3c9c4ab0f254b260378ba9164e49ce145901d856a0a9c7e9cbdd237a2dba085ca7b164e2f84190810b0f37126c19d834706a22e74568818517861e4e0fd810d0a0a06bc3cd88910f26057403680711f6347844fe410b821619ac5e1832106de29ec49b923306a22b440868fb11e4e40747914fb1926e3ec42c682411f9700447ddc5a304b13ec653d893724662c9c7d8921d24e53ec68e789fd00e238e471984631c791f361a88124819f19ac0378be102164b7c1b0821906fa4b7c1878b9506ba033c24d84c5097e2f0c5ec8bcd0e6a19fc09b82df0f9a226c427929b1f3b0d4456840cf819e2f0a49dc17b03da3e9c06d89fc819f24dc91980cf256a3c9c81b84652045033e49b92df061e2e541ae821925062f34293867f026e0b7c3e687d1113621643cc87a506a22b44282830f172a0d7419d8937068e3f4c5ce89fd030a07f40d880cf03b11f2608c922b07310dee2c485bb0ace19a2037c66b17c23e7403792c91f7624ec1b08377127629ec593831d05b60b843e492dd06c20d045ce921913fa0dec0ed810705522dba3e4cfcb1e163ec407482c50f922224439865f021a4b769688ad09f774b2496a893b964e2ea41908fbb067e2e7449d828ca5934b1496f5283827e4a0c0bd483190b220c2945c67f026e214c16f909191061f3a80cd2cd17513cf603181f6927709dc1538b6e80df2f847ce810b00dd0cce2319018821724dc023858d0481041e13b833280df041c5d492df064224dc9198a7b02162b44593806f03820844964406f926e48cc53d810b15a224ec593818f03162e74945833f1ce642248488f3d00de4b72085c3432112424479e810b25b94b7e5d492d7964e4b3615982a713fa2dbc809c087017a085c071410786c20ddc49b92c5063a0b8416d8a7b06c248cc593921913fa49cc1bd807103b6084c56890131c7a39c474a810d020d404e8098e7d1c6239942378106a0270d0436f8b9d06660a1c71d9011834a389a7cec93717c23e748099011200e1b7c807859304823b1c0228e5101a2037c4fe5013a0264b0e2c69206a03300d496d5013926e48cc96192d717524b3480c90131e3600fc96ec46f25b7197c1cc92d98fea21da96bd2c525854b1e074928ca50306947664f219e424a02961c31d06420d94593921913fa0dec0ef8fa7856e0aa45ee918316dd3e765f08f9b1f523e7436f86e11f4e3e9496392d702e24b0c7d152d79f360c8496ad2d102494b4e2528bd8a59f01c44fe52c7a58e3e7478392cf06424b4456881a51d814b461099162a59f3e745f0830f17524b361a1833f15a22e7410792cb831e0702964c2b313f94b1e18e8319258b08648b152c387de2f0c2318f9ea5831e3443b52bf80c64aec12c52bd80d616ac1dd52bb818a0304015439987020e6295cc3650d0e04f417852b78a461d0c29d52b18e8612ac280810d253647bc9584f879f0e113423384631ec9)) (q (ReplayFast.packedGroup 6 0x14f2037c06f25bf2c9c97092df0bf62f7296fd2e117ba46f45b782a725bd4b8e10f8546a5c30ad496fc35317514b7611082b317514b6e28b8546a5af0bdc0ad52d3830e1aec21484d6a59b0ad415982a717ba27f45b792c9817a09dc95fc61722ed48463109176a033168c9314fd390a221d442787d506760d1c5ce81850d7a0ca437482710bbe0a425e1c7650fe51cde1a382d686671aec26b406f86662ea403792d714f501be1998ba90e6e01ba199c35100df01bc199806f24211e6e43a88988f2707b40c0410b90ea2142037cb270f2629ec80c8b2700de0a2c95f89fd05520adc7e9406f821601ba3c9c2f702960c843cd8bd915a22f84593833b068e2e745e181850f254afe93891e08f3749ec53d879b257a0cce1998ba8a57b49ec53d879b248b0d84922527b898a3b0610d917e8f370bdc5f08b2702960c841b7879b22fd1cde95c8bd917c23b0419d8737040a2c9c182836d0fce215c93d9276a573085428c8546a52308548bf406fa5222ea40378333964e0ccc9668a7aa4e704d40ab4333964e0c149398332a56f21744275211a4222c9a957c21323c9017602d805d03ed1e963b387a4a557161c2dd52a18432479294fc1d910c14a46593806f24214a2e30a8412a4f712ac5e1527980360222913c58125b5488e2c39298a4230d848f281df043a27f415482b725ba2dbc5ee8289237901be593806f17524b341904ec189fe2f0a5cac3af092d24ee2ff918480df0d4403747cd8e6a140c29d406f95a201bc1218be1164e1f3424d893b02e205dc25f84c5061e2f345ec8b950cd62f0c09b867f0e6a0804281853b10a620bc242922304ca38ac22d8e4e92770bdc593879b14f51f36568806f04860dbc5f08b270f9a0c3c5ca824516de24ec760922292772c9c03787cd061e2e541228b6f15a2090c1b78be112763b060438ec113f93e9e2ff91bc9d8307f41b0833b056e3e9c5ee80c9068e185c9238bb7173a0a845ec8419030a1af4908493b964e01bc3e6824306de0d841328e4b127619ac5e18ec11c9e01242318e448f9b01bc12187cd244e49c6022924d8b1a0902913cb2724470a148f089fd056e0aa45ee8b6f1f53185c15047cd95a201bc5938fa914f61f343358bc3021a3c4c78b846307963c32908c2710e6a140c29e8329203b1f7442d4fa995a229ec13287cd259238aa1bec1010c9e0b5a037c2f700de15e41be82410516011459380df13fa0adc1548bdd16de196e30b887a86fb2f841be835106de0bdc568865b061e40745ca465b95a229ec09292c925150df61a8836f17c24844187837d0cd62f0c32d8fa90b46152412d817b2437004400e812886fb0bdc1be86bd068e2e72908cad117c229ec33581251786196c0868f16a4171b9c2bd86e8a41308bc93d47c184521f02900c38f24e147d61b291f4a32b148c8ca51a9870246a2151c22f054547ee33c92aea3e312a494f51df86ce49328eac22b2421473610091f0a3930e0490051bb806647228c4c4a72311466611792bea31712a495051819f0e4a428a9c52524f14546018920a91471cec91348a1806e462a44fc303230122762bd91ba820f0d8c083489b8a4a4aaa448c6c523a9223e295922291170d6490d439b87020e6a444c38123f5220e2e4920890f71d5431948718a4a477a42cc03d2331213601f91cc846f089411b4275845209d2139c22904e514f6291853c874f0e0c1d343ad87060eb216fc35d05bd093e113824e849b089c126424b844e092a1ebc38507ad08e61128238847b089411e42c784560b1a420c35922a10db61ac836c872f0e041cb47eb807e454a1c9c381072510c61c3843087530e0c1d443ab87060eaa216c387085910d61c38434885f0e1c21744d58a4a135226cc52509b1101e294840689a7149426947a38fd61e8a3f4c7eb0fd11f763f587dc83b321640ec482990b220a23cec8590f391f8642c88408f2f21643cb400f8fc2003a3efc7e10fbd1f1e3f087c68f671f843d947838fc21e0a3bbc7e10eed1d9e42687668f0321343c0481f909a207a437c87110dd209e4418826905f220c41748759122223a41ec8911079209644888248faf22443eb485d913621723b5c89b0ed520ee44d883a9057226c415480d913620323eac89b0fa921b64368874909321b4424483990da20e23e9c86d0fa5211e43d8846902721ec409480790f6201a3e2c87b0f891df643d877c906f222c41b4811911620423e1c88b0f85156644485588eb722243ad48179112205a389c8a30e25226644e871290c32284389485f913e1c4a42ec8990e25156642e85588f4f21842ac47a590be15620ecc7a503b11e8e3d381d88f431e8c0ec476b8f420762007c76b001d1d9e3b3800e8ec71d8c007475f8ebe003a3adc75b001d0c9e1ad832686530d6c19444d78a4a135a241c527090512162938484890f149c24343d5870a0f521ecc38507b10f4e1c283d288670e1c219453b8a4614ea29bc5230a6d14e62918538a4ef083495b412b8a5a04aa923c52b248d49161109244a4cb1c849325263845e498a91ec52f247949be11892769fdb0d8c7f65261871e49ba8fbc5ab23ed48ce10e921c888f193c223519f8702467a8d9c57f23654676119919ca3970e0c8e5518386ce460a150c367054109061168240882b14c420a44e78a5a139a1f3c38d07cd103e298840e881b) (ReplayFast.packedGroup 6 0xb446944c85a7c633e4642826b06ca0d8c0f093e706c234b418b81ef02f64e1469493e1190a1abc6a2863927c633e42c180331a7a1a4c58b8b1904761ebc436865f0cba117c36b833f1a8234c40df8356a7cf34b435a93e09a5b34b49f18cf904d234b41b093e503de1c740f093e703024fa48bf8b22a7d7190c93053e99a7a07bc3948b1d093a2c7c1e28496a7cf13249f053e5a7ca0be417f8a6ca7cb293417d8b18a7c74f8496193e306ca0d8418b81ef03c21ad42c692e702f54f8e9618cd503de07841b08d2d0b1a09040228c8502f2053c52682f914d94f861b2836100de0c6469682fd06022c629efc04527bb165c12053db8d5e35129ecc05f04a94ee625393b8a7af077c0f381c0a7ab08c411782a08c9b10ec24c46498c9a1922374c6bd0dd14bb601592bb25d94f4e01e8236a5c71d4c97153d18e2e125a9e7c13f02f54f3604d83f4a79708641ba53c980f247168e2823aa78f47f41ca53c583361b4c275537d8e6a4df29e1c74f0d6d02ee05c80bb00554b6e10d874925b50c9e0c286bd064d4f06110888ea77f1a3c17a53bd843e45fa9ddc35122c54ee609a867909094ede2818b50a76b16141cc53b38ea2479297cc34125f11c3e4298855110221bc34e870f0c5947be100818709ee47bc29d53a586064e929d8c303026619ec16f53af894e12b462553ad8292126298fc207263d056e103815aa75719e434c53a582664e929d4c18b03814e9e07f80fb03ed4e9639d8207095e4c7a9d1c363031e07da9aac0c70c2a4d529d0c19107c213b29cfcc2d0832289a9cec41918094e6e31080c908254bd606192f4a73306e48bc53978d824b329cac6450cd94e4e062825105494e462c78668a71f014c12753778c424dda9c6c1ed05e94e2e35d86e8a6d74dac0d753898e3e1a2c348925b09d54e1e1a69252a6ff13fc103937ea70b03d416853838292125a9c0c13f092d4dfe255937d8a76042c373537ba5760a929bcc38f071a13a29bbc0c905494dd62629204a6e70074090536f87b64dba9b8c7a102b54dbe38a871909da4db60f39174a6d71e743ed52f9830a1af497c81b08f431e543d0535382e20492996d2df0dcd4bb613c9176a42304fc5ca4bdd83ce13b25ecc34726592ede0649210975300ec1cb8b9d815227f63c187f6926b1fdc1cb406f926a27f403792ed17ba4d5c06f4935973a4d4c5ee893500de1d5490f8bb717b12e765ce8ba8a6d317fc43d5329842a4ca29b3c3af08254d9613f8336a6c7010c02e802aa1ab0ebc2064f59a1aa3d6423790b6a6c305b4021935f80ba02229aec10b0a754d6e2c4866ca5fb1b1c97e53598bfa18ca7e2c3b3081d2dbe10084ab021a3f1494d4b278aba15b43364935926a01bc06f935717ba2dbc59353578bfe49c414a4b2797520ad45934b6f926a01bc919934d16de2f741558b26a6ab0ecc209533f907a21425f0d31b073124d649a8ba913fa2e761598b2695a31d4c7d349398e8e17f48de493593fa24d4037933f26a62f7249ac9fd15a24d540378bdd0eaa487c5ec8939126a4d5c5b791bd265a17f45ce933517c14d5e1548b26a6ab27f49a9c2b7164d4cb6997827722c6076c0ef932ca6a3077c8b1534f84a20b24015534d8eaa4862194c18506514d2e0c5818d00550ca61a08328a69306440e34fc59f8a05729a3c7170e3e1c0a9a2c78310d54d0e3358650a6831a2439846498c921cc299fc213267b1d548b1533b8e320a9299cc7e710ae14fa99bc03b0159495613b930d03ce495299ac1fd266618361a0860ca667140c39a853ca6631d2c962532f84ee1c5438c833703ce4c32996d30d0e420cda995c18506531af419453298ea6151a3fdc52f0ff54c9e3a992b88fc721d43f15325823e0474015451b8e92146a991c519042a223a3d3c7830f4d4c860c892fca63f14fc7e2815aa63b1614020839304764c6e3d987f6a63307b40bc531784f6177295ec74925794c568b382f2a6271b4c27745f98bf215da33ec67f026e121a306c6bd030a0d6c28187350402148c42788510faa47b443a8329064e06bc0d886e90dce482c04885c50c7203a42f288630f7603942ac8273058a19f4306885ca62304f4178530f8d9a064c1678338a61b09dc8bb530787ce0fd297cc6e925bf1e7c44b406fa5f201bc3a392dea59b062426c406fa59a01bc5d49307164d4c2e1418290a61309c41485307854e0acc5b789fd25bb02f492852cd80de0d5c5d492cd164d3f4e0ef81ed02f529ee09e82f280df0d4496e8a7b17b22f8439a8ad10402140c29e92f90eaa01bc11a8fd2a60b017c12c52dda5f21d5453d8bd925ba27f45dbc41912762eda96ed2f90eaa01bc11a821d26094af610f92da94f74be43a98b2714f6145c971854725ba27f228dc2150a36151a53dd2bd17c22ea4593833b14f64b341ab52bda5f21d4c95e5305868e17fc070887b237a02e4148861105052f362ef83fa94f7146410a85430936131425c8a7b179a0c14102813511161f943ca815b02ae01b4038810513fa070c981c1e701b94c0635d84d8a5ff1f8444a52fd87b613b297dc57f236646fc2f452f997ba4bb69768b26a5ef084497552f587be028a979c3af081d4bc608681aea5df1c9424b52ed856e0ad415589fd175248cc5b752eb817e0382974c0bd22ed4b9e0228240a3df47bc0d852e582fe04f418c52e1a3ba))) (q (q (ReplayFast.packedGroup 6 0x53a62af8240a88b165ca2254e788c211546fa54c38382147aa03c031280d4e7e29785312985313e07a8128953714ac2988c4f18ae2a6c043939ea86703ac2279432a9cb116c32f54e3803a0b523c4c76f0f1153862988bac9a5f14bc2988d73234634baa6fc7b50ed950262c79408a9bb1ac4a6253afa9ba4ebc53b54dd894612bc539519180824642a6dc75d239553660d580aca9af0354a0254d582da049a8ddc0532375534e0b68120a9a306fc0b68124a99f03d409054bd87fe52f2a66c39913fa02b2a65c19f29555326021926b024d52b60df852b0a5a52b2a63c2dd1a6951463229450a98b05c493354c39a6a468c6c754c1a916367aa5fc52f0a6234fc8d18dc29a87350c8d18dc6926b00ec05687831269524627f8bd4a8db03d416b532b8c8a51b242fc6971102217a627d4910a5614bc9958c4ea92314ac2979490a97b01642cd83aaa97714bc5dd53b1895e30da995c4a518ad18ee0df8124801f18e43c785810702213407486610cbe07ec0c3863b058e0b1427e84d7068204cc41f884321221f743d193b1001e4caa9fdc52b0a5e14b425393faa97304d410384a50e6a4a0c29d54b78616462262cc52b0a5a2bdc62984f718b146a62be91a8a96b14b429894b38142176c1f354b18c8a0b5aa57c7f3072952b637e851ea9571b5c28f49a981a60ffc4d454a98f161fcc3f54a8b8a5614c454b8a8b082e2a62a53c8810d395296297852d088d528e0248126a94303d4093549b8b024a32a4cc4c90cd5525e29785312932526c61a9497083228baa4fd22b0225527641b87ee943f106450f40a780ea029c3be8770a92f07d40f194968ec71df43b1549b83ea14bc0f18531082e1074a4b8a16a93307d4295852f03c614c46198c63083628b4a4bc08701b947168e2807ca92b0a6412654938896522c6625491895e4ebaa45c52f0a5a522aa47c46f08b2333c662948d8c863e7aa45c0f70881518631c80e907321fb43fb87f301ca1e3ca304cb5998a32d4223c38f088d164e2c992e695e72bdc27a8af2a9131b4c0cd8336a90f170ca20c57d288118ee31d86bd058d521610c831523c94fe629184ff0cae228c94e8698a3831d1c8e0530383b64c0a9fbd3f927ed207e3c6881f022e129c218548380b20932a40c5a328d54fd604985c327e951fe3c5877ea8fb0ffc50a547b8d8e139aa3cc56704b551de1aa8294a8eb034c0575473812602a2076c38701da023c3ad547182ea05940fb546f832213baa36c32b05ad469604985c307ad21de8d281a510ee1e348cd546b85c2096aa34c6c90e01519e17082d4904320843c78116a75b1a449d651718126170c8b883d6a8cb097c11d546389b649829dac0412769518643682c7109a517e1a08660a8bb1cf41b680570d31516e2c1863904760b14a2cc0e50f51515e6a582990e5d514e0779452a8ab1614020823c97c316140208be0a8a718f421940b7816e2182a28c6f9289f163c3374d458b0a3512a26c15100f1512e00682c6a893161402083968bd317142f454478d5a19aa69ec58f1a795116358866c812b1ac433540578fd2221a007c227012a015c007540f8aba503a3c3c0e9007e045c3c382c4a7d30b149f487ca97df0d045f7543984c650e2a21c7b5049951061cc91a70bc950fe0298261279150f60299420a7c70d8c1b293e2a34b116c31b91a4a8770d8c1b29384a8730a641b582ba913b171444e5437a37e1792419c7a310664ee2a1ac0a91b2b03546ca543382a6045a63ccc79006a00bc65c4c79991a00ec63c54318ef61dbc03b542ba85621a2a17d34522f950b63bc87f907ad50ae3c094048ec31d841eb472f8e5e0d941b39256a853190c92c542781d6045aa12c6430aed508e8fe8398a80702440498d4b28063642a10c035073247f403b5411805e5042a0fc05528215076077875aa83704d49d59419a30e055aa0bc58f0df2199aa0ac4db087d4f969f28b14a58f11bc963541380aa01e2a08c0d100ed503e2b68668a81b190c92d540b8022007409354098df619baa03c055029e01e2a02c0910151500e1b183672803176c0508282a7ff20c443053fd8b920f5a9fdc4af18b94fe625384af14594fde51889b1094a28e24d3c36506c20c5a05bc529016e07624d2c9a505fa269a9fac7a90f621eb43fc878110ca0f5c054841b0bc94fce2c280411a894fc60aa807897c32f8411e53ed812602b29f4c7f5073135166a2823ca583190c33342d98202193c16c48738c7203a496082c50f9603943c68873245f48bc08b52c185fe0c0408b92c10cbd4f9e5d382ad16d94f8e32282d2973f0cf45cf53e1812202b2924c3250b8a49229edc77d0f59464611d8d458f621fd41cb4d418df219aa69ec6430df219ba560cac315820cfc5694d3980aa0eb2699c03d022e464411d4d318912496a696c69500dd34a631e80ef086133e607b812699ab08f432f886d0f5d321600a82408e5f1cbc1b2836706c22e3c58a82a716c51cbe1b2836127c24f8c67c8d2d062e4f9c69e8c8502da33543978d290b064f6a397c72f0e521194230844f08ce34cc6a08d391a8a1654321866f0782144c9004d2986ca0d846968317190a05b466a8d3127c633e401e814b27c21a4c08b878d10ee4fa469493ed1a8a4fbe31c865ea7db34b435793e0a7d30d8c1b282d30c6a191432f8d449a630d8c1b280e701d2) (ReplayFast.packedGroup 6 0x31ce6398c1d055e2e22b00cc63055e304a918c645246157fe0088013019557f625f9380abf7497c12e55f98a024772afbc2d705e957d607b8120abe7008c09155ef860657baad6c1dd2b591e76184879caa8b19c4374479d895a1e7229cc4ab0a0214e2469c5232a8a234aaf8c4f7030e46529e2c38f278a262a5b1c30316c55066a0c869cabdf1ccc0fd84ad021a195caf155ed955e043458e479b8d761e6a956c10d25594a76181929cabd73f8c12f902a9caf395caf4c26b1f41579e25f923cabcb09ac72c557b8ace15b4311488b8a1a13aa3cec10d040a0d0c282888b0fca1f9c3ca879d2af5578e099867b2b5d529e0ee8494a4131cb4390872b0e4a4a8c90482310466529aaf0c2f105de051412c55d98cae13fcaead5d5114556b60f680e0a94f576417a529d840e56b494e84af0e76529aaefc1db22c54b7e28292deabbb04cc94155db89864ef2aecc1e506714fe610393f8abaf08bc11982eeabab4a7434d557baaf6055aae9c88d0dcd574629392d30d76573e41e8898ab9b16742dd536b864e0d040c2936a8c33187430c55cb8e66195c34c55c99f16112c7b55503a30e540aae3c38f07161242ae2c233071e193c2bb52838956081c08692832535570e118822f10dd57068b484968e13190c336469f8986481234dc69f0e121a6aadfc4b9240956de10d95b6ab7b195c37349b9840226e2addc51309d956e604380deab6f13149235599892e566424855b589de079424c55b38cae29c296fc6e725be06ba375c7330dd61a7aad8c65716394d769ae86e890ff1cd498f40e3a60a038a3b1c76301591bae43f86eaab5f506434c55ad895e1cec29f55ab804600740654539a50614e2ad4c0d116dd569e0a482f4ab4b04dc24255a3959e04345e055a1840e080c4ea554faa9e520a3cbc1330e72056c3cb8885294d567e2868540ab3b10a4242559b8a060d0c8ee558f882e081cac75599828611128e6c1d123994b8603b875f8ede1d7a3a1c74325c2210243fc87510fd565e39f8536ab2b143c2765593894a3132ac8c67b06061a72ac7c73f0c5a14fa8e2c033238956361d786228f431e840ab558b81fa07daac4c4172749561e0cd8193088956160a482f2ab07010411d558191021a5aa21d4430f51001e2e285e510c621ac3dd87b3000e08eaa41c59b290555fe0ee8496aafb00e40ae9404a7b700e4055815da7b608ea0acc15d039a0562abdc1d1035d11d62138474aaf311bc5f05577a34647e414f4c69894a31a25dacbb513f6552620c8bd6a43b4874aa4557581420fd2ab9c087247d55c603789a3060627aaab7c4f107f555b60378b93060629e24ebc6390f0d273e4eb89cf2ad7105c4ea556980ce096aab3c26f04c638faaa4d54901c1559628986fe8f4b03a43d2556380d60962ab0d1fd00f95536033954caabf392c1328fa2aabb12bc4d7555b93ce268425789e49807300c20c8c1a80af0db402b869c98b7316c5eb84af14f1316e6398aab0956316aaacc67b27f1555e06a8ec4aaab48b41fd55539c9e035c7f455518e76081c257853e849b45b4126554f8f7220048e5554d85ca096a99cc20d26714fa631c80e927d1552e0f680daaa9302fc31151dda4ee477442053398e864ce44205547843a4792aa2c6c1256d550e3c09472a94f19ec34e40af90a619eca5340ab815e000c0555541806a01dc8fe8888aa7f4a7429f486f817a0a7a316c85510de18b2a9ed4df00ed54ee10881c0aa7300fc2378639244d54de31c80e9058d046608c800d0159538e07494f0a8370b84a71946a8317062c081534f894e506a976d3d525d94806119934e9f3f3e7c90051f58ae647d2a8fc6892a3d53de27994f6a9b30244a6c553580760e5a9fcc73327f121de2bd8876a8eb00bca3a537f8e6a4dfa8fdc4a323f554262319524a54b1674a8448d38402234a552d2a5154954ce01c823aaa6300f411d51c186c64702a97c03b073145f62be917ca5a713ec969515389f6454a451c523114554b63aa91e48c9b1a24326432786820c9a9d0c51527414cce1009332a5fb144c97e53218a2a4c8291cc3812471223e10e888e90b3089442c48418e862102a95c1db03ce0382a94c0910b8a09caa93c465073154962c08398aa47011ca90c1bf0251547e2ba857322d200ac1db8496aa3b45e4094551b87be030c20753838d224e0aa8cc59d0b3e1cc29ddc21327754fe625493f8aa2f09dca4453298a224ca2a8ac19109d5544e10a8542aa231c9439086512545543e1f383f0aa1b1b2c0c884370a2a13aaa85c5d307cd54262e585870aed3cf628a844480cb01940fb4e239e7a035c06a8e229e7b3a6c0688ef08277497c12d813b1e79541e32482d6aa0b14c405f81f6aa0708140ab48d389ee14ea468c8d111a615da9d5c4a327555406423881aa9ff12ac2808f8e98cb2b0c5d1810d14d92a965528aa9154a128463246198c3215daa7ec50d07b64dbc2a381db03be13b439091748a8b08843ab8544a90b1d44a4254fb843e0382a7cc21306f153b6227846708ca53b46da54f7893a226c99f8538a9eb0bf417d8aa8a9e707d40f180e0a7571cec9d54d579bbe52d46ab54f18c720b12694c47b1a5153be5a484a3169553b6a468d9e95eb19143344af395e62bd2a75c82b10f947be39d91ee985730ac62a84191449484e25281129107089442c92131105)) (q (ReplayFast.packedGroup 6 0x1082666d6bf195633346d985290a4e3732b5fcccd079636cab5ec09307a95aee0d38508ad73149429380eb085d37361df8dccad6f03dc01556b5897230c2b4ec7530a8137366e6919180aa0ea270ac5290a465124692d697084133366668d250b0a14a429194491aaa1fbc4088421056e46426aac5290a465a72666cccd01aa00ec29485230842205440887830fde485c70a8287280a3552b59c63d058959ae28e966aad631d2c1bb43d98b860f62a32c58528c95abe0178076acb70efcb2d453d8e7e14f2b56c41d08362eca3a1c20d0e855aae33186650c315aa61b286870e6117e62f885f8a96f080c03894b68b67086c2a145ad8b6616b42bb56a78d1a125a66ac58319a95a9649e89252d47195c03746478c96191c39856a18d121cc43258498ad3f1abc9ad569da8925a5c20f569b8b46096a338c7330d7a0ca433886e6ad331094b4bc8130fe15a56320863f0e615a4e357922cad23165c3374d818d7613e43724d7f8e9a46f23c8cd811afe07da0abc10d0942055c3c884848d071a0c3408576ad1f0c4c53d568d8d0a5a2e1d78b952d1307b4209518fa8e6463c8d256878ea2551ab42c5b12d0914fe39f853ead0b16dc3615683875e4e6a29fc20b083a14fab40c5e7268a02aab3fc685092d01f621e84ee80f701f4000807aacfb1d3c2618540acf7173c1f35679a46e070a0c6c11f023a0d9c95d81f7031a4c92b3bd3d500564aec02f82a4aceb04f40bc56738c8610fab38c5192a2559be28c82152cdb13142a1566b86aa180c382566986a24862b33c5af0b6a1b0ab32c7210e2a18cab31c13d0641131e10d84c702371d3c8bf41158236001408a566197822e8c15c89f29663161c2b285cd241a16ea558c26b2cb92ab65568ab5055e2ac22d2c38b0b492b5e5588b3f06822cc2553cad7154d58de14e965095bb14042798adcac6b58dcb1a55278062549ab2fc57d2a6921de01b8876a3f713cc8fd50258bbe4092acac6c72b29542601a9508acbb15fca9955db8e9e576aac2c6912b09558e2d595628c9b050c32653a18d9e4e8240fc0eb103d16962d28576a6374c6c8d9565b87d25862b2cc981131210a44b9565782c607da5bfca65094a2dfab2ac3af2705310e2538c42aca746047c3846508963e3254cca9918a9594602f9640ac7f141c42387f0a9b7536c3f64ee188b63b82788cf112c7e3c5a788c45708de3c42ac9c03f00823c3a5bdc2a7056a2dea554c3071551169e2d382569533564c54c849d1545564e2559592ac6f58dc15382b5170d58d6b1a8b3aac9f296452782af149559362508b548c5b1cfc316853c954b2a945298b4f095e2d2ab25d2b5206d490e2c695cc8a7308040868538a42b48549219528ac9311a41cc53fd812e4ff25a6c03b08c6489a4c6cb0b166e0abc5a6497f91b225fc252898cac8f3cfc7a684571e8d591607584592519590e22b9226ac83169c12c50ad806a489a247c48f09dd3a3e747846f08b242b2747d09908b6425271bce8f1c6638dc22b8e3c9d1f3a3c23784591d493a3e74a845b1d1d58fe22c8feeac7b18dc330563b90060f5a7e7cfcf1e1a116c7eb5639885204347be563798360aac5bb563596b60abc5874a7f85fa29fab19d165030158c622584631d49558644480352ac131ce1198c729d9301540298ec8a04f01540299026ac4b00fc23792268cbb18dc32e560d8c9e5892812c57d1fa9291e02a8053204929165238a4497c70c0c5f155e38606578a522ca452c1953d69d38440960b19e402b4a81a9ea2c141848a80a9ff0434a7f562f87b6103a241c679090540761c58389079d2fde13c8290948f291410281ff148d2b5e5fb833f06862b5a5fbcbf7067a2c0a19bc277031e0d3419b4bf981ee19425f6d333203a0ca2582d4f517d92b66582833f06862b62582cb05067a2fe2ac6c5a52b1958b60f281ed01464592634c72d0e5617541418c69013207dab15c657095213fc9be56299dae034473b4c1785960d5a3d3c5ff182d19de02c824e8ceb19d433b87a6a5e314149785545aa8a0ca2b13c3532c4d31ce639802aac4f180c9105211897e4842b12c1010889588e03789ef0612268aabfc9ef00de0bf44f54a03aafe45fa500c5852321269650189a506120c0c5004a03942226c417d8a02ac4327fc1a189b6ab6b076c2a353e7a7ce56d44ee53e7a7ce0ae41588b66ac3f1c8438c91d8ac032dac1588bd6ab6b27ec15789ee96fb12bc2538b7ca7ef052c9fb558ba3ca07741794a899d362a24851535d8e421c94ada52eb8a064d72639c72d0e5603e4ac54741843e4baa1b6c74106d931a604e8c1897e3010401e8f6697031cf41b64aa795be2fc41a08c1e94cf04940814a6194c2299cb008aa709462a8a533ca6118e631a45334a619702580455384a3150a0abc5305601895e129cb004b8198e6299c2528b80ac3b16941dd561b8c8a0b52b0cc0bf081d015e39e8056ac2f15fcb0ac055238f00cc8e356139f5a0a647d14a45841a08041038a44ac2340d414c9056983317541414aab89f63062544c14f1efd299e5558a89055e299a553caa7150e0abc53155c1ab8e5702aa5c1dd2a95583e0209486ac1b2a1c0fd8ade982f08c4116829097032e041578c16ac0358045be560b85260cd4141560985323c82b03c57d2a8158163018700abf71cb4390872b0e3257eab01c33906ad) (q (ReplayFast.packedGroup 6 0x149c29183e5989610dc4b783e49823149c29183b91a0e13a41df8beb9456312a5c1c3af189513a65c183cb09d12e0e1dc84211a0e0f6c1df840d081e1c940f680c3018e2e54683838908420004293852312f6186421e839f00552d661d792110e4a1032274ccab0772108468383db0a4e148c2748b5917d611345c18c9897d7341c1dc85270a4632745c1c3bf2cb6034c5158a2c96b3330c2268cc696a70654015498587c215da4b5c96b08c6117c2268da509b636724b5cda108ae11a46f984db1c050f9630c840d08260f940f696a70aed10260f3840909dd10861dc85290a4a149c291898512d6317461d84211457124c24881ed0e4a104a4b5c3b90a4a149c5a9896b145631824b5cb53130a0ee4655896b17062d641d78c8096b3046c34294a692d725ac1dc8985092a077408d849116a632ac1d78b5892d70ee429485250e2e1c948bf81df12d645d4613496b8772261438b917f03ba124c1c5868d0d0a1a245a98001195614945ac896b13292d4e1dc8bea930b0ee42928527130a329c5a98beb18c12d4e1dc89850a4e14946538a2b995628ac3a78c5f0cae3122515d2050a4e149460893bd14560acc5a94ca78772261465585290a4a2e0c1d78bb097d71d2428b8540970748142948525170607740ef821b042a125cb3f87250826309c5ff8c3f151e2ba408684ad19d92e0e08d917f0e2e1c643a484972d122d6629485251902309a4c2c5230a4a31441dc80011956148c2928529187610849cd8b830a4e31749c18beb130a0e3ca8d8ca703da45a40a38413073e57ec1e7804316b2091495a4ca7ad4e2e543928689081a26561ee8576877314942918ca707722f424c8c40d081e1c9428dc1ed09310ee628d8d0b07720f0c206840f0e42079c27743b99a16146c1e1840d0a36342c1e18bdd0a26342c1dc8ca7000232ac293852317920e3c21b84bd0c32264432b899497bb1034207872117b913a627384e90e424db268dd3f52365345e0cd93129a17329c683c5230a522eca679c51309cd0ee6653851b000233cc29485250a4630a44b78c5112e20ebc1dc935d086e1862679cca70a4e148c6254cbfa9fa30e2653c4c3097214942938bc70972146c6558ca729fa14a42938cbe994f1d246534c818a5214946404ca78a1e56d4aca43b9881a45d424483b903ce13bc367c6cb0d9e15da28dc51b07b6149c6838529194e148c61993c117fa126c6558d0b186e13141e38c25151a33cc6764d0b8a4e148c29484c3186533b61848cec9a0f146c1ed85290a4612e45d94cf388de11b46d2451b994e32ec28d4ced8e22073c0eb870b28313346292852317a131f605f84128a37149c292852318ba4f04608849b1956334462f8c7d0a4a148c2938c5d0e22075c385865718c24b6c28d8a9f15f2043418495030d39334629285230a4e130c62e4ca7995614942938523194e334462e85171892318432b84c318bd334629485270a4614341ed8c32997f309461b86571871329e6538cbb8a4a148c25c8bd0996314a42928c26994f14a4291850d07b62eca650c0132be532462cf86890aed320661f8657188131f6292852718912056424850890271d3c2a0480f8b9e15da402c8130ff9148601d806110060e5a210c5290a4a149c2918c5d075e30ea1e9c00d01490ea6408880480030e742c380011b5632ec2c68d0701aa14a42918421102a1ecc8d940618a521494b5e40019956157c00085870b1a0ea43f687f700c21fe43d98521194e32041e9804119be324464c84db24c2216463e45218fde204429485230842034c65883d58fee1ecca2a43a98af222246538c810082485a030c7f3109201846538ca108d231da030c7ed0eba157c2bc85290a4e00d4685806108c611a42378e031bee33b469891911b8901862bc80d71b65000665583d50abe15e429485270002013c030880f07261fb43f9875d0ff2205c42483a907a65afc63b8dbf1b6e3714a318520901f0004030804f0b1a0f54294852708ae33443f6875d0752203c65f8dbe99a3512490b803b196100062c683d5000215e467987ed2892485c1c9919f005a118c668808902de346a679c81719e6115cb5f4cf387aa1fe41e980010abe15e429080430112052c0b78cf30726345c3f94cf388c611a46794d17909220e42938523096631dc679ce031be6518c6ea452187aa163429485230a4233448cf841f8fde2044315841e98ef14942918dcc8a430f543158d5487ab00042bc8d210082342ca2487ed0fee1fe43d9875d0b0e37ec68b83d510b233ca1eacc770ac6158429485250a42010c07b802b01160f546ed809f0136057c0444d178a52149c027806107523722685c4572d81203e2c68d0a800303342af85290a4e148cb61846308de115c6928e150842203c408875d0fde485c00083a90b1a342c6688d171a62346a692c0cd0af214a429195011a4a0e5ab61c0cd0af236cab60c39917865afe29285270c6e10b2a80c0411a43161c2c68d209b6714a429184212d2e0e4a283c5250a4e18dc22985072a0210b2283c5250a461b74229850699bf149429384570c6e36cc1cd4cbf8082157c2bc8cbf28aa2f849fa846908de36dc6e2946319bd373636e85069b672f0c2164ccd8eba0ea241ac5270a46054422784b32d72205c41a43d38a5214942e183d299575afc65585290a4633343fe881301ae) (ReplayFast.packedGroup 6 0x3414b2e80392a861ec211bc36706c650046c881e91b5232e42e182851b0e09346ad927118f208dca398db10f0621ac40e424d86c60d9416c93e32876366c6d8887719b508de1b38363280236440f48da91972500c1c2872f044e323463c805328e61de43fc875b07b203bc07484cd1b364fac66d41e9849a0cec0f081e906ce08dc1438d4b28ae32e43888d5b2876336c0e081a515711c4665c833b06c607840f48367064a4b0c66d81c1034a2aea11bc71119721cbc682825f007208dc3d8878106c60d9ca2b94011b22024ca1a47119a0a09341b183670e22352ca008d911972024c65c836306ce2d94397825f007208dc6ca87ad0f8a1ec43c082bb067a0292388c33b04e20a32126c72f1b0e0a246a59457049a32340298265051632e463c87111a0909366c382890e5e0a2c65c8d05280600e41268059151f0f146c6424d9a961cbca2b825f04991d363a68632943328647c890fd08b2450a50cd5c908ca113c87b4a179432381450b83cd1945285e6f58ccb01aa285c6d3803b151e1fdc3c18bfc951f285c6d38ccb00762a3c68f858d11120e542c08e13291a481c5734a19951e347c5ff8a171b4e37ac50c8c1119de035c6124c11942e369c60885811c262a3c7ce8d1e984b00d43f5815123fd304650b8da7006a37ac44487f70f06332c0698bfc97ff49c46514a179bd61cac0fa871b0a5614bc0f18a1707d6332c70783c71c0a038431980d50c5628bc51b849d1449285e6ec83bf1b8e37ac1ff81f50a5614bc0f18531199603841e583c7194638140698a1696a708a4048875a95cf33bc22c8df88f13045c3c48078951f332c01c8a8f194637ac5a98da70b0a2b9c1cc87f70f0603545fec0a9280a024c6a994b51bb12d4e54783cb19452b9e5738e13291a37e422583cd1c092b9e237845719de522c6fc4a1b973a222250bca1b142e127450a4a8f999600e413580d1151e376404980a9143250c2547d4b51aa655f42c2857f1b4e0fac7074a198a5e14c402980551a8526562dc866a911758eca244887a22e115c888482d81d6116c31b84328fc71f8c79d84571e6d1f8e237845920f51c46048824c8c7f0654081424d8c7e15342a5824d04e518fe11d840b0f521544288c7bb04e5102ea21823a8773140c100937c86db13e444d41d78d0a12420e2c83d105900062948001077214942058b530a4e5ad2000c40b09362d4c1dc80010ca61c4429481cf03ae1c2c293850d278212e426184c5184a2ff461b8a8d06122654ad7869915ce04144438215265206440e287e9186a0cec1b6450f8c8648f2205cb53240a0ee400086530e1a14a429281d3039e1c2c293850f18622ffc28884f11116310431f811b187e309c28c8ae90686102c96f87e3151e041417b813f24f9222e28b8b528c7f086c547821515d2102c61345118a520ee42928b53240a2ffc2a18541043e1d4c50c82b91879143e000858916a61444287920507720004386852903a6073c3858527182218fc5fe888b15cd14462889512911730e4612865308162a34263866a8c7f000431f86430c822d4c24a81e5111530465a98c110a1f1d242878540982300045a986670e9e567a5e3c04902512d4e291852907722eca0ccc19916a5265608684ad2b5d1aae1a8933c8a3704fc204c20f02f50ee660883b917d630445e389950a360ee438c87150002194c38681d3039e1c2c293852318be4dbc1ed93210dea45d42048afb0cce319c62581df03da50343a886ab02fa304c2058aa098bf16240004c11932a0ee400086a926de1bd43354bc7a9fa26525c1c21d06e92656292852317a200042c483b90e922654349851b0cce00024cac3b9132a1494293852318ba1d3c62f4995932a0ee438c80010a4a148c63686a92d1926561dc84b917d5261610f85428a37261428d89948fc71b9c3f18b80932b149c2928bc68a370ee400086430e321c5c1d7851a930b000432183b90e321c541ed8409881a10248ba451b8a36104a4b7c3db075e2f72274c3b117b90ee61dc84e90a4a149ca7e8bc68da7190432195148337066c68b84430da525ae0cd86d38da60cd24adc31504320de2274c3b909d1102e1a1848e8773102c66883b903be12e48bf440b88160f6c86a440b877207b4392840b092e12f439283b903da102c24c80010c86079c97e80ce87730ee41d7962e891f141499692f0877332ec00083b926ce123c321880f875e28aa247c725075e5662210c38d13290f961c6858f101d0ee68ae8721077207941ed848f081d0ee63928b9480030ee421083e52b3e25bc1f284210772000465585290e2e1c54ae38b831822150c0ed81dd09da13ac9428497086e256c1df896a92b7256c4c24c11884214341f24beb8e321c5cb45496f87ca1084294852712de2fac3a794fd186d2fae1dc83e52b3e10824b7c3e508420ee465585290a4e25bc5f58657182215048bf850f03be457461c4c1199562fac32b83e5084214a42938749197d2fae2948527184a2e0e1f294fd084125be1f2842107721c64acf44e98a4e148c5e443e58a4e148c68383e5075e2f221f2cd0719560ee421084e907ca25ac2938523081a103c39281ed172a2f221f2cd070a4e148c5c183e51a0e0ee4293852317d50f966838421077200042938523071e0f9468385270a462e0a274cd0708420ee400085270a4613a46088b830712))))) (q (q (q (ReplayFast.packedGroup 6 0x6c419483270586248c03787330cf6535490587130c161f023eec35d05b62f640fe8573004215842b7856907160e3c3ee87a3025a04dc12d95df2be6232c4688329093209c439282a0abe753ac49355df91be53ac4c155d3826e04b449395c987160e3c25d849291ab235468b88caab8f0e241c6860307e956d64a293ad12f922ce45993ad117556be39d95510a6e229c25194eb11752666ad789930e7e2662ad7c7390e76263aacfd59f132d569e3aa8fa691c7238c9d688ea9feb0d047fa559f89ee262aacac739296d55763069332aaaf1d2c1a595df1fd955161c4838d07e523c647884fd0a06261a478c8f109ea23b2aa1d5430a0a140c4b8554391d213fc4784eaf9e0603447575515827e124aa81c4bd2a031a14ae354eb87160e3ca6bc13f097e124aa6ac3410dd152a680e84c90ad533ce1c6838f0d8e33caa21c5152885529e310838b071a032420a54699162518e03888faa8af0e241c79141a28243ec22b914aa8971854206544383224de2a1dc38b071e04cc09a94348e0f0324383543592824eb44b4412ba9620df407e812aa3cf0c4434382f103ba479aa12c6bb25a61ccc32b883b2ba5506633c8309277253ac34c540da2be4ddaa01c34315812e7e5cf8ac0a7eb302c1598a22a7e308643aa830f23c94f8e5e18432a71f0cfcb15537d8bfe35fa9b6c3412a892416b4b842287f350041fc48ff869a4b2a47bd0ed227211bc7bf432f8bb20cbc141421f843e046a157c90511ee0abc47f536796322c941578b06a6bb27541588b0ea6830e2c1da9425181917362e585cd0e61056e25781330606056a996d59b13654ca658c89c7055a2c1a990c2b1160d4b1e52582b1133d36766ce91629be74b1c6f953138b1e32aa6f9cba71be627ea985c2b716454b6e15b89f2a58f4b1c68f89eea58f0ad415c89c6a4c318042fa8576a493147c44351ffa3ba27528d1d5571fc5308651f82b31841445e38b91e498370acc60d51118c3e15dc2e89176a0f712a483d50d9ab4629e2272c4df09ca0fca86ac2cd0ca142f638a8650987f30fc78950b989b6147a855c5cb0ba24ba283dca53095e2d3a7fac7350a0655127b4c46517c13d662ed84db07cd2d165a2841916b53cde289812a9d1f1d3c9484e1584f60a3a6fbcb9314f20bec5d34c639fa23fac22c8f12954737dc55184ab18c5384e0a18c0c9c1f0d5c14a4e058c861112701c6630cca15da6fdc351249d37e65e58df797ae129453c4df385662c926f5c20f031a05f26edc2b313f537667ac8dd91e9e118c7af4dd988ca119c85e4dd586ce030404f81f69b9b2c4415889d896af12a424e8b569b93147c1fd4dc78e9651a26e2cf6d08be3da26dfc6fd2d2136de6db8f9108c63e626dbc46508de45326d9c6d70cd536c61a99330973b48e401d8b9c9b57010ca6a4da981aa06940554c0d8d0a12524fec9fd1b492dee14c8d8c96eb2dec5ba82ab1819369e6d382a9054e28226d3cb750566278a6d2c03b29ad36862c092c699df15b46774d9d83be0a926cdd55d146d10ee1c583b50286125421d857687cb190c1f24d95807e03a42328153103f52a408b4325889e207a13ac325289609d26c8c0d51b1b00ec04880a90ef21e0c3dd87f704e615341cb4d87aac6457c5db85eb2345356e1be85ea9aab576c26380889aa71854b0e4d4b817a0a92260c13f0d0a130424a4d438b46346a692c7690b7534861808b8e9a3f0adc58c4d1b827a55a2685c6912b4d341e26d960c9a0b09fc368833899df09ec8ef4ced82aa504a66dc05319b51c4638891a299b7099c9f84cd1852e54a2665c25b24ae018c8bb4cc78c86136c2224cc3a1b211bc85c4cbf8d0e5a3a65dc5b5048106c60c283410361256e3a8895a808b004c022930a9973293404389c6967f32e44ed82b9167d32e615a82b71425001e2bf825f053218ac0034cab8c8619ba653c4692a5d328e26d93ea993b49243dd87a923651d6e14c952884930394113863901d215643ad824929e132662979340991b1d4c640c5ff0c651aae10986aa98f30c842f54c6d8b0608f2630c05504ca166c03b94df271d317e2c2952e9883010cb5b4c3f987e11b42308ff2987f3fd42338ff0987b07840f7817a88ef14ec23b8825904a214261cc32105e530de3aa8376986b106499946c98d924882618c3532d61309e9388290984b1d54aa34c1185b60c725ffc7210e561c64a8c91e28d7f135c26a86bf07ad1efe2bf87be97fb3a3cb234be7ab622ca2573d60d27592aee07796b2951f03bca2d488787e659ec1fd4877837e0a52435d097215611647a447bf8072346a3dec5650aba16ea3dbc88721bd15ae2b485610b75158e2b585630b751c463e7915e85b34e0cab19584848b0d9c3a986170e6108de34382f083d332e411b81e90e5e0a44122826524e23232122c2371a9607a46d494572a521ef43db872f290636341e282371a9607a46d494572a521efc3c09403191a31e48e14237997208dc0688c8d05b232e411b80d1191a1c4412281e91b521cbcb2e87a90f6a520c5474237846e1c46397826504be0b64646424583d21cbc396871d06ca0d8438882a7055609143198be68e2332e411b82b101a21c44646481d806e0694056471183d236a465c836706c650046c885c3049a0b669388d04849b15fca1b965c846f32e41b38363280236440f48da9046e) (ReplayFast.packedGroup 6 0xfd2012c06f133202bc4b9898f131247ec4c088d307160e341c7899112ca183c48b94eb004a04dc46d92b111e5234e1c5838f23f626049d689470cf60d6c45f838d11a623cc4c88024815f24a4057892a816b10a4ad240af933201bc45f80b5115223c448886070c12257448691fb09e604dc49f82fd015e49da488c911124950d633c867b286924464cc80b51152244420b86c10a4a0d6c03788bf09e614dc427958310b92446478835b00de22fc4ae91fb127e19ec469802511cd22a6360852506b601bc1c5838d071e22e48fd84f3117622cc33d88a910ba213cad78417132222da454c6070c1222dca5388a8816b0624360852506b601bc45f820b083a14fc42780b50cf253dc48840b5816a01ba488c85d0c0e1824aef895c816b1494af288bf0a7e216c427820b07160e3cb0e962f10ba19cc24c812d0f4602cc05a8910ac5f181c3048911927e529c488561d917e14fc427867b10ba181c304961d057204dab0ec38b071a0e3c4c8890cabe7181c307891692330e2c1c786790cf624627b0c3ff1ec13df67c284571ec53d861c4838b1ee6115c7b04f6f87160e341c78f771efa0ffc7b755d388ae3bdaadac74b2a8d47a610891e892eb0e2c1c7867912e91cde2b9802903621cdc9e5558387160e3c33c867b2b05567e2b985610ade15a41c5838f0cf219ec46893ad119152761c5838f0cf219ecada49798a4e14944bc48d5871a0e3c46a53ab8ea618ca49fc38b071e24fc9d6895e91670e2c1c788b2a5af0754058821d03960dd403692d6a027345c4ab492387160e3c09a81331245264e39d88bf07160e3c34c93ab12eb19ec491491187160e3c48593ad1221238e1c5838f0cf219ec47140b78c1e02da48cc979275a250a46ed49d072922feacf88bf11ba127425185b912e9237645f88dd2b3e16e4af98992917f22fc46e959f131e12744b948d7852a0a441a38282917f237448c88d7122a567cae982b1117d235e46e89192b3e04dc46b9013057222faafdc6070c12258ca5389149233567c25184a52bf65874462c2b9056204dc49088c5290a2462b0ec49d117157eeacf88dd2ba7126c1c4838b079e021c46b462d840218b246ed59f2bf6587446e849b2ba5587624f84a7119d567e493838b09360e3c249959f07120e2c1e795ad24d918b620b86070c59574eaed95d2abf756dc1c48569071a0fd426392aaabcb0ae415895e491af235c4b884a5119d235e24e84a111ad57ce24f8970abcb04dc48855dfa94e243a46ec8dd094225d2ae9c389071649b41e755c993024d3445d55c78c1225921acc35906be04dc484559f87160e3ca8a528d82a64a32ac1c91d275a249aa90c26904c63e8aa80c5852b05500e1ff9535100646928d1c5810af643f22a2c5450ac2006412051178a4e149421a4bf18676567a5cfc7512431247ea018b9e903b076c27745458a8a20741aa85730ac219bc014801917e2049c48f4bf1acde24f4492892b222e13fca909456903b15cc0148561003204a440e866f123f445c492481d8a8a00640148129124a571c37e91168a8b20741c48545216e51243fb87b30712515485b4545903a468c2a28573005215841c48019071e247c6798603125224940948bf1222e2864336857f2a0208f449387b108521fd4a2490f2923f23841c6838f127a0d041a1891f1242345c631d2050a3d15168d1881d07120e341c788e12b8e24f41a08343123e248468b85450976318aae3c389071a534e30183f0a4d300a400c8128a34720748d18389071e4fcc87951a38ae600a42b080192a8a145428e8925125219bc2149117124e53ac0934c63a7e643ea40ecc6323463f241c58fdb071a3f7c1c48fd100520064762809329a6207405692691e26067c7e181212b3f0dac9e58920a9a71de43c187f90fee0e5c2a680932b3d49a61c68fdf012640740148019103a02b4789819f29a5468e1c491a31fa1318e1c48fd118c6468e01d8ec498c70e347ef8ec501260e247e88c63072a1fdc3c191a30151318e014838900320e3c9348c63025206fc7f8552180520064a90559f87ae0ffc7f15437806615fca1b823a9d0f3f241358e86aabf1d441bb54d58afa2222a31d55f04be5792892c389071a0e3c873845722494dc62be85e5234e222299fc71f0e2a1ada905c35112b519de2cd8676a22f0e241c78f8721fe30d67c984592289248e4a493ad1305009667980250712147444348f187160e34b0c48cb8936594a44bc13f2b911f7628182010e6a1274969933f0a751f061c5838d289504de09b923312411e6610e80e08e27231c35e8733030a07ec49e96a5091e249225dc8f12b3e23d209bc921116204dc25d8933056e23ea25dc6ab11c10b0e173825a826f2484aa288b12b8e2f6409b82c3123a15cc01482d7294e0e2c1c793ad23ce518c0fe8923123e249c47d806f0a5202d41ad8185026a0c2c2539370858704dc5ec88b1294e24f448f813306ba07f40c28341124614a405a876b0f324bc449241379162529c09b80b5124504de5ec88b109e204dc463857300520b5c48e81b184320c3c09e911705e104dea5381b117b204dc0c2891e83630e2c1c785230a4e14a44b188cd12be12eca8a413797b207f4a5387dd10b6231ca4281b1026e577cae98923186a24aa0d8c35d0ed607643cc87db123e24f444b835d294e0a5c1bf86bd0682)) (q (ReplayFast.packedGroup 6 0x45140cf85150a3213c41bf8389071a3e3477d83f5012600ec2ef810b029605bc75280d300aa029a200c5150a32100c1bf85730ac2199c0378459080214dc21484ce88031464278838907160e341ff8dcb1ee606fc1fa85df0802261c20b85ff13111006200800109a210a43058975132e260c39d92b70d71182e00088bf07160e3c3998d81112a223442b885d0cf6527420c841724ee22cc490934d2b924eb44a344038806551428a96a50ae615843338389071e43e42019545071a0e2c8728537085201bc28c84cf899e1f042e344cf80de133c2e3c967127e257c4b1812d29d62332267c38b071a0e3c47889911176133c4be453787160e341c789610a3223c43e08991130e22f4267c41d2cb1100e1bf85730ac2199c037838907160e341c784030a6e171c267865711ea4f1427d90f521c210a41ff89831322259a267c389071e440c87c84cf11da14149e245c78ae61584333802500de0e244ab89510cae13e488145378ae61584333802500de0e241c5838d071e345c5ee89571296195c87244038ae61584333802500de22fc014838900320e341c7840321f243cc32b895711ea345c28f84c50246237c0868f64880715cc2b08667004a0e241c5838d071e100c87285370a3e345c4a589530adf23c43e0853f916a10744aa4537917e0e242b985610cce100c87f838d07164394012806f0052006428684e70a7e10a447684c5024614dc46a453f917e0e2487f8573005215842b78569003223ac262812311a214de0868f6c89cf0e2c1c6838f08f2264444b893f12ce239caf788cc88070dfc2b985610cce0094037802900320e2c1c6838f0cae116c4ab8d171316147c21489831322225c4b381231ec10dfe2b985610cce0e241c6837f2d4a43aa1bfc5730ac2199c1c6838f09ce5a94894845106fe14542b985610cce0e3c1c696a5225211441bf84e70a3215cc2b08667071a5a94273838f225211441bf84591ef606fc860838b220e377445f912b07120fd42ef810b02e22fc484f410b800201bc1c5838d071e132c9d689910a6e1ccc085949d130e100c4b1410b80de1ccc29f88c91286081c6c0810b114514fe03787330002009433d812d119a2354201c4030f363602096c67b025914de45f899711be252439d82072bc5139e2b985610cce22fc0148019071a0e3c273853f08d2449422b846f06fe14dc7bb453f89ce15cc2b08667117e00a400c838d071e44a4895845108b20dfc7bd8537839a147a273c5730ac2199c012806f005200641c6838f1a2e255c47286570a0a44b4894850d08b2254c7bd8201024653ac4a7867923e10dfe1c4838d071e43a4893845722590db639d8536839b131409141898cf60bf434c4025804a10ac27388e0804b139c47080252a8904b618193f8804b13c4037837f0e661af41ad88bf0a2a00940e6812d11a625c44a0852306da101409b895d121e183c43088570a76081ca758a70825b13c428a81cd004a01bc1bf87330d7a0d6c45f838b071e195c4958523090e04dc49082130a7e19cc33d89190932242c0c4812d027e567c103937f0a760cec429884f267a1e543b5894701664b5c454453f890e04dc28a85c70a7e244c307860912c21f044c445c78a46195c39986bd06b622fc42f453f890e04dc1c5838d071e14fc4c895f32b8e243229fc189090e248410984f10d7a1f0429f833b267914fe3aa86570e6622fcb1586e70416224c44a888110ae1f84ae5853726020bdc2009547116d121e35e820d271d0db619f82fd23b90736012837f00de22fc0e6848712fa52744c38945016a07141b64487804a171c0e6c97900de0dfc39986bd06b622fc469897112da25a44a08405031225740e687e710c2183c4878137067e1cda012c06f06fe1ccc35e835b117e0e2c1c793ad12f20094469897112da25a40c4840512ba07343f388610c1e243c09b833f10820c1c48141cd90ae20c43f0853b0a6e4c040e683ff090d101645f94a711e21f0448788b912e614fc30492b6804b0e2c1c793ad12f201bc1bf87330d7a15cc2b080250cce0d6c1c686570c1625f4a4e898706da10a43f09129222a218420295fb12c61f044c7460b87160e3c9d685c7924e01bc8fd892886ff139c012806f07160e3c4bb88f506fe4eb44c1842b132e47eca21898a86ff009427388f506fe151e4cb842b8a3255121bfc0251292139c47a867100de25d44bb835b0a461cec488898b031213cc8fd89830d72213c41d885d259a135c1bf8967294e151a1bfc42b0b8e13cc8fd89830d72214c44088a506fe0e241c5860f0c0e182c202891b133604dc17e89930bfe196422b91b721c5244601284e7288623d239bc2fd1081151e2a3891a8d73228c10394eb11bd19c61c6838f0d721b04a37898a89cf0094273893c8a8f183c30489670f82266a273c19f071a0e3c33884f12a8613f4282896d26f2139c0ed87150a8d19c633889248e2722fc1c5838d071e46544b894fd132210344bc8605253d19c61a0806f004a1c4c2b98561004a199c35e806f0e660d0432b86710dce224c44088bf0772067c1918021071215a41c7891124fe0d5c1b48137122e1cdc922825d2c12245248bc8bf05ee1a6a488c19f24d10096679802491e719e4ae7889a91a701bc1c5838f286917ee76f95d31ddd00960128389071a145ca694025804a02be2fd8389071a) (ReplayFast.packedGroup 6 0x12ee0008d8a8857084c9a4441f8e324d42202c29f0e32077c8f2440391f2241c11782311f52241cae1892f056e22b2200c50d07cd0e3e0388158871b08b4118828c87170c54335438983f60c9c28187db26d6215c0a980b286ff27644e984a313a90db601f858110e50d7e35186a90e610d6695394ee84bb00fc12e42dd977e10744f9425da93e0e6210acf872302232c61a41d188c6113487a41cd88be117422490f882df13ec282850118dd04de1a08baa82473b6c86381a71ea9009610081ff03fa2832010c01903da030c0638181188205f200cc8fb0032248415a81d0803322fc2a28025098624ac49288bf0a8a009426488c703a21cfc0128751039a22fc2a28021124e04d494188e12cd2084c1a8946906f2009418a86b124da0062014d30d03ce041a00cc029071200641c781271c6e249205ac67f0169008609180250b72009445f802109921512010c021004a1a4c45388c511b5048e0918025010e132480e4123918e008601082f7004a15cc014856905ae05bc3438123026e57820e8c9330b7200920e6d503004905be47d82ff123900860108123860a23ea058c4c3278502be34382f280430bdc49080250ea202c401088e912420bdc012875101620084057812281671cd429d40af871e0e3468b838b275a009449080af0ea204dc49e89291212249c09a91e506b222fc110821d125622c439a80b32be1048e4a082ff11f502c61a494f880430bdc0578921071e0e3468b838b00424eb449e88e11252249c0fd818725a61f74421892b0f3e489419d92f0804315cc17b80af0ac219bc014814b0032048c09b8021071215a41c782d504ba3c8448e82dd11c21f8c0868f34815f02c44904025804a02bc2b540b784320c3c3a5834b06f102c61a596b0804b0734012816f016e265a012c1cd03a223d40b78997004a249405885730ac2199c01483890032225c46f8123021a3df47b741d182de151c0e6c92500de195c05885730ac2199c45f81cd016e12e489c41cd925605be45f806f0162249449e84ff06da214c44096a50e761a5cac1806e821710a424281d1066500960858925016215cc2b08667004a01bc45f8389071a0e3c0e690f1226644e422884591efa0854399816f1296258c68b836d12c2214443a83f50bbe36020b7c38b071a0e3c3e08991099605bca54421587160e341c7895712ce345c4c8898b0852260a0e6c92500de195c4b394a711e21f0448d88c10562266a085c92500de0e2c1c6838f016e264427382150a32133a05bc537124a02c4012806f005200641c6838f016e195c4ab898311be345c215898b024658e447a40b7924a02c42b985610cce00a41c48019071e43c4899845908a23df489e8519024502c6012806f071a0e3c000810b11a625344bb8d170e6625b435d80b112e2073405b895c839b529c202835f121d02de1c68389082e25cc2ff83f48163042c4bb8001085623a41c7838d004a253468b896d030e13f435d806f0e66234c45f8537119e50ec0fd80b112ba02dc487813706860c2402b40b786be02da058c1fb28760e2c1c694a7081e243c058835f0e25042e2b985610cce01bc1bf840302161004268841f097614340e683ff09ce24a421489268a6f56dc2b541cd88b222fc014838900320e2c1c787b7039a3dca25dc403083e1164268840102160dfc2b985610cce0094037802900320e2c1c6838f0a3e345c47289530ade252c1ff8f73024653ac4a786792315107e268840102160dfc2b985610cce00941c5838d071e44541ff841f0a3e345c4a9894b0f82586429f441f80de12ec201838b09a215cc2b08667071e44541bf83ff117e4514085840109ce13141c780290032048c7c6803f0a6601bc399838b222a0ffc6ff84f1004a14342e386bb0a6e135c41d888d1b02107c90b45c791da043446a45378e6600041c5838d030e1aec47388c311c623ac20693b90c0a4ffa25dc38b09a215cc2b08667071e44541bf83ff0802042c012806f071a255c47a8d170a3e262c0c384ba89a3042c037865711ea0e3c1c6802512ae345c4c581870802147c201846f08ae0dfc2b985610cce22fc014838900320e2c25d83ff1ede07343db44bb91ea00041c5838d09ce259c4c194a72c32103c206891b118202c438c835f03fa49ec46f892310651006b52810b080615cc2b086670a6e12ec1c78401228d12ee012838d071e12ecaa190128803100c085837f0ae6158433384d107fe14dc012806f00520e2400c838d071e114494781230b8e252c68b84008b8f0e241c7928f117e515c0b787c1295114de2b985610cce22fc014838900320e3c29b85c708a2515c0e6928e8b8f22fc0148019071e451c8a2846b039a3e3229bc5730ac2199c45f802900320e3c234845708de515c0e68f8889a30e2c1c784d108d2115c88944d187160e3c88a84512235133e01293871295042e08595448803171c214896082175a9428c840306fe15cc2b0866700de22fc1c5838d071e10048a2911507fe042c26784cb08f2264449f896712c604b446644cf807e04141c5838f222a22fc8a2819f07120e340a584cf1d4a05dc5fe8efb07ea024c2688fef17e20a2c86844d1807e0ffca24888b0fda1fdc2a8875d0f1e0eac0058110899f0e2c1c7911500aa3bec04980a781a6029a085c403071615cc2b08667071e100488a8dff117e))) (q (q (ReplayFast.packedGroup 6 0x36c17b852f0a5a11045d14bbd991e489c6564ba3867613dc50b852b0a5a14c410a851f13e62efc5d6835308321d0c5d1499ba58613dc50b872303e21c6c29581e303d614b40e09163133605ec19086af2c0a147a4cdc71b03c6458c2c68241258607ac0e081f50e562d5c15280db002a08b40f887270d6a0c6417a8bbd05ae266c2bb85af27cd2ef627b8a170e4614ac29685670c8a16ec943851e96af078c0fa858d0482036c00892c30e561c6c7dd9177050a0a1c8b18b570d6a18cc94c4b5783e2078c0bd8321161f16e46f94ae9a94a3522548c3810706363a546c52f0a5a321c2238c9a94b706fc9a94a218c8a5a424dfc05f290126c6019805304c201e24d5d4a51add266e39181eb26c926668fe88e8932f26b44d584a31361264e0089372931f320c65984f7142e07d40f1853107d20efc68a80dd1a1e3434069947c93172d5c5ae49839b0a260c67b49899ae207c439382f11aba4064a638aba89fb13f428184f51595261e0728aba9307053c65649819a32509c669481f82a600fc40f497d8bfe16ea1ddc5a1077525e614a829104fe0d5a4bbc26b286d25360fa81f103c607ac4a64975888e3702090c043024125ce18a835692e309ac500496d8aca4c124b4c47b2395259e67d8d231a1a34246598d191a3a48e423d94da92cb14ac297885c92c700e466a49578c6e18e44ab8d1892c314bc2968d61088e374a4aec52f0a5a35ac2238dfc92af529467f494d8f22327c0a78cea928714ac297885d0d5e24a466c815518fd24a60a8815319111bfe4948c2889ef13dc37f894312ba253422a844912ae0f1c1df83cb03e2078c296853119d6370c5e38125004606043578de726b60ffc2b683e71bad257e6b08d6507fe357a4abc95f2add253639189570e3613c44af87030dfe52344b08d9f08d61174674894d1be925861e586ff291a250c4ae896319d2012409483c7004604940f881e303022584a468de30a5a14c41ff8dd30d5e2c9c1f349638dfe250ca4694e70792326c6f18cc503ea14ac0f1852d034e034c06e89c109e626fa4b0c3bf1b81257e30189568dff1c6c39184f112ae180c37f49579286257c4ab8c5892bf14ac296816f12be13cc27c8b0292bf14b4295816f15fe13fc57e495d92ba13ec295852d0a622ba42808c3a92bb14ac296853115d613cc57444f7928614ac2968bbf177a13dc563495988322fea4abc52b177e14b44aac4f51779254e0f881e30d5a499c1e6817892a30204015494f8d6e21724a6d48b09e20f1c6cf84691c02252e37d83fa928f13e45e8494392860d544a5894709f225342958bda928f251c4a6c94b128614b427f84f306aa2f524a5c52d177a252c5e283551285252e29584f5177d25260b886b50641251e295852d17a1251651084ff1469250e27881e303d6071a4a0c6370c7224fe6cf94a51ab924f6254929a92670c4c65f85a3260a09640bf91572435224e3a39358821722543f08893105e042a497c33f23b924ae009801b013a02240b996569253106420d8c54924f249c83d8b4f0956296a493ca5716ba12b45a54925855a0acc5874923aac64e0a490c9210b72248c54984a31519248e25293b0924330cc54885b9188510c607584590861240e48181430925247e2c486af15e923e620d954889fb2b3427e8bd0915b23e420182a911592476b3182f492371b1cab249198e9e4ae248bc88f02f501a62c4866e80cb01a403249158b6e16c42bb49139166070a488c20f24ea0702487c0c70055243617e8b8092170ce40fb829b1f61242637e86432b0e3fb2483c41b2ad5240e24893830d120b5247dc355039123d60248cf891e3168c11785890d4e4634b4a88ed8bb215da475c597190a52c2474c0312899006600c8dea91cf006488848e58032380a471c01924c1238600c937a91bf006467748db80323102367c0190d9d235600c8c90833300640cc48d3803259da468c0192695233e00c96848d070064341418d80320632466c0192629232600c96aa918f0064b3345ad803216b22fcc0190bf1231600c96329187006463948c1803258b230cc0190c3122fe00c9208917b0064a8848bb80324a9245cc01925d902ee00c80ba916f0064992461f8032187a45ac019240122ce00c9362916300648cc48a980324a8a453c01923bd229600c920e8d87006436148a3803245ea44bc01922cd223e00c9164911b00648b4402b803200aa2bbc0190aed222e10d966c910f18aca4348739c16379c6d18dd70c56583a42ed3af00dd215ea9580a290831b742f34833853a0a423f3c86d0f1648ba3f1c50d111d1f061a681208f6f15f48e4479f872a0ff448244d189a20fd2275c4eb110d151610085448a7f0c0c29f41d188be07423cdc57d2805133e1b4891e855f133c1574797869e49523b5c03b07291cde3968bfe8e270104a3246e7897a5a3229bc5750a6d1ae636395ba8d5300e463646a38b02329a122c52b048901f60ca807c8003000467246998002365a33fc001192919ce0008de88ce300046b14667800235da307c0011a9d182e0008d128c0f000466045c7800237b22b9c0011ba115be0008de08ad700046f74569800236ea2b0c0011bc9151e00c829708064aea007c525001d151639a92ea8a7f12bc3cb453b8c0e563a29bc68b23e9139e5db957689a30fec28a83e6899f100c15382ab12b1) (ReplayFast.packedGroup 6 0x37413684f7142e04245008da307de0fa41ea41eb814e037413681eb070a08945008da2844b089427b8a170df2511a112c0dd014e09b40f58225070a13dc50b94ad0b121ab49ca83f5296a28046a68d891b5a32f464e8d5c870b13dc50b83ef07d20f1c1ea422583d6037427b8a17044a0fbc1f4838507ab382c6eb8cc90f7e379a1c2c0a705ee254a112c0a701ba09b450081eb014e0bdc4a98da283d7126c084c0a702aa0bdc0f881e3030230d206ec0a705ee1c8c0f881e3190603740c08c411a3903763918c83014e0bdc27b8a1703ea07c40f18531021207ac082814f02f208941de83e91a1a32cc06e8d0f13523452112c6931a121ab469389572c4907ae08486930e46320c4c186ad078e349c684895708ae42b2084c723190613dc50b83c31a1a015493383c70296342468a81eb1a4e04242be8d411a4507ae2c08109870a32ca053c723014e21e408483c71a11042643c87910d6a1c8c0538cb3190621e43c884f7142e14ac0f181eb0a5a53141e18d0d00aa1d7c2be85811a46349cb4986f92985029e43c879107aa029c08486b5298a16141e1822500aa1d7e933814b070a250c673438581a64722112c92919c211bc22c8dcf291a3702084c79110f20f540538109195e523c4944109a91653740b89267198a333c34984570c6e42b2053c8790f22029c35a83c7298a3372053c8790f220f5462c8ba3197a14c427b8a1707da364c0498385006608940fa81e31b32037406983c30d6a363c933805507fe052c50a80a700ea04243af4c5998b20f1c65e4c5998b20f1c6d64c59806614ac29791b30f621e343c08c59033e02b4006811102961ad42654c59878e13dc50b852b0a5a52ac8d987ad10ca15fc2f492fb1a9a170ca5a8d9287ab13dc50b8c7b07aa323c5dec3e919262e8c65487bf192d0f5662c8c7b177a0f5462f4c5990f21e4463f81710d6a499a5dec46f08b232b4a468c9a951b368467f4943ac8a378ca4694a51be236846b2487990f2250c6d18de70e46347427b8a1719922a341f48dd6951b13dc50b87bf07de382a4a1cc9f0e4634741c883cf074252fc1308a0090f31e444a18879195a1abc63948798e46320c0f8852b0a5e078c43c8c7f02f6119c01e93af177a18e431b8a8c977b1c8c66a8c8290f31c8c64185830ca6522c64d8637089a316432f88790f662ef43918c8309ee285c1f78c7b236632a25dec7231906323c0208bbc98b3522c64d844d18b1250e3c8894318e701bc62c8c6f8a5614bc636c4a9093e2f2262cc52b0a5e310e5df84a3177530ce1e785a10b7530a62af85ba93073464a458cd292871a4c35785b9128600cc4c1898f1852160c49489410cbe21e43d9826b047530a64948db4931f53b44c78db519ee112ca458e00931f53b4231844d298233724c1c94309ee285c0fa81e30a620efc4c18dcf1be20fa46ef8ccf01ba0ffc06989f09307260c4c74a8b8a5614bc5df8bbb094a30d24c7c26b1639260e27b8a17089a119c1f4898329160fbc6f18dfd1ba61efc662498383e214ac29781e30a6205ec6708ce719c630d41ff84ab094230ca4a1c7231a4e255c4a18cd32916346422690ad131e34224a1c72303e214ac0f18531020a05440bd8a6f14ee29e420b8d14925309ac98e479183c607c44a1810502f232243918d0303ea14bc0f5852d130624a43c883c71ae2254c6c292670d2630a24c1c03303ea07c40f181eb130635c454587730f160f1c3c88c431af603ac227811698871c6c295852f0e4e52344a74a8b806626c4697805500ea35e40698cb693071614b228d7b291a52946c28da11ab1250e3918d03191200cc0fa81f10a5614bc0f181eb19b2250c3c889830996052c1e38d71078635cc545826b28252a2e3b787ab14eb09aca804a6b806650fa4c1ccd9291635ec01986930d5a0f1c6c28d710c6e590a4a1d48b1af61c8c68189431ae2112c5f0494389ee285c1f483ef1aea360c65b87bf1af11cae1378a4c8e474b0c39581f503e2078c0bc872324ce16e406e8943129b27cc5e082b71639250e4a1872b129a260c297852d0b1a078c0f881790e46499c1208015088216e41e38bfd1c6e2a2c0a7845719b92536297852d0b1a078c0f8872b02f21c8c9338241002a11042dc83c7128629c46218a8b17f91c8e0f181f10e5605e44a187230e3614ac29781eb0e4e14b435b806f10ba38344a695b314e229d453b8a73188629f48fd8df514d652941a7833498ab13dc50b852b03c607ac29694c2951738046748d9f1936378c0a7846f151530a6b1286350c6e10fc6bd494398521cac0fa81f103c607ac62a81810f2230d47ce894298ab1cac62a4c298e5630a462acf9d12a530a6614948d0e5607c40f181811bea310c7ce894c988714bc2968a7114ea10a45394c298e5607c40f1849b030230a4620c155186b14ac2978a7114ee12745394c299f3a523464d872b03e2078c24d8181128631fc2278a7097ff15b41f34bc780e227ca053c4f7142e0fb46c98093014e36625d1c4f707de285a5abd29905e9266e2f786328e5716341208015126e4b0c5ab899b05162e8c395871b178e18cc2b385ba978f13dc50b852b0a5a2f1c5ff83530a3d2ffe27b8a1703e214ac393852d063257dc5f8c34f0a3d2f1e0f881e30e4e0d4447f95f706312e8e0f181f501b61abc35a8ba306a22c3a5d1c1e303ea)) (q (ReplayFast.packedGroup 6 0x7c400781f500760f1412382c50bbe1c9c6698d0d291607ac3cd8225242e343c4b387ed296a0e143dd8cd119f90b1612380a7058a07ac12380a7001e07d41e280dd03e200ec27b8a1707da1c9c1128d0d1a3a260c687839508f6024c1ff87ed0eba1fe41d3855107ad0b169388d22848f07d406e803b1a8907d600780dd03ea32bca4981eb1991089600780dd1306112c68e41f5814e07d49388cb283eb2f8406e400f81ba089422c8be10e4e07ac06e822508b200fc00783950fda1eec27b8a1707da52d421380a7078a0e4467e89671a4632cca9482970709003e00780a7078a07d46ef8dcf048e0d720fac1eb01ba089422c80a7078a00fc1ca87ed0fee1d7440b878f03ea375c6dc943312d234a46ba8d37137e35820fac0dd007e08940758459072a1fdc3c781170296029c1e281f52866091c6b986af12c9091e06e822508b200fc1ca87ed102e1fe43ae81f108f60ffc223843083eb03741128459007e0e543f680e50eba07ac2c480a7078a07c41c881f51b8652f469f822f2032168c1c282db157635a432293df11ce21cc68e4225801e029c1e280dd007e07c41c882250afa485c3f6875d0ff2091c162948d1b82374c1ff94bd0b86111c1eb8d3b06da003480c83cd1ace0b841ea8d7b29da4a32162c24701ba00fc11292170fda003c6ef8e01058a26aa123c0dd007e07c411292170fee1e0c00783d1048e355c6d28cce848f52d406e803f03e2089490b87f70f0652346a88da51989089600784f7142e091c2988225291a0fb46fe4247801e037405382471c0252946b782c50fda1fac1aec3cd1c190b1607481f1001e029c1e28dcf07fe1d7407287f9297a111c6a3835d0589091e05383c503e252346e08dfd07fe0e943f6875d0ff2111c123836d1acd111e2aa85530f490e9627b8a170df2523406e8105289234641458c5486db03a405383c51b8207c43ae80e5297a0b1469d835d85b64062112c531291a374a007c00f01ba160401f846f0e360e62007c22501ba160401f846f07321fdc3d987ed0ff21d7405383c503e213dc50b8247001e25746af83ed0b0e25842ac94bd0e8634ac11885d10b4615dc31a96250d261c8ca2a8cfe801f03742c0803f08de0e643f9886d0fee1e3c3f680e5074a029c036852b0a5e14b431c8da101d20db4a78884d058e5894330835d28be07ec399800f23124fec2a28c5c848f1d7405383c5074a07c427b8a170a5e14b4160844712ba37041f68961297a34ec02f94811af609a49388d18844b14bc29682250f221d7c11485c5048e32d22acc1f10a5e14b44b093fd12be0ffc4ba424781ba160401f846f07321fcc43687ed01ca1fdc1d283810c72368407494f12c4a19842ac835d0e66091c00793fb113d1e961eb800907551d7e06e8581007e11bc1cc85df0fee1ecc06e94550ebd1e4606e8581007e11bc1cc87f310da1fdc3c787ed102e0e94053806d01d618dc8cd963d2c8a1f9c218962503f61b6c8c4422581ba160401f846f07321fdc3d98859044a177c3afc0dd07221d7ca5a83f48ebf029c9388cfc8e872ba46a8422581ba160401f846f07321fdc3c184f7142e14ac29685c5012208948d4453189ee285c70b83ed1bbd0e961d280dd007e0e543f5919f08b207ac1eace0d291a37d21d2c0a7074a14c4349927107a914c60f8852b0a621d0c5ae8b47083253cc4ec43d58fee1e3c1ea80dd007e04140538d27291a346422c898102961d7c1e68d1c8ebf14ac2978aa48e870e943fb878f07aa037401f87271a4e523435686af1a323474a198d028e4f49c405343a5814e49c41d247238b1a25f21d2c0a7079a03741ea89572c4a1a4c2c087f310da1fdc3c7852b0a5e0e9468e8d19154a52940a58a8c83e307c40f58de68e371fdc3f9878f10da0e921eaca0101b90e9606e846f007e13dc50b852b0a5a466ca65963c83e30e940f8847b1bc607c406e948d291652946f88d6519ce18e46d084a72c490e9605383c51b790e1602f8fba83e307c41c243a386861d0a1c2c52f00de31bc5dd41f1814e14bc0f8808713ea2c7c15b85b9179507c6295852f186a2a2c084c4ab1791037608480dc83c710745a140dd814e03741e68da281bb366405383c501ba263c0f881e315150de62cd855883e303744c7849b1b6a029c38d87271ae21adc34a8a9a83c703746da84f7142e363c4c794e107fe364c1f68dad0af632f4a5a8d4d0122171411480a70a5614bc0b68cdd010e00dc0f18a1f1895078e6c78a9101ba36d44a0847b07460e943d2893e81bb52340848d9f014e07c4295852f0e4e07ac6d180dd19ba0f142c48d8f03c621749ca816d13120bc43e59019100225a469a41e38212368ca468d9f014e0f146c7847b0d5e35c40f185b9292e36620f1c71b03c613dc50b94ad0d5e0de4a5d8c350a5614bc2558c13060a2d5206ec10903d6368ca76852f291a367c05383c501ba363a0f5c3cd014d04261e580a681bb11ec5dd40a78212029c64780dd18f5029e08481eb193e029c17b81f103c6060438d852b0a5e1c9c4a78109014e07ac64f82f703e2078c0c0948d1936112c54540dd8212037427b8bbd142d07ae06e80a704d204241e38c8f14020372084c0a701ba09b4500810903d63662112d4cb015907ae06e80a704da280408481eb1b6a160c11280d3197908968e391bb00aa4e7a084c3c7014e) (q (ReplayFast.packedGroup 6 0x356639087029aaf50ac8d74ce98e3e33a21d3c72f074d248e4918d0a886f10dc28f4d51871a071c0e4804311a10ed61da83b709d92ace9db8ab29a9f4c9c2654d4d8886085254ec365112e00ac0fa80fd05e92a5654a8a9709ea2a72596ca5716760bec5964ab78a0213fc55b47318e625a9c2bb4d4980de0c2c1838a6c9187185cb2844f7918600ac27b88bc9a8f0d8c0fa4aff89e62bfa6a2d6992a692d1e5288b4706122cd255dc3e709c60fea482c09f03320f9a476c905242d085e9498aba81c7085c47680e2900b3e8c7ed80971fbd1d860a583208b9352f41ff8804812f172404b83ff0ec252f269fc3650aee32bc29795e0955318e47f443a987fe46941d48422950f2aa45434d21a1b642ec7ae8da120c521ce439806f060e34822fbc5ed0bee1b0c66c4d3b85e234ec38b872522c134ee65782f09a6f32bc9884d3583da077c4898d2f879a05f265bc52f196d34ae0f68549054934a61e293832031349e9c691829a4732f41fd4d1d8a1a4c1a68cc3f507f6345e28694b29a2b01bc2578bbe9a2732bc17a48e78ada239a687c46f29353436109952c8bbb17742bb417983c207bc0bc4d09a70621725c4c26b04ca3e9221dd51f08761932368c6d10d9a24525bec55323c5298e5318b7d1711340e1328f2099ff16e41904cfd90f60c8234ec7390d3933ee39d873318e933e62c08585204a3fda67bc5890e4619a2679c21514e133be6598f9699d70f2c1fa4c138e4a1c6435b42c586c607dc1628c1299d3177446a4ce78d9a0ce25e1cf45214242a4849919f178610c2672c3f507f60f8428f4ce39ab61f3a670c26f04c6396266ec023019507c61ac81f099b332bc0fb4c9f80c6096a469c01b11a5146e25f851a8e8b1d143244c99874e096a173c2e703ed240e32a890298271b342bb48d38022234a346cc990d1a15da604ca7706062e42514ca711812129460549bd937a2824511959b1451037606e84ab0942304a2fdce3701ae03442fd4be597ca327c60e4945928a13cc27a8a2899ab049410c8558942b285420b8a2280f7034403d4cd387ea1454a594cd189b652ca667d4b30a260fea664c45908de3bea662c4f724b1330675b8ebf08ae3aea65ed0b907e932de3238102996b11bc23690fa996711942338461220532be347868b0aed265e9fb899689db1b3c0cc84ec995b175c0fb4cab9b6e43f2654cfd11e2611ac7f84ca781a23b1264fc303150d327604c80ca9937083c0e04c9783be4cea64ac0531927035cb034c91a60654ea647c9c3140a28dc2a28a3e990b321476d4c89a5265492643c38d0e8e231c3804c8581aa034474142c38b520b0a641c2430e5e14bc17585cd0aed31fe3a2870098f7096c468889703e9234e00e88d298e715f4482888889472cf42518b3898df11940a8952704ba1fdc005877711d10b7616e8bc0900b20142114c5f8b0e1acc318929898b31d549624c5581ae55023fdc20f0ff53106341836c986b1d2c6ce46f38de61c8a532cb87095e29925f4c17302c607d25ded57b11752eae3a3866a974714bc2bb4b6391a207d25aac0f500552d0e2ca8caa966327cc4d1810d136d2c36367895295d3223c8d54a9b80de2d8c52e4a9185fa01ba0f9c1e103e60382546c7170e4a18ca08cc0370f1a1e0408c4a8b85b619da542c2b1081529560ce81f4943f237c2bb4a17980a0bec5f449ab8dc61b8489f48f193fe23c45d549a985520acc5b3499b93ca0a9c506432d85220cb414a498f8b0654c24c1c15d0a9a260a4c5d1bf108126262bf85831f3110ce2aa85bd086613341f3415d81aa00e40ae897c93070354049942d12f92606446849292fb00e4a3946238c4614ba0afc5c30499026e04f809b02bd25d6308899a92cf3f0c12f900c92cb3efc12f900a92c322f4319495f855a2c324aec26304d23e824abc52f05a9254e2eb83e6929f429484586e3214d250e7f38fe50dc63f1a4a0c6cf09d924fe7f281a71d85065e070952b020602ea0c9c197032600aa499c14f04de5582495c02f238524a684981531ec5244e0ef931892170d9409e81f491e30acc59444c986261a1c26487450d6e16c42db88e506da186c49948ed842e02f40fa48e7a4de17441fa4333a7164bfc19941eb8a0a07aa459c06700c607d2452c1010c9e519a218c63708612136237884d245654920a1c495247a050c09348a381924a2a0adc4af0e7656448c3815a913f02740fa489186161a6a1dcc6bd06820ee21a4c213031e0d240e0487986c2479c324852f11d921ce58a806f05fa2c62007c00f1215019600780649003003c9af47e7801e23c23dfc00f12551e96007891286bf003c1af4791801e37522e6c00f0b99006600780188ebf003ca384743801e53d2398c00f2d411c9e0079506831b003c0c64647801e191a391c00f2d291c6e0078b308c93003cb544559801e54720afc00f02bd04ee007813a8aa7003ca8c4531801e4702297c00f0c9114b600793988a57003c9d144f7801e4e9a223c00f11650f5e007936080bb003c02e43d5801e22421d3c00f24bd0e96007920c86db003c452435d801e4632162c00f23ad091e00788a2844b003c8bc41f7801e1cc20fac00f03ed07c64c58b4e83d71cccade40dd950e127454240a7814e03745a584a516910376255964c814f294c52a849d14ad001600680050151003e05380dd0722) (ReplayFast.packedGroup 6 0xcfe56a8af7067e2b6a4e4d0ed20a23bc45bd902a920f2784483453fa58e4d7429f89c905622c224e1c9c3191e0d0450249e9956a0aac15b89e8944b2784955856724b233cc10a8a2515db0aac15b89e2944b3134a5b8a24956b28fc1548b8c94cb2bb44e18419160128f655a8b6116b6151459949e7ab4246245a449e193c20aac15b89e693c32e2c1548a3c93bf299415582b713c227944ef9589134129966cd82a914c9273e87693f31fc5241e6e68b5e83c7273c5a289cf120e078a6cbc6190825364e30f82a49b174e4c45c4abf955a0a9c55f4abd955a0aac55e425384a615da6bbc01524d52a76ab185ab09cd0f5e54e81b307ad35ce0ee81c089930d942644cb5827a57da085c4f9021500860ef8020831b083c0c6415783f6055a5dec467196921363178bbc8e7b00fc42641898e7a06225b9c73d16e523869ea88e091bf157446f48a799fa229a693c0471b1525966bb896499f71ce467d47cd84021f3249ec73b127934163d385f880fb1b2c03e4cfdab8622b21d3c243074d33be9a0967e891f07ec2474a1b806a286a387c7390e1d32ce2e2937082af04d40ab4b7981c648725b9c4a728312d3e27d94248e37083cb3c45cb8b961c6a04bc09727e61efa400c09710021efa0adc5ff02b52cde80d902f2c4a3c7a54ec12101e60f5a54dcb41169e2d4498e95b121c9298e009927894bf3f0c9f9909682b70f2c0ad893924e20a4414a834f1b25056e938815a924311745b94805900a32cc6e24805a1f643fc2368f66812f412c873901f21be025c876440188023cfc22790948f7f3eb44028fe28bbb4ad4811432d81c622b42ee415b92420e140ad8081010a0f142dc8a8d01c60a4414a832d02e6058c52f831906c221ec1a387bf1831297e456836505ea1efc1958c19153a500420680ca865b056c19684ed8eaa4a82196ca8d02b624841c28a7b052a0a441e283cd2702020404285b50b5e16e4b3280e3115a298c19688b7037e04741a68281014213b4168866b166e15da196c2911a7e0cb46138d0504fa297c2bb4a63879a0f141e5815b0522020404295b70b6a16bc07188ad1a6a4a2c531957515d1298e1488d3f065a309c682827d0aee223c0158103087a32f4a8747bf81321efa490ca8d02b6020404285b50b5e16e4b3280e3115a185c32d88b91242298c46f857715360c625b9c46319dd2a6e1668d2694c7056cb328a8d0cb624840b986170102021445c80230b5e038c4568367052209dc14d8c7b1a7d248630b8081010a22e409c8023079a16d42d785b901c622b400c89212032237c8c185771a6a03d452fc8db2685248601188970a6e0b242bb83571c29056e2dc8d73063a056c43d86110eaa46141e692051ae633f41c283cb078a16e454680e3186e47941a381dd008a125c044801b0506001c552899712422574154841914c5001e6b08967153658440038a012c25001e7e8901f21da001c82548019ac22802200c44b08ca3d1a0adcd7319fa0f2c1e6829102b61d4cb4e91850c6618441fa80a10801056e1e683cb070a16e418f923f12ce01b40718801154a265c15982a916e6298c52f815b16f120061e583c5079a2a340718497092207940ee81ed03de2004945801307ea3d641fd4d7399fa0e145468d730eaa21ecac58d970521367e12f8f232af240da6cecfd104be407a6cccb69055227ca6cbc61106ca038c14a834706de011404e88009ae733f42dc83211ae52c2e6d38b0a9b2750041fa4d7386ca0e141e585b50b5e2a3407182ef05e607940ee88010522309c473804499fb0f2c1e280e30c2e196c4518cfc92cf259c6b94cfd91a6022414a829104ee09ec00984d106ad2cde220865096172c2c59b4c25a19642d42378f54961727441568b0a95772aec1fa4b978ea63b02071c5ff01be0f2c07192e30ea646149d594fb01720fd4286950a81c716e40714a879fc609ac74d489785e2575c44b4a57950e295a196c295065a0d5a42bc02b0176215a071c0df0bfe2e5cad68c25151a0bd446182f106ca168ca9580e319f9363e1488c27050530962dc8c249b1753a4a364c25ab7230926c4ce7704d63efa6bac3c30e21309e148832b052930966138c250bfe2e5cad680df151a0bcc461838511264b2496e8d3fa4e2383a613c5ff172e0b8495983210eaa087490c834701be35d461349fd8c5e18c42d18d3e872711bc4fe839296bb0c1c1828a92950f2a1c182830b1839295e59d8b5d0612295a466d5d711993616323849497cb0a14b014a8195022f926c1d00d04ca39e26bdc0fd03e935e67398265200d2e5e5cb80de9adf51cc9a291b0972f2e5c6128d6f0b7255ca6bbc2630e5d35d6ad68c690c6525964b2872e9adf17fc80c8b972b7216e41e683cb078a2a34ad6849724e235bc5528d729adf21746b04b9781be021c6b74137826e2e5a27bc72d09ed177645485dc813b02741414cb783e654ac65b4ad7899e2b5a6b9d09714023f0a6b8c8a903ed1a3634681f68bef0d943a385f70c6535be2dc831c8a8b0d042a240e39a36038a6b5cd011c8209947cd47038e8e1c0a2f7c3650c6217bc2fc8caf0a5e0bd26b4c5b90631359e30b85a69a03097c13582691ca1259612f8d0092bb25744b24d658b6a15da6b1cea704d63fc25c4cb891cb6097c7264d61aa42259a6afce7904d63f0a6aed569151a125a6adc72326b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c4609933f015e0e1480c898d1001091e938805d0592091c4b6c5db0521091e0ad8b2d078a49c4164896d2bb656b4b3f808300fe0abc05d89151452259c1c28247203125b69388b2d0176056c3de8ae115462cb4ad6885d078a124c21ecb2b05210b26938815b165a02ec02e82c92b5a0f14b3f95db24e2056c5148a5e8593161cad692ab253257349428d4b12ce29841f68984848f2fdc29b421d848e4b7409241978522176c46b40bb81761ad40ad805d087a0d8405d87510d3e065c10e879901720f1491995ad2a56541418893d92cfe49c435786a50b6e16c41e5857116f20f9c1d286cf004e0b246d58440920f0d1ca0045718ba632b21ebc36112ae0b4459b82d4832f10f405d831102b625b455e8b8c8203029c5768a98817710f41b0805d063a0f141eb952b2b5a020c10e87992a0a02e408080bb2782487c3ab94d10fc6254c1f3950b03ee15b42b882e3282a065a05dc05d078a020c1b095ad2a560874a8281010f3202e4919815b24e2158c1e683cb15aa1ef41c280bb07ce21749ad8441024a03d428a938905e9110621b8d9d1b3e3fcc789846f07e50f5e1e2831d087a0bdc02e815b00da298c6bb9271079a0f2c3de9205270625b49cd83d7120e235c30183db0cd633ec2208cf3144a08544f3442b86a210aa4b6c43d02b60f3490288568f4b06cc3d2486f817e1e6240ec9c7164a107459143d79aee0d8402181210112084c02d83d708261c6496841018f3202e491995ad0d22126408080bb045e2072080c43902020f9c4b68d0a8c470e145bd443d86420c5c343805d02b60f142db82af1be656b403f808310de0f8e041807f2b5a54ac2d886af0d6649c4343843d01720f8c0509251122a188c1c282e125d21c844198339191e0a32437cc7d2736546c30c838500560b3417a462386ca21bc31182f4887b16c42db868700562c6458683e1122a10f486a4b2d82b637ca58cc9532a1619224f0c4db08812636a95812525ee494405c88db09d525fe5948545155d23e60ad8857976a5ab44f8841713f101761e6805c8c5b3efc84990a92af23d1229dcba7054e2db221bcb231636105c59243f3975a2efc20b8bc085f735245268b19061201ba02ecceb086e01749de87172b5a0f1424b874929f602f49028985043e59c40ad83cb15aa4e44286843f131a049410a405d87960172164c4030c5a029a070c6491931025e13b835680bb0fd40ad843701c207cc16496870b960fcc2788751043a458c1a8835324660a24a95805d070a177c93895ad078a59fcb0c8083012e0bec29d84030c5b0aac4bf453b93c2245217dcaaf16362c943168b2281c33134070815b055e49c421b83c52c320b2403f80830b6223e4057c2af0bbe56b40f98d4b10ae58d405789671ac237dc17d853b2c9d23e642688bb25ba21bc1f986031745215e3528b2d062d03860ad82af0b0e49c421b805f16be0e142d180bd0aee0384041821111f258dc1468857261e323e301835691f310dc1c280bd01c208442c3815b0b46020c5af82af0aee406402f88f90591313621b815b2b5a0b241e2967f14512e8e13c802b00fa147a596c587015e0bd435985cb17452a6e6fb82fb082e2cb247cc125100356b497488b904f232dc35985368f7f03dc09042c987960b242c983f48593056c21b83c5189a586404188f90f7a2b542b195ad07ea4aac45d859f1a96180c9c88c8f0f3202ec05c8cd105920c74400828917050b26b5393bf059203d46a6828315361efa668cd611b3a0c749df82c901ea0a0c6cf87be991f56b4190896705e655ca47cd5ad11f20fd262dca0121d931360ad92990b0e0fd247cd2ab2d4e217240ec2331a1510de1e584368b9b0a5c5c6453f8ea24eea21bc15b086e48146f94437915a056c29f85b107ea0fcc30188e3086e1abc3538d3d0c8237cc9dd91e5103a147a21bc8ad0a7e49c41e283f502b616c42e688e30c060fcca648df30ea24eec21b88f918534e6c5c6cb8b164a4c844e34b8b97160aa415b8b6c971727ec15589dc91f322b41fa88e30d2618d447c4b3797b255ea47cc8f9166e277c12f93f3014e43b247cc1e305ba23e40848d9d1b3e3c4cb128ff291f329bc47c89a28213128408449df9e1e3fa4b128fcc886f10dc0eb45cd87ea14fc456815b203237cc34387510622479c2e686b70c8a245229fd271078a35dc456815b00da2b541fa8587255622eca6492990b3e10343018b8b2706125c18e81ed1b26241c29f89df1ac12e2e56a9391115a22ec20685872532217492c82151716078c54d8fe297170b74af54b7b9b1e0bd25bacc2705ad0c061808a688b9b0d9434385cc8e634bbc3984b5f8aca42ac9824b5b86ca336252cd0c71de606947c0453f83c614fc52c4abf924e316c15b82ab2ab51a1634284db09212af6a06939a955b2afc55e82b51559094e13d825291cf15942ae88e69693132c2f58d0727592cbe37181ab2d0128a606e8a2895c31da494c896695470feca7d80b91a39037606e80a7056a2a8a502c2b7140928a654c8a29056a029a4c6cb7513192afe55f8ae094b32cbc5ad93a514b12d16ad693d1243102ee05d87989667104c39287210ca21862595c3f519a20fea580d45929c52b6e68e83fa95ab159c6144ab589363422528c45122890bee5288b2b05f62cd2157ccfd055d281615a8a0c93c3147c1f6807d10ad) (ReplayFast.packedGroup 6 0x1bc25484ad14ed254e20c8bbe927f425c73c90b1196641121b2cad906c9067600e819c8e6339dc0a88f448dab176436a450f827e1a3439887250a1e16920f7c1e103de0602494ca8d14f51e4e0ef879292435a6c43748f9988601ba306c60d0f99173e6af85cf04de357a46ec413018e3eea466c86f27063572437cd6b1a02559a400d2412c511f8e31f8f3f08ce42623e4c5530aed1efe2c592988f4b168c665419d803606744594799995e0bba25bc8dd096d1d06af092568d0b00d403a4641806a00fc717463f88c611947a646238b1216ea210c5d50bb20d72182c4210bad0bfeab183ce858b55a424b412185f61d5407188ad0b6a16bc493812110ba0b6434887cf0bd6185c162837c85f30bfc53682f914d10bfe18282ff171d174e2db85d28baf457cab4967e8ba71a9c350836d0e4601a22d4c6410dde01a2249c7cf22be124424985a92ad1173e1348e4a828f0b6412a956304ae051cb5345638c3210320b7c16f09fe2bfa1b2c36517e60d0461144e592422012222c149275a07d4272844489c30fec1fa84e112a50cfe2b1833f17de303a2e6c4d11a45158e19f8343067a2fd229dcf111f9d13ae76f90f112c63f32220ca0912b2302a11bc237088228ec20d8c448883105c20e8a1c884312f49c1440b897a59fa1f2ca77082e29ba1f1c64712290f7e5548fb286cb2b645714303999e0fd2180c18709a90b3e1d88420859307946b941bd837a06dc0fa424780de04840378b150606293211bca3f18ea1064623421d807e1f2207cc0f91af5065e58b897f1645056e123936682430c2c1804101842a253207ec9f9134612944fa40978522025c14a40cd86a60a5205cc225024d02beb0d8645010703f407c8d4705a5017623c925880b30d841b7834714a9001e1e58007015e1e6405c923300b201749388196800f0174057805914c649c40cb83cd240a0f14003808302020334090815b043a15742b685db114d08761fd83e7014e1a14493415ba40a34a40534121846e428a066c15b00ba02bc02c8a6324e204041e294c90106001c4ae9019024203347a282691e1d04861f087bd0ea22c62080c15b000e02bc02c8a6324e201741e2808307f653241e6810106c2087409083e709b60a54b498215163904860668120843b174c2eb83a50f790486787825f1e3d0406a649205078a40642d18311156a478c47b894c819b1344056cb31056e4362041c3dd2736235a02cc0af000e01742c9805905ee491404180cd24665a1c5c18907079a0e144ae89271391020e02c82f700ba164c057800702b622b45318d7707da020c1e68dfb015a09a410e90ed12522932056cfe31e1e054c49f899d14920adc520405980ba164c1e280af000e02b4066923307da016484983cd070a040202cc0af00ba1e6405c886f2cf61f8c1f68593015e48cc1c283cd019a0f14003805d020243747e68edf21da406c01c825f00b20a648238907168a2e7c552410182023b0c7ec8fe51fc63e8401d845d072a1fb43fb875d0f0625a40558fe1033e24fc3df8f0e82030104a248a010fee097c3c18ecb205a02aca0281ab1ff6241c80a40ad8b2602bc0038d77015a424c7df83cd1bf6428c0908f691e8902b6056815b015e161c16483cd240a164c1e2800721da43747e68edf203600e412f85cd00b301642cd840b2a9e160c23c90f10d5e2a92056c15b015e161c16483cd240a164c1e28007015a53249f98fd91e1e3e847f184650fd61fb43ae91cb08f20402056c15b015e161c16483cd1aee298c2c983c5000e01749cd967b07da13346d593f31d863f647878fa11fc63f9401d8465127e1fac3f687f70fe61d743c787831092472c0568509001a484a164d01906224a62157c6af042102be93880ae848f14ec15a82ab16cd087e62d8fe2815f0f3405782fb02b6001c6f995ad078a59fc10f8a29046f3f8c876821d84d22802057c3cd015e0f14003805d02b6087476b9093214e3efc851965f14021fb44ae83fb0f760e146948297273654a48218d17145108761908b2d2b5a017418b83650d4a1acc2b880af02b60abc1f183c527360f7c31140af879a001c05780bba1264fcc7df40af80ba173c0ad82af000e02bc34986af122a02ec31a8fcd1d863fa45a68fe28177056c00380af1be6087c1e2831727064fcc51490ec815f161c190929921263efc4ae8a00800f0f2c1e6800681070d8409082130f4a493a03fc6fb2625001e1e280af02b6001c4378c28800f49c41e280af240a02ec02e815b043a56b491996871706551cada879900fe020c1c289070ac61c5c1bd80b9119a125c11b83ed10ba001a11bd5ad078a02ecaa38717092e1e6405c87152d0e54ac902815b09d6236c42e8440843b02bc90288f884232b549ad40af965a07ccad6952b015e5414108874100ba08741e2939b24e20f6c1fd8291052a2fc4a00421d965a020c03f81f32b5a54ac0579505042202ec02e815b078a0abc63e88bb0e4a1c6430e8ad507be1adc1f2802b0c8a299a057cb2d00ba49c412380af12da02bc1fd82fb2b5a49c4041807f02b60abc02e891505220a5405094b3165618ec01584d10a2618fc1678d3e815f0bec2d885b72bb649c4041807f02b60abcad681f3017601742e783ed0d0624541f980af0d4e0f94322821d1e2a08dc1348a9a815f056cad683c52cfe0abc02e83ed1452)) (q (ReplayFast.packedGroup 6 0x50e0a187290929105e20b841d140d1056ab182550b4e018c20a4137899e04dc560490f88363002061c0c3121d2b5e460817a9377105c4dd491d923a0c620ddd6310896118c0dd4ab582e2326a0ddd03104c23fba0dac1bb036a07d2559ce5527e638fa554c0a3111929ce0488a1a895b127c2568a7283a34aac2d083ce839b07340e84a51995e2d5a4aac9551789114e5df8ac70a06180c5e241cd839a2944234845294a3073452890fe954f13cca48468d95662d2a24ac13f092a1c5c3464aa38f9e21720e8d14103a2440c225914695372a6c28084ff0c062b4a54dcacd0a0a180c5ed4a9999863d6a536cb0309f22bf2346c71f0e4a1a32531ca632c1929a60e4925328d9299e96d8bc094c752241be4a61978e2c7252aca0120d5293eb06951706f9292e40e81f1139d292601d8ec285ab29944e0841b15d5020e04182d488a7114c87949df959e2f7c1a08b9a82130b746fc80fd0212107453b44eb939e277c9f990f11ec6119c2754a41909a492436581f6947f376485a8be11f8d0636128813d031a497219ccb5d180a0c2c19c48cd919a1792518c55b0aca159ca368d3689df1b3c27741218b720482514cbe700dd28966608a1d99923b8477349d394f621ca488d3a12a1a15da44fc73b2a7e1fee39d86968c8300fc01a8e3085e71b0c38041c381a23a820bccc8501aa035c70f412185e60484276889f10e504862ff82f313a6227c400858d09da038c3128121093649349618013002a49d448981792306287410781c3122213c419d8641264e1fea50ec80101c6271cb328a8d10020bcc27686250c82038c6bc895f07aa4a1cb0d960a93cf09bc1318e5293a721bc17984ed01c6227c4398801138d227e53d868b0b3e341454640998132227a4b1c3fb12c60fd24c2d1a11db10bce2ff82f30ea618cc30891851a322b6c4bfc291002649324bac8a90c6524fe92c8bfc8dab0cc436a42f38b720bca320cd6b12fe261490382850afa200449f86411aae25d24d6c7810155267672e82991cc5263671c846f1d5517be74880d11dc50bce4c682f305f616bc31885870c5e038c45691e503ba17bc123498d82420bcc1239585099524be4ea89cd13b624bc4e5493f9c3a0994763454593aa26cc4ed854513950bce2ff82f290fb273499c89d48c9b27344ea932d13b50bce326833b127e0bcc071862510020fec27887fb1ad625fc4c282850afa25d48d788690fea222443e839692eb397c1328ff88ff747fc4e6464d90020bcc4ce82950b1a0a4c49f85af07861fec54680e307f60fd4050926f12ea19346a7895e8ff735e44f3464d8c9a1fea4bac7471126144c8c2950a8ff70fd42ed80a107f6038c45687fb26aa5a0c94583db00560a0c0ef851f008e23fa3fdc3f5014222b459587fb093226f444680470cd62ff24afd62113dd24fe61b834706a61d54546958b0b6a038c456863323ca077c8c1821307ea19aca008291249a005469182d1117924a62e29440919b469c1cb487d807638723fdccd307f507f60fe89ac8b9321f434b42fda12628047df42f38bfe126c09041ef855a0bf458441218b72048492295b705f60bcc1df81210ea6491cadb85af03ba2a348de8633092e18440f7825924ae006c4c682f083df1d4c2a091bd248a18941f481ef201a428c84d909d1c4617220f7c0e303de1f8e49b886e83df07bc49f83b7094e257c59c42f382422b443f18121248a491cadb81dd151a48fc17f82f28fc716d40908753172e25d48c293270fc6328456d47e38242323456882ff133a038c45688a9248a1f8c20080e316151f8e32187e316151956942857711aa361221ec647087d0ce65ae8a8283df27644cf84a713a5048609083390b46346c0c0820f03de1e4c0bf92c324363eec12d85b5257e09ec30b930d09da038c456843d1a6e14bc3a38e0e86cb0d9424e8e7301ae422a24ed15b093a28b424f8a38887b038c4568253257d0ce62dc8339024213b421e88cc867304840bf92c310de195419c83bf151a4e040f84655824213b421ec92910e50ce6090817f258621bc19c8747151a461421e4339824205fc961886f151a0ce430a843d83e210f491e4339951a21bcb3284ed0c6607c453d81ef0f2648d43fd8beb247a195450e8b2b0671287656b835713cd0d9619f8aa709520d924ceca1d1cf24034029899c943b33846c149e7a116401c7399089192a423a4e4cb2316522abc5f68b16824316e4090499da12e42c464990a2927f293c1568a4a8243048446682fb0eaa16bc546865b10f6184449f956324ae09641e795e10036263649b8d8e927f0becac58246919b16d431290b11cf2428c06b88cd211a24fc85190b1212e00d44b892171f861fdc90387831e9236a476c48cda16239e406b88cd127f0efc49b909b0b9e585c7e148cd9cf2425c4b88fc3050a24fa1dbcb3d055a2c42090c3b7024201ba31fc26904de391a1dbc5af10ba249c1db83bf126e23321dbc92710ba16d41e783b7075e0fd41fd898d10de481c31f498d828e124cb4d865b1a0e31e231fc85d08f2249c071862510de26144bf924d0afa190400983970fe221942f385e50dae16f433585cd0c7e2f0c92089f2858b4e0c162498b804622e24c2ce7b04ca403a4bfce7504ca40224b6c57f131608ea17cc2f927c9258e1ed851e893b12a424e8a3091f301bc63688f892b3) (ReplayFast.packedGroup 6 0xe7c30e8aff15ad1056040891686eb48ec1ab40a381e617fc21c81e51be60d4405141e58d5e0dea051c335078e0efc2ff80f307d6001c144828b115a37cc90283ef073e04940518311082a11141ba8e23014e0794b3f44459be64814003828b0889105692b8415052e215c22940a381e60cd42ff8439024a0fbc1e39205068e164400382890bbe229c05145cb9c460dd221cc3531be50cd62ff809c840716bc2fc40d984060362153c7330dc90a361bf864c81e7180c2ff80f2832f26a49944143938e27bc15389dc82472cdc58840f3957e048c1468aa707de222c1f58a9b1be64b1410c87170e3203cc1e0808102c6354424b840d10ae23e421c40f382460a346f992c50e321c5410c8aa7126e2afc1f7888b073e18042fa85df2446172c0798b450bdd03ce456812901e603dc07a833502862db40f881968b97455415285ca957f0f1c5534aa9967201ba553c09d1537048c14693cb1be5048e30185ff154e22b404e8df30b220fac29f895b243e1d4409283ef000e458c0ed81df0b620efc4a0840f10ae048a0b7c5ff1be5048e091816f15352a9e2dc955f1be529b614d8c9c942f0eec1e744ef87da13bc28f43b18762365a4aac775001601e24a3c955154e251c5ed43098612285a272c49b09c9031e0638fc494cb0d2c6e348df99fa237a52cc08701bd28561198b5491b322b407188d893cb119c9f44879845e31ea21dc55f08750d8e3a88878801f0d8c00743938b020e4a4f1c72519d1270e1198c82903f119440f49bb897a33ba4dac36119a905be579816f14d90dd64e889b313aa53fc4cf428d8c061804146828706ea37cc59f9205000e0dcc56085ef8bbe17bc55b437586ea0e7c59f80070c020dcc4dd8df286e70fbc619428d851a24dc1ba40a3957e028c711854506e6270c15589b513c653fc4f2495592aa2efa4ddc361042626ea37fcc2b0dfe28524ddd155017207221d9cdfb02490c261848be2871f0ecc507430b86160e3a0f2c1e503da2aa216aca6505aa107453289bb05a91bfe20e86fe8247048c52c4b3f878e0dd259bc0d701aa38921bac09d06ea48946f94375800e027430086030bbe37cc1bb83750e32077c59b828722ee2e3259bd24f14822d5a596c15302aa38d2589c031280e11bc8fe95249583256459b468b8ace1a2caf04a4b8a8e187c8bb4951810a2542453d29915aa229a520d29910dd26e610589b8918349f40bf8085118128fe5d3830914f103e607c82d08c3b0ec430e840c94470fbc04e4707853a3eea20ad15f0e0e10524a2c61922e9048e5af812291072cfc6108b6088a7114c88f8fe520a644f44418f808b972bb414641c383863bda2a1c9451445107e07b89808693150464b8542813b02740438587115a027400383c502ee37cc1b085cb134236c418a8ad524464814938816d083e0a241a4441f86f6161cae692230bbe292c5c6841f17b24ddc520827110ae2cb451f82b713bd2ad6560831895670054534d4670ace51aa520d3d70549283e061841293d30d8c1684813833213ba273c2791465105e20b8a0e8873114c89a41d183be45fa043c087000d028e4f48b1316c20ac44ed409d81be10e42fa88ad01461ad4301809d0b0e13140e88757068e4f04286831d255657349148b5a8873027490f80a303a31ad426283208147028cb38809c8147037c456809d03a22904051920527cd028e144828b0b6202742c383670b96238c26383cf0236204c09284e703b6077c1f6804d014610e2520c09d243e37ca4d7c2651c65268646a938089fb0a849f3441f853e107c150443991aa10ea04ec0df01390dce4d782ab13410a8e27e89fe813b161c15186b524462b5404e82870693229c5c6409d85461ad430192ab0b3e2b542c395cd24460f0c5b383610b9622b42ef837302e210e41a88ab506924f5c1468d93013910e6151860316ce1ad41e1849b15aa488c2ef8ab7148210e4222c453171110e6456858707da158c42b437386c20c7426593ad1a16583421c837d068e474c1b9844515663cf45344ab3915a049402680c316ae215c520c4eb2bd22aca275c26504be391a151cb6706c2172c30188ad03a2521435986a5062224549dd84eb050e0a2c92691630022004c0ee81df05460a7c5c588ad14822e54503c0a70cab388c4e344eb89d60f3a2f7c4531ac513ae5b383610b96074435786b30d4a0c442f794852776049402688ad122a1a4c2c3915f09d610ec32a8289140e2e2a32ac361051a458c13c81dd0ca913ae8af94630c6a049408484ea8bdf52149dd8125115a245431a86930bde029c1e783af03c613aa5b6c8f928c52d9e06f8df2882f105c50645ef8bde271a32ad58d0ca92d7e0d481ab1d712c2615482b716fe2c225aec0112499281e14f8a07018210ea5abc927156d17be2f78a01194e392a5a6cd031c6d2d169e788f8967b2b344db841d159d2ade5c68bd9032d1a3655b868c96732ce45914a9b9f022c4459844539536114a519c547053d288e5198a2296732c744e38b292b6213fc7574b379a2a29c2519ca3b09f228ca21fc43f04292cb64ff89f9136e3fd44f64b119de6034474e4b09856e0aa45c34affa436156466e812895db071c929809c95c7002450d4ae1897a0c8256cc1b513252b06657891c940f2a74453856709cd1ca615088a7053e1c94390854701ea2fe2267c54722ed))) (q (q (ReplayFast.packedGroup 6 0x39c402982bb1f72098401990770f8641ac29a80770eda1dbc3ae87ab297a41bc1f590872cba3b5229ac9330a6a39c24f4c07b200a24cc738805305763ee41309077077e41ac2c28c5492671f0c1e5906a8f8701ec80282bb1f7251243fb87b30e251d6e06b91c680f73b543ad807b1ce11e6e02a96ae8eb71e6c1e5875b20d51e6e1e280070b46346c1c28297079641ac02f8ed5045e0aec7dc8d6d04d241844e28173210e597c3f687bb2a52410414d81f520da021483b939b03321e6ca59906e8eb70aec5008fb88a6b035c83b448581ae5852076c83103b203b4242436b8f0246e203dc2bb1f7209ac52a853506d6421c06882bb1f7209ac03d87710efa25f41f5906e8a6b0dac84380d105763ee4135875b20d601b41e383ef210242140aa907701be418429a8c5f0a8227523adc14b05763ee42c2931d27b604340cf81251e750dae06882bb1f7209ac019857f15621ec43c080a90012471a15dc2bb05160a148438ed5208249c4738802f01a250143bc87bb0eb6281ca9442bb9daa0aec9388e70857727a483082bb050e421c068893720d615f496189331e750aee820802f01a250143bd87c320ca27a4830826f06d650e415d8a07a00a0a5c501cb5d1f7527f6adc802093d327a449b833493d34b0c9388e71210e27a48328ed5050a24dc820906b012203442fa49e99e7649c473890871daa069449b906b0afa22243fb878301a202aa4eec57d11992716043802093871c5c3aa891c937722ccb4d49a981c600824d3c5890d5a1f240674417872e222420b4965807e255e01d8ebe92a7024c8be9345266d1b1636293168e871d0c10784ca922f10348ba83c1077a3f4a0c5c11d0315222e1c6888a9207008414a47018d8a0a0a1aac3550e011bce1aa86f32cd63e7438047c98dea1bbc39187c88de7180ca3b443fab3210fa376ce9304ca4082246c48d03e91ac635893948c5f4f849a285e88bdb010c0be455b8abe156ca0d44578e8e162437685ed0c5e1bcc3e440038c6e0034001845727c60e620e8c90303a1243e0a5800683a312e41d78beb03a2104a481c3af11c71c6439284b91405230602180de9117233c63f486f8b0608e43d7886d0cbe4fbc31b907090d71c646ac484d86a630d2410c03327911c0628e81c881971ed4a4a405b80b6032a173d3770c420b9a372c71721791b56adc81248d6f0d4414a459195ba1642346cacd021a29da246c48d198918c607486308d0714bc36a81f68c7f069477246318706015497046018d5a08422fcc7190e421c02275c4eb1cad1006200886a8beb15f450d44cf80a6133a2f8cae70bd517be67c8fd48b9720848c9459195562b7a2c3c8d509311516a3f811289fb2a445c944ef806a4f1c34244cf8d0a00d4a1141fd856a2b0a0cbc1fb03f9050e0cb814285ff0e1417f44c3a406391412f8e5488a73aa41329034887341340488ee4882f00ec70c43b183ce4afa1bad38312050dce1d7856285f3105c601841d121d0bd64f48956843f30f44d341e1938e2c6c20c8b22839b2eb44a989f282774afc64f82a082131c9468582f5028a354a079caef160610644e240b182da001a051c177000d027653f8a828043180c04e80f3051222b422980b1000e020404283c5004216e42d8948511c6028c011951b0212133c9f34109982619148cb901914662132051c02b261e0d5c08e8ae8804302c40798007010a114c2c3809d051222b401095b70b663b0410d88a725560fb428c871d0c3a2bfc460402181e6161c14485ff114e4f9c079828b01620f2c1e285ff0bea161c0108007115a114c4d085df06a20d1c0518b2303e228f420e821e804303cc05880070bfe4aac04e9223115a161c2298ad507960a2c4ae837b10ae18741d883ed0042073416e40b188a6161c04e80f3051222b40f085b10212491408d8e8f03b617d4471868306ea02c2084c1e10b62114c2c3809d01e60a2445681090bea238c341843906e61c64390872d1826191417c817f246a130c91d8357041e047c08e88c5027628cc97a884c85f3271c4008e2305f217ac0534373887203cc144809d08a607842dc83730f2645dc9f34373887203cc144809d08a6078408485f50b72161c27e85b10f4a0dcc1828a06887303cc04e845303c204242fa88ad0b62238c2c3868306a252143a893b30d6e076c0ee81250c8626ec27780a70b9504260f085b108a6161c04e80f3051622b44b2886f0bea238c341810902fe48d43c994851a36130c0fa843904b5042645680f30512027422981e10b620a2c43785870b72080c2fa88e30b9e151460986450c86361c0eb81088a8b080c2e7886f0b6216e43d28373060a04221b9cd87153a0ba4ae28c0c840718fc6c441e188a6161c04e80f3051222b41b9924503c2229c9f341e1851218c43178203248e4a440ed81e106ae14bc673437388a6161c04e80f3051617fc520837306f62aa2261d157182e4c42229c09d01e60a242ef88ad09360f1c1e685450b22130c229828905162e345db88570c7e02ea2c8c8ad01e60a2404e85450b0e229c5c64545879a0f1c2c385f10b5e18c431781210f4a27f44e192bf03da34ea229cdf306a22ada222d30514624f6221cc1b9243505be3468b2281470dfc2a2409d81e602741a8816e813b161c07980a3051222b42ff809d07d60f2c1e38df306c20c5410c88a72556) (ReplayFast.packedGroup 6 0x14ce0c58645123e586ca5886f50dde07dc45f8b7c872701449268015002224dc961927107260cec0d2863f0eb6389ca848a690fee3b343bb805304ca23a21c9c051249a0054008893724e20e4c233875b1d1242ec76e85e914d2054480b80d1099d0e4e49b82850a6641a4769903f072641d2299c28500a249c449b85331d26389c330ce6307263a7a299d24d00220054534828508ce00b449b927102a20e040688533012201ca1c0cee51d9a54240298265133101ce0a884670a660b7c03983811d9914ce8268ffd0703160426742df82a20b7c039d0210dda014c14c80730eda1eec3da82730aa2525216fc581143501469619271249a005400889371d5243f477e81a5034e434c8a480d100a241fc534903508a6014c16f914d1b6e468ca1042df8dfa247a028cefd034a434c9388ea901a2069c8a4893705ee01448a686fd0d5e079407189ff0dd601ba028cefd0346069c0d28e071c1243f48d1805084930f0c87141fb88de1604a3041d981a202920a6c1511a41014623783810c7200c4074919f1a1e1fb43f9814d01ca21b4a9b93ef0cc21ccc02841a188de00fc1c0863901d214cc91c8d0f043a1b6c36c87ed0fe607ec0d080e510da538ca9b93ef02660ca433d87d90fb61f5c84881d911320b7c04685bf04911ba602a859b04ca5252028c1850dd24be49b6889516a601440ec475f877a15a20d4c75f03520694780475f9dba069c86b475ba0c60694769472581a235ba2e5c0eb0b951b2631c92ce89c30fd40508b2b09c21942342c2652c0d17a62bd85812175164e76f81a5216915564028bbd09ca11ac8a54543894e3682044c087011114ce2bd866125b248e227cc0d3005e1ddc3c18075001246e213ac6df0af617142f488630f76039431c827489eb18ac4ee437987060de2276c58d18650b1e1638f0f0062391a274c6df11050e3e16d94e2807b00f44c78d3312aa1ec21c3d16d04950d8e226963c864b1ebc43687b1007a18dc19289e885c715b41b1422b870e08aa001c5810005007e00f838e816713fc059418b8e4a0b8a09cc13903150d2e1a586c8832f08040cb44d780c629b2121c0e3115a090c39787471ae108361068533148a56e44dc443b8b02279202cc35100b107be18381ee86c715d421d423184620d8a1c7c011071d134e67e8a4a85e70e341794305897a0c12129c23104a510ae35d84f509a5105e5ac921107ba16d446a432d8a2a10aa0e2c4d7038a4ee2103c57707c20cb2059c207095602ca0b2c4ed1b620e2c022c6ab18b20d1c6d889a9290a1d549f880e30c662a348c28d672b6e01141df83cb126e0f1cafe829104e223e4a3181e1139101162da89a90eaa18cc30891bd18b20d1c276821906c205949388163008a0204274416581c613b42da89a90eaa18cc3089185237a31641a3821906c2059412092070022004caff841715761d7a0b2c2190522235c634801b02ca04fc50b44f7951a57f2274d185237a18cc2748099052113a607188ad00b613da20bd3cf142d0cfe024916a858f00cc01e8e34857f06441ed84e9128108de37f823709fe13e42a18c3b083631aa15ecebf057a164c71e82c704de3d343428f1704ca3c9c50182970b1a4a6435985a3045a105c7c98555057e3db451e8f990afa33d40688397143636343fb80931e661e0c7bd828524de0a7413b80ab1ebe222c32383a5033e06ac46586cf1f2e318c19f42c78b2638f415f8f6d147a3e642be8ebf01a20b1a342c2bf12e23db22aac2bf12ae3db220bc3c3147a3e6415f8f6d1f0a15f47b985931c7a00d444480550fda1fdc3f787f10eba1ddc40888650c56035c4ee85e7084a01dc342855104de0fec1d684f129710afe15f859301be008215fc2bf077e3dcc7c285931c7a105c49b8f16882f01544c4875a857f164c71e893704d63c5a15ec5931c7a0af47b6888d13523e6475f85931c7a034415e8f6d0afa0afc163cae32a810afe15e862513523e6475f85931c7a00bc0688f6d0f8a3ccc132826f1e4e3d342d182851ebe3afc4d48f990afa164c71e80d1005e189420b88cd14361fb43fb87f10aaa003407287830f8e219405585e706820d0c16382bf00f60a5c17082568f8b15f46ab42bd8b2638f475f80d1005e26a47cc8625126e3c5c135898915621ea43d887ad01ca1e043e282bd052e25dcabe8005015215542de8f3301160a0c1918c27058e01ea53fc055057529560aa826d104122364b88f168b270f2c1e28f730b260f347c98f851f3218ac7b6857d1d7e259406a9535119a23b45d487ed0aa217141fe80090eba3ccc59583ad08f63e322c9c88d0b263c5a446c3cb27e63db2178c1ed05e2327a3ccc88d0b0d1cb67dd8120845708aca0e471d90065352362c61b0d890d9e94c87bd0f3107ce38e81f306cd1c76396871d19010d9e1b3836127cd29060a180e326cd25ae4b581370a2a072251eca59004128ce01d94cc94630dd42214315862a37ca4a8c20f2b7222b464d93a912a248da462c3e9122d1f06adc88ad088e2312360d0f7220a116c7b5463f8c7e3daa1adc0f50f824e1217ac35b0d810b8e38b82e305e9281e5028a3693d318dca7248f386b613ec360c6c10a4a23ca4ecd5b70641267e0ef81ed02f924ce2bf8a6a8f8727644ea837f095e57f44cf453585b62a3a15dc26b238d01ee03d89e920d901ee03d90051266)) (q (ReplayFast.packedGroup 6 0x2aa065c1090d6a4934008858d0196044c7dd92990c2e224c43d94990641044e0658109008a0b7c35a860114b2270c546891d2776059459840cb82120f0c0228029249a00b400889370b1a49c40f281a9050a032c237821f204e0344089421f8d6a4a6407182df13e506a6014804502120f0c0f286b5249a004449b858d052606a4b4d82c31f764a6445184e104a50796769873d1e0906a608483c3204e011401480d1022640ec132818b94b2271a089c58108de1cf4a108265200504260228029249a00b40d481130316042410f80d103c9087e83f873d229904269619271043e1abc127810906a61bdc378891d151a2df2127c6af0b1a08b41278b271569093e35792c324e2087c2c6924d00260a4c115814d138608b49629163063a07745938d12845719ac4359347123a488442695570e01062e08992c324e2087c0228029249a00b400a858d0456062c06881e5229a14cca58891f099e23ec4358797069614c4556422ba49a044c0d49271008a00a4016858108de03440f2903508a650f2089c1a9008a00a4926802d002a3bf4766826500a611940a888e918de1db43b9854b0b021ed43c58f05049e044c16d80e92c363b4a0d4c04500524934008969b29020b6c0d48efd1da6054423280e904ba153c3c341e582a211940f280750012002c2a280a483cb1dcc3b8878b0efa0f4c08941a98b1a4b0c49b924d002200b401480452d363eec06880ab0f061fdc14b8d8d072a1fac82b8db71432190c1294045805249340168011126e4b0c2c692711c763dac75e80451e4a5a6c7dd81a904a6034405587830fee07947c89509072a0af43218a1883cb49c49618e3b1d7a0344014858d249a0044055877b0ede01147928fbb005a0f0c35a8f712532015403a865b0ec106a69268011258601147928fbb052e3af449b8f6b24e238ec79880d11b19011693892c31c76014c75e893700524934016858d01a2099405581a90ef60f0c3b7879b1ee100a69619271005238ec75e80d1008905362c6822d0d5e0792022d2c30052011449b8f6b24e238ec926802d0b1a0534792805304ca06a41e186b51ee23184aa082db0b020c7418c82bd26620e2a0d4cf6b00ee55043bb85810fee0af41ca86af0e1228620a6c58d258624dc926801100523af40a68f311ed633c4b4d948105863eec38382db1e72094c31a81a91ee20f0c7c8822904563e2c50c80ef252a1daa115c5490c8e192c3599299172a038c122849c84532cac38841a9a58600a40a68f310b1a4934008969b1f76094ca4080451e7224dc9388e3b1d7a3d740d58f951ed633c401683a100aa4e6c0d48f79012624ac50d87790b0208ac15e86431f1506a692680110e0e3eeca4085a300264b0c2c6822d161a52cc1d2851312d6196c94c414d808a09c41494045a58600a475e89371ed649c471d924d00220a1479880d1008a3632028c0d104ca1ba4a6f879a808b0a5c14c8fbb1e4900a60cf924d005a005400889370b1a49c401483c30d6a01140288285019648b4267814d1f764a6430b92bf10f6224c0f3966517c90536938814d1c4e3b3c7668eeb1d92099437487b90eea0b7c03b414d834e3ab488c90592072420c114809104ca034431840cb9d623c14882911d20b6034402a837f20760994a9e86e880a300a493884ef008a1ad41e1924d002a004449b858d045a0a4c52c82df138e0994397814d0db25a6c7dd870704a64a642d78a8d0bee228c33584e0808b014401486b5033e493400889372586163406594811f764a6430b889310f65994022828507622f92022c0e3033e06a416f804481970144065828514b20b7c0a68265138d05369409016808b194c24d82f7190e2cc402284c5137a32f423786c081970a4c028865300521ad40cf858d14b2032c0a68fa905be2cc4022814285bf034406b8ef4829b16ec45393e706c20dc42a940cb8e4259941508b8c80a324dc9388e931c4e13bc1428660805349340168011126e4b0c938805107260b0401486530196053414281fb1d260b7c0a58639233e58943f6869301ca0e3c18e42df9b423a4a0fdc0e902a245448ea878b05b61fccb4d95090702413421c80d105bd05360a684ee819707ec31f4029819600a42f441e586f61cdc3de87c88053493400886af258600b4938821f00a20e4c93884ef03520b040cf89370b1a08b414981e52d361c1c7dd929904a600a413d86250c861c8c3e48a190f9e1d5409b90c902f2285c3cf90ba89df404474441e582a207940d280d1202e42ec029846509dd07960a880e91dca3b34232805304ca1e22065c39305824b0c938821f249a004414280cb1e0a1abc08483530dee1bc41908b7d1fa64afc7dd8a8d1239032e142839305820144938924d005a004449b81a703ca3ac4882905b01a2032c1bfcfbb052e36320f2c285258649c410f924d00221abc08483530dfa1bdc378831906422df4adc8fd3257e3eec49190391d5a0344132969d06fd042635782850b1a4b0c938821f126e08b433481e5281e190c1e786eb13862ad467b816502120c72375c49315390e4e1c986eb00f63b4c3ad81a72d26420a375c051258649c410f924d005a005400889370b1a29a436c8285099e3c140658eb0899f52c41a7891e81970544882903b20b6119402980d104ca133c03a854b01961db236cc1a90a6617a686d81a51e09) (q (ReplayFast.packedGroup 6 0x212c3d986a889671b7423486990a52149c1e3856108be31dc42283cb0eba464433f42758ad628f42e382750c1612cc9f9869889670fa42a2857284eb15ac51e85c70966158413a8507078e1a62283c5070ade14942938523072211bc29984db189232c40e88c5084eb08b42b58a3d0b8e141c2b784b30ac215ec2948525000203dc2a6804709761b7c8b8857307d2136c68389e10ce2122413a860f1656283c9cd86150bf22e1452c8c71056228d2259c57b0aa61a6401d846307321fcc41c85590966182a2acc5530d32118c01d857b26360e62259c4630a4e148c2599271258619fc0a880008aa70fa42b98545126e182a2a6c0f72a45151629491a510161ecc3c185070ade00e442c93ed0a8a0002283c54d0d32154c2b9850707d219ca2a9c54d0d3214a48d288090eca5afc226854f878e15822a6c03b19bd15160cf833e86c3137c1b044b582a620e425a45418fe6069c40a45338c0e15cc34c858108de14c2234c5250a461a8c234963e8a630184401952e864b160c192452f924a2cec1548b768a5b14a4293919089df13bc3354409a5ca102220ac01100361052287d5b9115a151c13c888f03e90b9e52c9660855729645b486ff05ce2af209fc13f041e0aac2f691ea89f30f0c1e381e9079a048204dc09b11b513be10887470871139e06888a089c3145c3a483c70a81133e092800483e707cc5f440b983e602e2251c1f30f81026e0f9809a893b07cc3a1449583e6269a22bc1f308ad12360f989ba85cf07cc173448383e61a0a07cc1f301f1114e0f98ad8836b07cc0da444783e6125221ec1f3087910e60f98d5a886707cc287442583e6174a0cec1f3033910860f98420837b07cc0de442383e615c2070c1f301c10f8e0f983e2881f07cc62043d583e622ca1e9c1f310f101960f9806486bf07cc1af43b783e61c9a1d8c1f30c8d0e960f98722874707cc2ac439583e6154a1c9c1f30a5d0e3e0f9852c870f07cc223438183e60f521bfc1f307490db60f9836c86bb07cc1ae422583e608920fbc1f303ed07d60f981f486f7021c94b436183e61232198d24d126e0044396429d83e60a743f3432983c627220fdc46b03f502660f9809905050c260218c4e859f2cb45444273802609ca127c84f0faa093a155c1f3041e2d8a139c02309cd09761d08482803304f400c42538a060e8a127d309065109261678944843f56e410f422b88c6119415e421f828605945c6421d8632059418e41fd8c8651120f7c55b048107a630a939b11b900160028f4f1d6a07a41e58e3083d307a47858a3d1eba2ac451e8f5d03d23c2c2bf87b10f023d5406991b900120aea0f4c005126e3d3a002c0051c6207a41e28f5083d30e840028e3103de0e149cd81ef000a38c42d19019071a0f340fe821d118616e42fb92e71e1619ac0f4421d800a38c47aa8a3d1eba18ac0f780072032296494c83132abe131c0f18ddb05f107f62c6858903d23c2a0f7cf1b03de3c2c02087130f621fd451e92171eb907be00292711c6102861db81ef094500160028f54806b014c34240059d6a28f47ae803509ea170c7a985c51e56035c2be88890fde2044315842307fa52cc26680a10fe221942f384250e6a17043fb87830fda205c1c8892b09f251d40028b2b011e3d5c001848f086507ee23482bc83d30e446ec8be083cb56dc9ba95b92cc106a61078213062d00f62c1803c829b024c3b1409d8612027454941138afe2952084ca591205032e1c39528817b48fcadc957e814b03a408840958b461d02039c22f1152185c3458d66808b030c2074029a4e2493449b8011002a00b40148045012a3a4c77280bd050a413421c80d1014a1de43da80cb220a04248348a69204201cc374824921f9042649b80950196441477292711d2602f4068924d005a00a41428439014a1dfc3c5877901ca011400880e929c607ec08882db21fa052c35a831c819724dc05e969307f502f649b80951dca49c474980292586163405e81c901961abc0688aaf136e1bb407192988197440485d91050e0a1b8456940bd812a24dc0f49271005202f40a680e30d5e3b9474980d1136e1bcc33540bd812a24dc77292711d260114014924d00224b0c88280d103524084b4d948105b641a4a7189ad0f95025693880cb1c4e0114014924d005a00442c68095050a398c04880bd0d5e04249f08a330ef215343dd8273052e3eec4ce40bda4e2032c7138095050a398c048804500523ac42c0846f1465025693880cb1c4e011401492c3012a3ac42378113043a2abc0fe81e501c602f456782ab157107f610f89b701c6072c0fe8ace843f0aa415b8ab923062b3a10ecc9127ae08746f98b8d26764eea10ec6ab2306050a089c04500524934016801124e25a6ca4082db0d9239ba04ac293019649c47138ca5008a00a492680152586163435780950226087c10e86ab05921024190421f8d5e0a4c92680130b1a4a640a6822a843b038c0f2c9b701aa3a7a089c5332962247c0e48112812b1abc0848094822709dc198834b0e062ab204ac0950de62b1a084c4590cda190c75140cb8b1a042435a80cb272a49340088015019629a408486b507860114014802d022506a60688265155e32444e3411382261604237919f0fda1fdc10e87b50f1e003408a8a3302963b34775831d04ca2a2a089d0271e0a40ec06882652862) (ReplayFast.packedGroup 6 0x134a02cc51d0ea20c44b4d801d07ae495c5ec9485277616c42eb86af0d4a16dc1bb850b000e476c07e805910ae0a3a02cd69b1326007400d8c9f2a9a22b4003836f00b21234367865109be02b44a68c3f04d638e2147c28f1d0e09c44ef82b713da26dc4fc8bed13fd03f6a428df9056e03f228ed485000e0ddc3a89547248a16e442b820286ef0ddc2dc845194b22e321bbc75127764b0c2dc8937290a001c8e7852106ee1ad43578007015a0af428e894d256a08ac1328e3886ef47941bb81df08a114865ec9485000e473c9268011258616e449b969b0622479c1be88eb14ce38dc1378bfc8a3b26bc78e43c9879238ac12f8e2c8a17521400391e100410dae069857f2a66471c3d8800906d5027620c809c8a1344ec36f913c8a0f16e417b8d0d05f5116e897913908b63dfa272c1bf144913061e38120897704d4ace44b58c2a4da2259c3ab07fe0fac84e44b18c56428a24ac52f13362752234c0472d221bcc094446184d24f4a22bc0cf0b121d1c22b8974888b010c38c8717000e29ec988805f088a117e07a88b888bb021445c4451850a0a7a227d5ed1499112e4c28ed9216242bc597908c886b3c4c2378ff287f30a54148834d037e0fe2217d1d10a3d10b6827904908b63cb2211c21b1215100e2c0964887db1994331861f0e890f4eb068908879309ac1328f06876b09dc9f3412b8df604ac37e894a82571bf432282330b2a0d3c16b82d30256008c33683b507ed0f061ee8562877b1d3433643a7874e09621dac6f70de219244648b188737126c551439581c622b445441a1852e100c30f400180020682076c00101d90d7600087a085e3000442f427580021e8a0fdc0011131074e000886083a3285444b41cf85f64c4443941ab85360f4a07dc4e5100a15540fd8f8e81df185c34585a7024101fe39f91cd0a7101a61789177012901862c483a50aed009e0198261047500060e8807f0b8e15f403080270002181c01d8275242e14843f68573102e01a4338845f035501a630381d100fe171c2be85210ae603bc13a80270002018411991590c8a1a1c35384230d4e01a42d4839511c903be13a80ef0ce219149ad40ef8c0e01fc2e3806104ea07442be80fb01ce03bc2b78cc7077903ee0e880fb27e6182a0d5cca30add03ee303807f0b8e09d40e8803b0a4a149c2cb866d0c6a190c2b784350eca1fcc90b407f84ea01846a0852700fe15bc29281ab04ea0184a28867101de10bc40c88370a461a4c07d84b10ac101fe013806100fe0e3413a86f90b1e000432193eb258213741ae41ab80c209d40e8844b0ac2350407dc6ad04e901fe13a86f90002194c38681d3039e1c2c2938523067618ec03f922d037e13042638c6715f64b7c625406183a209d4292852700c2171c07d81ab09761bec145807f0c1615bc9da87ed102e10b431a944e835703ec03085c70ce60744303803b0a4a148c0d58509109621243c187f329b24ed430782870c1503ee03085c70ce6074413a84510ade190ca04867303a211442b7845d0ac2009c00082750c8634c42b480610b8e181c25d81ab073603ec305439b8c065a4207dc1d10c0e14a42938585289224d43f68009199901860e883911799009e30381d10076149429180610b8e009c339846b0a820e6a013c275076a15bc30381d100c2171c2be86430076162401384650ac21ab496086d70dde1bd437e8395071a12ec2bb81a50c5e254c30785db0ae5009e13a8589076a15bc30381d100c2171c2be86430a5214942988573198e505401380fb23e60f7430c88d50aee12542d0849680c309d41da856f0c86074430385270a460f041f694170ae61a4c35686af00c21584333880908ca12d21e0c60703a200ec29285230ce611ac0d38509109252ba1dec5210ae50ed630381d108b25ae440d8765100e211c3f992390b8e149429180610ae60fb4b5d867286bb22ec1ae41d9805e07620e8c4b30c0e1a6400083bd078219cc0d382750b2a14a429285270a460e7c0e88aeb11de2bf457d83db076a2f720e8c67304ea165429485272cfa1384960856f08aa2b940e88af087830004294852307822ecc1f482750b2a0f2497983af017e10344c888ad0c8618621e4c3e9018e18741cf82750b2a000429285270a46312c62e8afb12f6204c08686431542186446243c184ea1494293850d07820744624967315f215bc086844f153e13142b043c18a5214945d843bd833e00041e08561077a19cc1e4867f08c221143ae852d0ebd118613a85250a46142c28486d708aa11a21dec27507d2145428e83bd1686146429485250a4e148c61d899118b90f0600082750936118433983c10cfe20d42b7851d16850f0613a85290a4a149c29183c12ce2145428e8c3b18ba2d0c515446188c20f2c33f4461893613c4a89800108c2148c03681510e362a5a259c60709660efc34c44b38ad21a640248525078e0f2c2b0867f0a5a1ffc3fe87651092201c030857307d219cc259819f067e313c2b786710892514a259c2750a4a148c284850b08921b5c234cb430add117e31e80ef222d09d63038a3d0ad6171c13a86730dba11a434c84b308be153a259c56b147a171c13a86730dba11a434c84b30c16166411685290a4a31dc4248867113a183c14284bb0e0a06ac6178c53057e2bda259c5070ac21b74234869909661d7a283c45f18ee))))) (q (q (q (ReplayFast.packedGroup 6 0xb5417c81e3056628dcacd84c9110502e61c88967006a49c473c403580da01dc52f8035147a42c201ac5df1db200bc036898501b6426c05c909701e2411401a90a3201a18ac47683fd045103c62be8a72817302e406dc06d130a177c76c80f1208a0a1484684b10896036c85183a92369036e02a806d130a177c76c802f1afa425c06d857d0f6e22244ee808b011e02340a587ed0fee15442de8a590eba1e0c1d583ad01560ff409a8adb032e06941ae40f180da261476c809100ee036e76c85f5212d01de85189371cf20efc84d80551f8600cc2e780d7090a01dc2a5857f0eda42c43ae84b281730efc84d40af80123eea039c0672d3605040a48d43015e036c03980b90a921efc56a893f14b22f0453889f3163a2eecaca806e81b7019c2a485a301c63eec12d80090292132c3a98021237902be2dc80670b46096c17491e71a8607b40ee8df3000e036a039c1ed03ba01cc17480ae80e7019c2d1825900e60f2c6a180670a92168c12d83c701fa188c8f3954b1be501ce033807302925a6a039c0672d3605040e594290a9207741748589017203c435684010e32479403982e681e30ba42a48073253102e62d180671f76350c2a480b901fa0f0c07894a304b617fc56883f51afe2d241fd40b98a92019c6a180f12946168c12d82e902920dec0f681dd045e02e4016804701b6085c1b391e71be5085e2af857904b60b6c92d823d1f7a3f047d78217072d08f611e93f30f5241744c390948173350c0f681dd0171074e5988c65057243620e5c5a3045e109427741a1834245da0d5c1b3037207d20c9c3db16b10606ad184ce82bb00dc0188e1e82731b7486340ff85b6052c18f400f8c2e001c469845d000e059400485b901c622b42da85af001e26fc0ae8a1e801f26a407196650c2e224c8de8015000e00240b985af00464d5c938816511a605b469585b9115a270c09c80ff001e0d5c0d5829082730054081813903260d5a0aec2cd0631002607e8fa70eaa1c5c30b80090396168c0c0939302ba4c420c0cfa70eaa00242dc88728013002407e8fa70e8e1d543a987170b72185c071818103a61e4c91a9183261a12348af820f27020d5c1b241d39f4e002407e87530e2e16e41e2938111f1060607e8fa70e2e185c9c9931114f6168c0aec15d0302267c95f827904f6021430b939301c622b429b8d648303010c22f415d8c2e4e4c07188ad01fa00647d3871726221d1c3aa89a90f2605fc9868d271c1d002607e8fa70e8e1d543a987150e2e16e430b80e3115a05743b490a303a606049c9931100322bd4859800902fe39e496180d70b9e1932004c3cb24e2021484b8fc3117255e407a800883a70a943c983cb24e2259a0c0c5a31a361e948af901904f609dc0bf8181079e15dc9c2820f0cd60cfc328415d81fa3e9c3aa871702ba072e2dc89d282bb185c0ae88d301fa3e9c38b80e3115a4064988801903960c244cf41cb8c2e057446980e3115a03f480c80191f4e1c5c988927107961d1c3aa930d088a04dc1be8357000a43347e490b708b22f820cec9d51366276c4e5824f0f99057607e8fa70e8e1d544d486170f26460c2d18d1b0302083c0ae8793261a383a0aed2c302fd03f607e80071f4e1d5438b89a90b720a5c07186251c46588c73c8ed92162428c90a904504f205740ce83bf21360ea484e83e908960a142e7836b1f85067685189a9216239e43b486250242425c1fa85a318e60f3c93783fd00d60b8c1dd415d8b72038c7d3875501fa001c7119623052e3b644d490b11cf2428c90a90450c4a00441cf8121212e5a6c63983cf02ba0ff41dd40fd9f4e1d543a987170b72185c07180fd077e0e7c0ce801b1315067600388ad2b82067207ec007024203f42dc8fa70ea60f3c8af875501c605740cec99705f620020aec27719c503f67d380070242168c1e780e30e2a26a445686eb1b0e16d432782072c1903b60ce825a81ab5214003405181a200d201dcf451d6600ec7178009039500ee01d8f09001224dc79f403b80123cfc135803b0afe3d2c1f58f4313060ffc1df8f40807709ac0048f3f02ba3d0c1f5836b1e9500260048a3d1e9500263158eb3001238bc069803b072203f478480511e82035479482871e9623b401a83fd1e322cac6ba40d59b220a5c14c95631e3101461c880091c5e03f478480d51e9603b40048e2f072203f47848d9100a20a5c5018f1881db0a1c79440d5801238bc02a80d300760e442ef857d242e13d43db83fb1a8a1fb43f8855109e21d744328d392972179a004c03b0722335c4e28f4b0afa03543e28f292a6a27746a288ed17521fb43fb87f10aa2155c2df85c107fa0024046875d0f0621941e28b2b0156179c7a08f4704021cd41d6847d03a611fc23d80ec83970f2c79f40fd92e23cfa013c57f004d01fe086850100fd02fe25495d8815b064c00740598ea203f48f281df248a4abc05f80ad00b230c4010841322ba0efc6e440fd80b21d44188893b157a0c4492b80bf06fe1ad405688ad00b25214003875127761a7c2db85b100421b9c46786cf01fa518c58482a318c62e2207ec6b5126e318c1fd40bf815a016430a8621171502b602c9485000e02fc0e5405994b2147435a85b9240a52143a893bb024a0164a42800706ee1d449dd80ad079101662db88ad0a3a0c44b4d92570022007402c891504f6) (ReplayFast.packedGroup 6 0xa2c1308597144205243368a312c36467413e8744851719141b38597144236fc527866d1462586c3799563197e290a130c3911d4e32a4a80826d04c200644529032850f076401f878f0222039c143828b06c90d9ea2a93371d890d96a1483c506e90a2e1b2828783b24f7c3c7811508b211943d99455079a3faa0ecc78f022a1ecc082839103b20a2c14394550a750a1e1b2828685171ecc3c7811503b200fc088800b08de1ddca2a8e4f2aa601d2143c46508de51547f941d9807e1e3c088800d022a1e0c082828703b20e4410a83c514610766232846f1d56076477f4287807e1e3c088800d022a1164237878307220f341438ea503b22872143c3cd007e1e3c088800d022a0cdc3c1846f06ce4cdc78282870516298a1b3d60d099a4cdc7148f031a0e3bb438e83d886cb110c24584892bfa001a1aec51325810cde235811482bf44fc77b8fe902be448a183cc57060e2d2a19acb41060e30b2197ca2714120c1c4e8431f8d021942187c017051b313c01094a085071b0c3a591d884ff16e427c91850eaa0c820edd56303d105d64d4831f052a05d4926858d1406004c00a89a9052616e407188ad151a076c0b28319123a093c061827f1969093e2b682cb0505076eb32829306420c743aa916310f6076c3088c19072a0b2cb054175865216e418780e32b4e26a40bd91bd265e0cbc961924d126e0c84009829304f60cd41e1824f11461344190833502ea126c18c82f7026e05e4ab789bd051a2a6465e8abb03c62d3219ac409026e05e46ec89f2865f26a414a4329932a0c3e2fe82950bfa0c3c643431fa43e2762187c293249a004c008874701c622b42c486af151a5994449893908ae0e041d38c190c8a555c55a417d810a0204adc88ad111e236c0be4309ac0227e217cce2b08de393a177c85d003107be0f7801115650b2616d915e849309246cb427da4ca16920eecc0900dd06ce91a87930845063e1df94d682f70f340074135a47e0c7c00c411f8f7a2942083c023083d03e6adc88ad0829020e1a8811f01064f7c09a8106810737ec08f8937061e020c010820f06a24a2499e920b2cde56e445681c927ae1454965895101f212fc24e87bd0b1a0f0c59984d0823f0d44084411d8a5603e2083c021041e0b240bd40838042083c1a8933d0106288c6fd408386a20722010c083258656e4010829081074b0c08e811f041e020c28781b30211020e083818f0512020ca0083f6831f083c083818f038f4b0c14a418f8ba22bb2083d5b900424b0c43b4083a586063c041834d041e071c0ee82948107020c6fd827c81070d340c7811d023e083c2a38337020e242c366808284fb56e4010834d0526063c08e811f041e56e4456827d116e0e1c25183d509824f9a176ca5927e9033648c80cc85d3128425d4227844e0de2171c68905c50b960958af485ab163494c42bf8be61b1200fc01d003d08a60718228855722b4adc88d8840f1e9c103429b807e10ea12ac515057d04ee30b813a831b08bc0c6409d934a027454041f78f264a2a0ddc5830afe44fa06fc4fd174d03362638124808f17542ec837e802f012406f833501be033400b8311008e010c02481bb07f247a49be8df283c70b9414d81f48377037c06680170626049200bc1bb01be0334023801711820084148827b03c60c8408f80971be6185c3a388c70b6a2d6a0f1c04701be230401080cd061e1adc09241bb837623045c641bb81be011c00a80130022038c0108903052206ec19781e3151a0a440fb85d50c26235c12c891c83c7004c00a804701be038c01081bb1f96270a0ddcb750ada363a06fca3d019a011c02180490026004414a829103c60fec47381bb01be196c31d8047019a00540d8948515aa2dd206fc047052200440098049008603340f188e703760a541fd81bf01be025c49c8df283c7011c06680150ace1a3c5ba85a305dd06ee12c88d71b1e0484176954b27cd03360f180110092010c02382e9019a06ec16a8295068e0a441388c31124249146fd81252b72087c9bb832883c700440248043008e0ba406681bb05aa0a441388295068e30c449092451bf609548e789c9157a078a0ddc9fd05d20ecc066c049066a0ba40238295068e0a4400980cd11ae0cbc60c85650aba0dfc10e85ba819b0ba402386b7024a0044b4d9377008e0a4413d829705d20a541b88347019a1adc46080430092004c0b2817107160be438f8271240a17341949463098613ac0dd82aa85f30ba40b880112d364ddc023829104f6033402180490026481450b85cd2bcd0ba61748a3d1be6011c02180490daa47a41fc42e9808601240088d6905ab5a6c09042cf87f62d241fa40c38b5e359204fccab1b6e3dac23391048083027c02080391dbd027e5248fcc808b586445680448057030c015809f22e90a8e2868856851f4f3404fc09f03e9093e25f8ae0847b003c1c242298c2e1854ad540cf8d5a033a10bc5670abe096468941dd87de0cd20e5d26300de065e189800682931914095866e8283095c32d831881ef03dc3218468826b1bcca4c40fd8256247a078ca89059e1cc206dc9b713fe27b4b5183b8817308340128ade806b19acb5182bc803300d473c80190796425a00cc0351cf200644e290b0803300d473c8087115a428c31580b920320e1400385a300be00640048085078a34949cd94851aaa)) (q (ReplayFast.packedGroup 6 0x9ac51e90ef0afe00cc11d87af0fa61ec43ba83c321da055415d8cdb0572406c164830c8163006c1e18a59016203e4143894c8163006c1e28e8d078643b47b1815114b2424c0bf826f24963b7a048c01b078643b451e90ef078a3a34008804f00d6406c13280911ec623a43b787ab004e49347e64091809e006c1e190ed147a43bc1e28e8d012243c407c8f9d2126044c7e6409180360f14746806b20360994008804f147a43bc2bd924d1f9a02448e340a1802e2852036c06d05ee006c52c83c52ac604845c6406da12628f407c818300da3f3400d83c52ac63a3480d91bb0123034476f406d80360f1474692c30786558c7b190ed2036087c0a882651499010648383f48037010452c8b8d0082296400d80f9012202840368e8d01620a1c585406d80da0f3a050c09102ca001c1e7409180361ad410e90dd00360f3474680550d6a28f4877804105b605d40488a03050a406c76f904704ca0a6406540918122006c35a80f9147a21ecb0f86ab02ca0f347468fcd04d60292048c04102b5006e00d83cd2126010400d83852036098c51e8a8d000e29ec0b28a5921da4e045cb84950b7202843e1401b879e04840208fbb003628f45468095012215742c68d8e812328f40308183024201047dd801b00222a3404a92570b46424c746826f21ba015431290ef14b222b412785770b7a17940488868849f28f48778041049e411c92685c5286e3f32048c77504d10106020809124e23a32048d0dd00aa010415f838314b24934961827d002200b476f8f6321e203444e388ab04ca406c0f7969b20ce067407487cb0ece1e040489047050a164c05542bf94b2424c76f82bf1d1a09bc181c0d1138d0afe938804084d3504476f419d85b60b84a71906680833f349cd8a591dbe01040ce8a3d07f60fd414894b309c60afc135825f1d1a406c26b8268857f28f4877939b052e437452c965d0f521ec43da87752906406c26b90dd04d2507c746426983e6001a0cecfcd212609a476f90dd033a3a3402a80d1238e15fc51e90ee833b06747e6909304d201bc9cd8007147a0fec1fa82911a2e2cac1e694d706b243b20ced39b033a28f41fd83f505220c0ca598515012d06768498edf1bf62f646189245290a3f341348a5901aa29347468a3d02aa03440ce42bb84d6471415d815500aa43b41e190dc855f1eec072952929c640f2155c22b1e1a119c7eb428b97364e5c5e9428791ee033c87884671ec5056e0ad80e30285099eaaf82618ea2486451e8293071a011c1388a3d04ce222c2dc86b5050e085c3a8828b042a0f8c5c6853f17b2188490f8260851716e44a6428792b61d4496a426781f2557a130c85700b2272210bca3d126e0a52108c85707864e6a052c125014907e620282a083bb03e403081210012025207ec32f04ce098207cc6af04221abc07c80fd02e903e6357866b03ba03e4010874702ca1abc18c813d2b7222b421c8b2726b6486c14340f98b1207740b286af063204f4adc88ad118e1d1c194833b2b6e16bc17b80610ca610e4593935b0c2e344c21986430de6085c98280f9246e3cdc0fc828b174a2c2c03792a90b225752145c06f17021f9444088f90d3509f615781dd0d5e09f418c813d27ba0044adc88ad0cd61d1cb4f856d0c8a0e94143c617042d09f60ee86af02ca08420eec1dd0d5e05d4157426d877e39fa121c56d07ba0dca0eec6af03ba0d4c33541dd8d5e0c82077d5712ada10740ee40618c0228f42d783c7079a090c45686ad04da15b4322827d01de2eac030427d878e0fec356969302e909b62c483950779099e2208419060d098619a8bfa80d32a340344243a88e4af41e195b90d5a16243368b27099615d432195ad0b0d08ce1368a00845b239c148422194b237ca0ecc68724ad04ae2d18d1b0a0e01ca08ac02124b9044602c82e681af23d4010833e819f08ac47b40a59452113c15e407b80b20c5a01ac6d7006901e631395d080eb08848f2400d80421c6a005c03f0f1e1ecc08a80a508de1194006807b001601d4a2a93df1f6901d61e6800b8f1e045401f80a5001a044400584590eee01e4734807501ae41c203cc7770f6600fc3c780a5066e045423284590222002c073800d08de01ec0958643285201e40ec848b0c02033c31283810556030a0ecce6b14ea3ed203cce0509ba331ca148643007e08b42cb81d900f2190c2d185770466175c35785ea8467190c9608243057e1a4492b40799cd63ffc9ad86af0032099c03c41d99c0a50a425e859706b904ae01f907d1cda41e432194291c0a122c03c812b1f6e5114137905e825726c48008287019d003601f878f0222039c08a8459066e1f7c0ec800d046609f413086d702560a2c86794b106460d12145c6452852381424582878d8e1ab4121c58904864a62130c645019d08ce00681d90c8a08cc01f878f0222039c1308597144219b4b0d82410dde1bcc1af83ed0022290cb208cbe84c300340ec8645007e1e3c08880e704c250a4702848b09ba09f430080cf0b12090a13ec1d9050e00341c8827c84c3003414381d9007e1e3c08880e70016045422c87b30eee586c1c8826104fb18042c486b10241098617094551c923f041378078801b00fc3c78111001a045422c84650f06098499b8ef884c30a1c0ec8645046600fc3c7811101ce003408a8465066e1ecc3c181051c0a) (q (ReplayFast.packedGroup 6 0xf40038e20807b00f4761815100ab4b0c75c403d8062118c98e40319dbe033477880551d7200c40a880ca8063034476180cd1de2015475c80311dee119c0298edf079600f471040d1926e3b7a018cedf126e3b7c02a8eb90062033477880531d8603e476b84610f621dd41e58e2119da45ba02ac049147a0a547ce8ef700aa3b7c0298a3d1dea15ec0668ef125863b0c11c87af10da0d8c06b8eee819b0f1c76f40318062032e1e58e2081631af40f540ad933e04fa051cb4b168210644e840338066014c5944087ab7216e418a405f802e074201dc03b016209ac0568e951c66119c748403b8076028c07d8087019608ac1e2964b20320e1411e819700be0b0c06640cb878a177411e8087042a03ec06592b500be0b0c80c8385032e033656a939b050e0a8c21f40cba04643fc02f85a3058640640e582c5032e23e42568ad50a1a3e7a01dc25f007502b6115898c807700ec05880a304ca02b201dc7d1007502c615584351fa102b617c8e44814f0d5c09b800481171a345df40478d66011c1f1406d814e102c49340678a8e23440fa405580360f1c019c06d0036012451e808b00ce03e4036801b00a6012451e808b00aa1b8c89a80671f3a253c371894300660f2c74e40338afe08e43d887750dc605540199413077e443202aca3d0116019c36b83cb1d064314056967d0162253c0aa80cb128615fc52a8055077e42fa065d0c7218a5a4407b90c302de112401086d3152902c607c8066815b28f40458db300cf019c09c90ca8117432489b80670b2a44ec36b80d70cd619bc898967d08922efc4a385030da62b1a036c04900360fbc0e3406793561422024c01b00a601b4024806700c606ac90d4049815a0f1c9618fe307963a6c019804901f2520406b969b227241cc29a912e809302b41e392c31fc60f2c74d80330b160124b4d8fbb015e28f43438297226e07442bf808b04f208ec82887a90b8a1442057c5a3015e16ea056c0b1015a126c06b83bf2a2902b6058858b015a1a4c24d9299172e0d62058c3bf045e012424d8127024a02c406540ad815a0334010921b00de0c4cb4d40cd809202b406b849b045e0494a05812701620e3c06580cd07360d4418d40cd8b56384c8fc82588197126c08380a6816306fca8940ad947a01bc0568595029208bc96185a30d4210944198094815b126c0248c13267e168c1df8305015a00740338063035604a2056c0e12d361c5c3a780a70042313c988406d80a6006c013c027079601b4961814b016202b41e383cb0f2656e401080d700920e8c4da83bf29ae086c58781f0815b0f1c056902a81630a2403540ad878e3f8c74d8933226d01b61e383cb00da296432a406da58618ec06b8a59115a01ac144806d078e035c5c68a8d077e16e4b4e8491154901b61e38049069209cc1df8981014d01ae51e8290804f0f2c07c8049249a28f406b83c700da1a4c2dc83bf164a075c0358027015a02c407a8b74815b3f8474c9029221206ec0198a47015902c658f847b1fb2443c226886e815b166c5428a7e804f3f8c815910b22723a6c89b912f0376009c31b87a90f5e089c43685e10cb901ae1e3806d01ae0efc0eb86930b1601ac07c8049249a15d418786510da2233c36580ad01623f8c89c912f10de2c7c2148b2081630f1c06b81d7019a029a056c02112e501b62c5806b01f228f406b83c7009229640369665015a0c3c32840ad8092162c1e38a5900da28f41ca8633061e270a036c06b01f25734036834706a60d449028b8d0e52024613889c880db0c6448e93e701ea362a035ca3d0b3e1a9454685ba80a7006c029893707960244275806b01ae03e42c58a3d009208bc2d1854900da1efc0a082e1117a3204b3285f706e20c84010816906ae486c056406d80d61acc1e380d7092615242d1822f01f2162c1e58937147a012454380b100da258406581b90249032e02c811b01ba0442058c0592b722c3a048c217003501b607a82e1299e22c40d4811c80d70f2c49b820280a7006c49b806b003601b410184eb058e28f407c83c7150e0244029826b1c6a3a8442c84670f521ec419280e50f1a3a6417385b9114a399c07494e301fe045a048c65b00b21efa029c203058e13ac1e38a871e1e391c07c8fe902a2014c23383190b720442029c2db05c2014a036c3cb003501ae00d893700d60f2c135820309d638d407c92571d420b6c17088591602399a035cf0f0796080c2758e47058e03e41e392571fd22a1c16d82e102a2014e8ea8fb28037006c03683c5147a0f0c8768053151a16e456880091272196c03592c30642102447c8d23247901ae00d83c300da014c00480f921e224e42dc83c51d1a3f341358a2880a7006c1e190ed147a0f14746806d052e168404884ed0c463f348788183006609ac11d806f0f521a543da909300d6406c0298a6b0496052c608406b80360f0c87685a10122188c87883c51d1a13b47e6826b00de1a548498a3d030600cc11d87a901ca01b4035915f23ee0b6c0ce90671ec6516c00b80e7106622e2048ca3d21de01b400d85a114b222b42db8091157a4ddc5db8621019609ec14e8285081e08c487884e92169024600d83c300da29644568091077602c400b80d12586032a068c27311be0b8c48a40cb8d263f3400d83c51d1a09ac59280cb212629648af83111be5032e00d83c51d1a) (ReplayFast.packedGroup 6 0x6fe02989048377296422041b994b225320d4ca5910ad069e52c881c83472964502419d80a60f8a0ccc05313c5065e52c8b0a831b29646cc417994b20b720b7ca59132d05b6029894082bf29644de415d94b223c20aaca59166105460298914804b2964012414f80a61b3a0a4c0530331050e02988ce82832964b11413f80a6186209cc05306d904de52c88ae824f2964455412394b2088a08eca5913e5046e52c89ec823329644ff411794b227ba089ca5913d5044652c89f4820f29644fc40ff94b2268a07dca59136503de52c89cc81e329644e540e994b228e2072ca591459038e52c8a2e81c329644f840d194b227ea066ca5913a9032e52c89b6815b29644ed40a794b2270204cca591415025652c8a0c811f2964508408d94b228ea02aca5913ed014e52c88ac80a3195c247403987ca29e2002c4cb05dd000e19c8b468003014c2ef80511c86000c7328c8b00720bdc07c92c31d1624dc1498e1f000a15ec73e8271000100e60018e7300722a3461b85b9039d00e60288e43000602347398b2513ce0b5401c869300a2390c9618293053a0152046ce830c56014a02ac005000639940288e431d1654e404c403983b20252001c0511c864b0c51e80511c861634741838d1d12029c73e864100060184322862b13ba0f3c2de85a10aed000e0538e7d0c823a2c002846f1d123a0c8cf80ad07a21fdc3c1805509e2322c70f81790c562e740559441011e02340d185c1019609d44218871000600e474240cb9d123a2c0028e83014e39f48cf87f110ca0154320846f0fda02b431585e70db651042e085bf1c3e05e45ce808f07a2205c2788c8b00723a14218882d0902136441e81fa815b3a247418e7d110e3a02053c0551d1200147418e1f02ba05e41f48e81231e0ffc136405580a2390c02a8099926e39f202ac39107f5014651e805080a728f47444051846a0a52025c6570cf2127ca2e4049894249ca020c427060100f6a1794728073341c1fa402d800e00b401e85b9007100f6003820f004204f4697402d800e00b407188ad007a0f3400c85b911f100fe6038a130832307a01ec4bf00420204056403982ca21ca018c747123500b6adb8006804f002417f4015947a005414a8a3d0c4a00540168031007a009c01f8fe71fca391c7f49173108221a43c087f50806139c01c403f804e00f40188a3d27e606ec02995330f621e0401f8039034e02ac0e1846d023100fe9f98053007a00b40718123138d00e600a8a3d00360f2c02482c700a600b43128f811e1e3e0c4b682bc805b00b401f8a3d0c4a00c401393f3007206ec00d8053009208ec7c187ad10ca46c41f48f74805b00fc00a8a3d01c63c3c0248391005a01ac0208142807f00f451e8031002a009c01f8e9f1fce44fc9f9885900361ec41f4878122420b7c4be403f802a386c0138031147a038c312803f0036014c1f4815f009609342e183031d2d012e2bd80151c3600c43128e470e4a3f7201fc027002a00b451e80e30c4a0e449f983f51fd211bc4948fab120e050a01ec03d07964fcc00d403d8796006c51e8027030616e400a862500623f9c7f4965f0fe221948d791ad1f8e00f401f83cd1fc500fe6968fbe807b00547d583cb147a009c7f48fe71a22006c0c1802d00620bdc003816d02e6058c78780011f660cac4738098805b005430b8a3d0cb6038c2dc802d07220f1c1e583bf00a62b4414a8009151a34ac19d82f7092e07c4711887c805b28f40168747237900b630b8a3d0cb65994546829107f6091413c8295007a0f0c0048d2b005a03240de842e805b08b4016403d947a08b414882790cb64e6c016c4d1012d005600a9271006216e401e8a03147a00a4926802d126e006c31289dd0b8a05d41428ffb00a2398201ec01524e20cc200aca3d1afe185c14b80270c4a00c465d8011002a00b400b804b003600f401f802902ea08744ee965f050a0b6c2e287ed05423cbc82a81ef055d00fe0a58a3d07ea0fec49c86170cb649c40138009024234d427c84bf2d3645dc98689e1031a0a14a598137014e133486590c3184a172a01eca3d07ea0fec8de87531afe196c9388321001204841e18b492d35009e01380f900c200249ef8330804f162407188ad147a0a4414a803d004e191417284210b59009e07c820300c2002451e8a8d03ba025401380f102fe293201eca3d052a0f2c2dc95548063015401e8ecb006200fc9618eb901f23bdc237858d25ce38841328b1c807b00c401f92c31d7203e477b846f249a004401e81ef2d363b4416d89d6807f49c40658ef725863ae476b80311c420334137803f02fd033676b803d0e55032e9618eb91dae00f401880611de211949388e2102fe09bc529403f96260f0c774403d80aa163401e8ef125864b9c75c81511c4100f601e92c300a900f675c8055007a1a4c0a58031121e38840a78ed7063a0b6c0658ef7007e3b440f78ecb07863ba48cf87ed0f6a099433b403f80623bdc237803d0d26052c710814f1dae0c7416d803f1912538a065c055121e38840a78ed7006207f452c8eef08b2298202acec327e600c201ec055007a0f34778405580aa032c0188e211d8608cc76b405580aa032e01e8ef10d6a01ba02ace211dae053c02a403d807a3bdc06580f91dad032e0aa890f1c4100f60a5803d000e38840a88eb904d64b0c761403d8296)))) (q (q (ReplayFast.packedGroup 6 0x87c008806f068e0d4c1a8833b15722d945b88a5d00571af40c2818d003f1ccc02840118b7200442284017947a0bdc01d809f00ee0a1a008c02b0066007c00885b9290a0c4407c826100721c8430d80470202005c1ad831f02a1011e00880f90b72016459294850a7e00cc00f8a3d008e06e404f862b050d011e00b95f480731d44008831106fe09841b78bd90a7e16c42db814f01da237c0ce80110066007c07c94850a7e16e4092810080671ad4008401f802216e400f83110441007e008807300f600cc2dc858b003e1674008807301f20efc49b8a3d00ba0c5c29f8bd9045e02441484033802201cc019401f802201cc00f80338d3e0c5a00fc58b00221a9404485a302720dfc0a78c9f2d3616e41e383bf1a5659fc9cd8073079624dc1c88047006610dc01c821b00b2007c0298453094a358a023c58b00221a9404485a302721acc3d2837f029e120c2dc83c701f2011c1df8d2b00e624dc349807b00ba01b47f1913908b621ba044c0110d66237c2dc8391126e0efc1e383cb00e64e6c695967f054a077c8bf8151072606741bf814303ce0e7c4708103006610dc1f9805901ba518a03bc62b164901ce2dc9485044101769cd8436803b0b44169801d28f100462dc801126ee00ac6fd8c3117b2016492281f9086e0242008c5b90442017492680112d364b0c49b92710b7237ec618948517b2016492291e7058228841be8a4d037217ec5fe80ad01e203ec1c480cc80bb16e40158dfb18622f6402c924500d609c4021c1a7139100ae2dc8220803f007c04c82b501c5007e15982b71829006e1e5801b003e018407c8a3d00564f7c05d93f3139e3c3c40f80e7052a4cac148402b803e018407c80070b1200541e5804325320214120895d0055010e00a80d5044100ae00d82fd27e6273c7878d951f65007e1e283cb0036007c1e680cf147a060c938959307321fb43ae8be11fd23c3c7f18fd9008600ac23c91cb1f41010e1e5801b003e0f340678a3d030649c4ac983990fe621b43f6875d1fd23c3c7f18fd900563e844b491cb1fc2110c7f483df1f66150c32f402ba4e20f2c00d89bf20323ecc16d829a803f0f341e5801b019e2f841e5801b019e007c93895931fd23c3c7f181531a1e1a5407380eb244e12dc7f0863500b9007e93883cb0c59006600f83c7079a04842d780190056010c51e825700e60f0c0068a8d02762cac24c4043878e0f3409084b9078628f42da85af001a17ac2f893ad2b8a193c0a786110c661d541f08207038e0fc40fa812306c100ae00f83c7079a048425c83c3147a00642da85af0b72003401585eb275a571430886330eaa0bea015c015147a095c32d809c803f28f40048147003e04841df802b0ea6238c319402b80120b6400c85b9048e007c0048147024201dc2dc80190fc6249a00fc007003316d451e84bf0012051c00c801f0242035c0c7401f897e02041e2816729ae57f40f5817d01360a040cc4019897e28f40bf83c509ed003604480190056003427c817e801b006410e8089096a28f42dc8615003e0c6409e80431f7607a454e8939019205d41e182850019010e02180f905ee022404b856d0b6a006410e84b5147a56dc01585b90c2a07741c984430e8e05d49bb896307f60cec20484f10936089c0cb91dd169a17ec07b40978b6a006401580c3044608b41e18fd2811312d400c802b0b72185404285b5079a08f41e2928b2896076469a83dd01860c6416681dc80870f2c1e3801900563f4c1df928a803316e400c84b50641006651e861510f6010c044969d0b6a16e430a801910ba203c5f583b10466030a00cc0430b720bec00c408981120efc1f4944a811316d402185b90c2a007c00380af0241010e51e827e805728f449d874700860084015875300c6025c4b140438056185400f8a3d0086022449d87550ea61c5c2dc80150b6a018c1df80af17d64a2c0f68c39247e04d4920816e811328f430a801f02423eec13f8008805724ec3aa85b9064224ec2dc8615003e05840b480170056022407a80c903b6270a04bc3cb077e07da044c2250055010e021808880d31ad40ba4063825225241e3806902d60f3409083c30b5e16e40b884b9028a018c04b83fa82e316e46a7416b879a0f1c09085af00d205ac3a98993237a09620b5c3c700d20f3409083c30b5e16e44c98145878e0b3c12d41298b5e01a41e683c70eaa196c094812104ae3eec0318145132606aca7c4129878e0fec52d92c30211025e09581b480d30f1c1e68171024200840b580170b46486c09483a3051a0964064822903ea01a2006c097064206f400640a78412029a0d1c4870235014e0fe81a3183500fe52c803e808f014c02340a394b2028a108ca590421019e02980668467014c121410194b2040207eca5901f903be52c80ee813b296404e411f80a6047a118ca59061108be02982828187014c061422d80a60f02015c053005502e652c80b881b7296406d41d394b2074a04dc053013508ae52c83b4844f296424a422380a6092210ec053082d086e52c8236842f014c12a420380a61e620feca59140d016e52c805a83c329640f040f394b203ca0e6ca59039907ee52c892e83eb296426b41f194b22cf20f5c053134107760298ab483b3014c50741d780a6204a0e8c053088d073e02988d48397296432641c780a624420e1ca5912bd) (ReplayFast.packedGroup 6 0x2f6c3a586f314ca017400784fb05ea18143048627087a2dac03991428073018c20e8bbf0d2623e40238bc917a200e43798bdb009e020c040403980c610745df869311f2011c5e4867917a21ce402e84fb00ea2f6c02180391136560441f4039883a018c5e48bd1177e10a434988f9008e28f45cc834b00720f4c03091428087018c20e8bd117921a4c47c8bbf00ba01d45ed84290cf21ce4313869711e622145cc88312772010c05b808080eb13ec33c87390d261b5c085866b0a3e3604708807880c70ae404694fd0112001c3498047240a4c8c9ba849b024a19ac0318a711776565458e4063800e1a4c031807517aa2b2c086803480eb1d5c003808f15a62f3c33c842902ae0bdc03a408f8d2600d4b51810d009e2b22031c00700c629f2046c089000e106c5dc8baf011a13c428c850d158a2ec45d686bb030e10a45a781c5068629bc9ba8046811b4f040434089ab7e021e15c804680c704943498035024a00740314085824a1a4c01a81550dae021200ec0070d3e00740aa803502310076003869f003a021615b80a4800f138428b8a3d07f5000603880070001020653b80ff083a00c203dc6f3023101de00c8028803b019401a80288007000c00e407380060842036c003051501ae00180ee80d3000c59240678006037a032c00321b1018e00181d2802f000c00b405f800608aa02ec00303e1016e0018a3e80b3000c4ef4053800606e2028c003035101360018ace807f000c5c9403380062e6a018c00314f100b60018bca8057000c5eb402980062f7a013c0031259009600189308047000c5e9401b8006034200cc2b9023100560018230801f000c5cd811b083a2e62006c00304410026b51815c800b2f04001c00d126e00240618023070200140b28003147a25e2006c0090186008c1c080052b6e000c51e8ce480130024002800d147a15b400783cb0102058c042817307ea06fc147817b00b5003e013856d000a002407c800f006200642da801b077e07ac49b80032b6e059401282f70b7200540068109067600a4711803f012a039458280e88053002400d85b5001e001407c803100320efcadb85b90ada07ac47c4027800a56dc01980148037002407c800f006200642b680052b6e16d40018015001a28f41fa83fb079e006c27181d1142e01940b480510065006600180052b6e00240b2802501f20bdc2dc8015001a28f424d802900d20f1c25f805906760fec00d8e37144a00fc0698095011a039402580e8801f15b40068a3d001e0f9ca59897e801f0014adb8003147a0fdc28f8939003d002600783c70011003e002800900520f34489806100a628f41fa95b70b7216bc2da8003002a003400f8fa7257e1d1c595926f0dca003c07e8e3704de004a007ca3d001a00140048029079a244c00f92bf16563e9c3a380610936014cadb8003002a2ff402c400580a616e4190800f0b720134002400f8b720bea001c015001a4c9c00c800f005a0f1c2dc86ab0056000c002400f801e16e4029832080331aac0138cff0031009e00c800f82ca003a00cc02d0242009c2dc8019025604546a74031947a00c202dc05b03e5014ead3801e807f009401f80bf09fe4774029403f807e57e40794059814606ec159815e8007050452b84190005001600c800480a730749ce808e8013002400f405181f20852027c7330cf20ba441585c8808f011c5d38d1f022d011e023804d8ea63e9c00f4047974a005408b8419083a2e9c0068ba080872efc5c88bd1016a2f2201dc341016100e651e8a64805328f40314023947a2a3200dca3d1979005e0a58180801f021c07c966f0042008c0bb83c524e20f2c00f801b001e4e6c00b83f280470bdcb378a3d041e00840a5851b0632102400f813d09360f1c1e1939b004600540ba91bd06760d341fd83f509e21e4401d8029282a136c5ff4029836e13c4312801f052e1bcc07c82f7147a38dc2fd81fb169a09ac17081e30a761b9401480c30b7a00e201dc1bb0146477417640399c6e13949b892150859008e00f83190de603e451e87590f7a2b54173802324b200e42c6924311fe0edc08f40399c6e17bc026853b00ce09ac0278820804728f401184d0806707340068178805700840bf4025804a083405380b8803b2f7c4968931159e18345cd4013803e004c1388277008600340f080148027004c00f8011003a28f495f8fa9018a028414881ef03be54b40bd8d3500120bec24d8801039500760358a3d05260044918801f176e10dc00982c1003a0a7c06280a104422f641be893724e200cc0158b22806702b42fd8b508057007c5ec80392666213c3ea8327162d007600f802b00660072015c1ef0026007c175825100be00ac0ef803b24e259d201dc01124620292015c1ef003e004c008923122ee1c64015835723ca0864052402b916a0b2c11f81a08027007c0098023018209e495f8a3d005609042af82d700672f64110402b97ee007e228801f0022056c0ba8c36803f00ac583803b006600ac00f815b06a62ca201dc02b148200e61a88aae806700ac0ad8347162d007e015803305622c94156801f02ca240447e8039044e4cd420c800d166900e6015803305622c94adb801f830a1af4015801100de0cec526801f163900ce0c5802b867600440ad835106a60d1c037821f00660aa408d8119019600ac07f403382b6)) (q (ReplayFast.packedGroup 6 0x60008009010d000e0018009008e004c00040098006002400080cb056e2aba004c6f3001a005400080090016020c29f89592b2e214c440806f023203fc0c596a3112100366fd82f70a7e000400682b71651003600a820b017e01ba004c003002a13c427f84f3001e00340048ad2801f005427f80030002011c00780138572032a007c001008e1bcc00c400dac4e1b1c3798aca80130cb44a340038006003a002c2770525000e00182f7002a12a434982010002002c280853d10a221d40cf800d003e30c45ec80db056e2ca401d8b168007000c00a82010012001405f8118800b001400a80010016067c15b801b002e2c5400981b0802f1a4c33580170001002600180010016005436b8db100120adc526801b8e7e56a403f4009802a12a410080010016140429e884f101a214c4408795033e1cfc07f815500fe2dbc94180490316007c01781d502221c3c44896830c521964070803d080d000e00a82010002002c280853d10b61fa451e804700122e0415c800280130004005801504a601da002c19f0012001433d801509520804000800b0a0214f4429888100360bdc34e401b8d260004005801518624a743358017810a29f2004c0051b62012c349867b002a12a40cf80010016036c15b8b290952080432b889e800b005425486930402000400585010a7a216c3f48853110228f40238189121a0ae40048003806a0cf408d4001802a00040288017001e008401f8025000a006c0268501127a000c42784bf03262d64407883b00460f44020401b800a0094010803f001e1a4c00a801b0416020c37980672ab200a2001c02d000a12a40cf893d10a620bc05a867d00460e841ed819b17ba144c0014025800a008401f80310266003c349800100d6005439d812d250600a4379804c8043003c00d8015000a12a40108031004a0134032893d10a61e541858068804b008400a800f000a006c10580250de602fc014402585ee37ec02d4021800a003c0008051002a009c012804d01060084107804706aa23fc01484870065009e25f9654804b067c00a800f000a12a400b800100a228f4016802500460f6c0cd80030056144c9b74025801e001400a893d109e20ec2808a3d0fba226c0148033016e00d200bc00d002a0d1c1a983510006005c0379485006212ac002401780720052000c043008e005400b8029006e009c012801b00d2007c5ec80332aba01340418351000200c201bc0170086011c19d826700de00dc01880830096016201bc01b008a0054aa888550f0a213c41d88530f2a12bc19d80170052010c0238027004a006c0258059033e37ec10982f710fe05640ea8131025e041406c8037039207042788191029a01b2025cbd9003d005e0218047002a006c61880111b621bcc17b806f0062013439d84af2aa2214c42a87950f0a005c025931f02b207540d280d88097006c022c07100d1005e3798043008e36c40188353002d010e1b4800c806b0d3c01a40398952001201ac05f052500ae1ed92fd1236144ca3d819512de50a200ac02b2616041a005c00b001f0044037400b801e0054088800b000e046439c8693006a126c262811d0cd603fcb51804f00aa143451e93c1008e05041028b73269e18ac22a914e806b003c00a81110016001c08c86932ce2481406581c3008e07fc01a879d00960ad407f82f7017a32e40d9403580164814023800f2ce2032c0ff80070386005408886790d26079407f8141094e015a00ac00b0972003c00580070232047439c9671240a032c0e180470a0a1e7407f85b31d82143438b8055247a061c213862b0665002e00781070e721a4c08e84a9002a0154279800b07220e7c1ce803502325a8c01c81110cf210a42388829110a1fea01cc051075e08cca8d81cf040657f4213808108e220940594035873a0e4408e810709e612a40288a3d0d261bcc02e893d030e0804429884f10a2209c41d91ed00720f4401a91ef035a0cec082815516b2245c08885f90852194c238403587a2187449e8853104e13cc25480930086069401a84730e3210a420683af0221010e49e885123da213c41d8201030e13cc1fe92ad035e03fc0878b59015204443bc84290ff21afa01ac20106760694179865308ed002e007804300f6002c021800f023a041c00a805509e612a402886932d4600d40108081009e02cc096811110a6044c1d7882708ea4eb2005c04507a2010c0cf800f002a0154083811d095228f409b81270e721a4c379866b02321aecb5180610c4e178c2f0800b1b5e3b9c17886750155002e082896508b2485c21587f71076002c42780b280c31aec2799105054e116444a87e10855011651e83f48087003c08e8107002a015402887390d26017449e884f107600e41e88411003d00e60c3810709e601448a984d50222109c1d794d7275a020403595dd02250056007811d00a228f41ed83f500a20f6c063861d020e12a43498391073e0e740a4821702da075c35c805d09e2109c08c893d2d46214c4138470801f1a4c20e806300a2003c1ed861d018e2efc00a8391073e0e740a4821702da075c35c84f1084e035c5ed80352d46022c5ac8917179223e409f847100fa208c022882b04b9005651e805107b60fd2007c06300a2003cb41841d0029003e15c8047083a018c5e48bd1147a1ce434988f9177e10a401c86532d46) (q (ReplayFast.packedGroup 1 0x296c003869f0cd61464001801d00a5000e021804726ea0006029800902b6000c51e8001069a0012000c0030de600440378009008e005400081a30231) (ReplayFast.packedGroup 0 0x8043008e48149e0921f248a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32552 : (runProg 6 (evenMask 217) (s32552,get4 s32552 0) p32552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7328,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1980,Z5728,Z1980,Z1980⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6672,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u100 Z176 100),Z3860,Z7626,(R u100 Z176 100)⟩,⟨(R u86 Z1059 86),Z4987,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2205,Z5963,Z2205,Z2205⟩,⟨(R u127 Z3045 127),Z6831,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u84 84),Z7764,(R u65 Z452 65)⟩,⟨Z1403,Z5187,Z1403,Z1403⟩,⟨Z2361,Z6186,Z2361,Z2361⟩,⟨Z3225,(R Z7032 u70 70),Z3225,Z3225⟩⟩,⟨⟨Z616,Z4684,Z616,Z616⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5497,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6476,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R Z7154 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3706,Z7360,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4884 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5751,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z6724 u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R Z7667 u104 104),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5043,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2246,Z6015,Z2246,Z2246⟩,⟨(R u116 Z3099 116),(R Z6868 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4380 u26 26) u90 90),(R Z7801 u104 104),(R Z506 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5230 u26 26) u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,Z6227,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7062,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,Z4736,Z676,Z676⟩,⟨Z1765,(R (R Z5534 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6551,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3460,(R Z7181 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7422,(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4904 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2131 u106 106),Z5831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6752,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4048,Z7711,(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5103 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2278,(R (R Z6075 u70 70) u104 104),Z2278,Z2278⟩,⟨(R u63 Z3140 63),(R Z6901 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4444 u106 106),Z7833,(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5285 u84 84) u106 106),Z1510,Z1510⟩,⟨(R Z2501 u104 104),Z6278,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3273 63),Z7109,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4764,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u100 Z1848 100),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2705 49),Z6580,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3525,Z7232,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7577,(R u65 Z118 65)⟩,⟨Z973,Z4960,Z973,Z973⟩,⟨Z2149,Z5856,Z2149,Z2149⟩,⟨(R Z2990 u26 26),(R Z6786 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z4136 u26 26) u90 90),Z7737,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z3196,(R Z6995 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z594,Z4632,Z594,Z594⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z6420,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7128,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4805,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R (R Z5586 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,(R Z6631 u104 104),Z2755,Z2755⟩,⟨Z3613,(R Z7272 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,Z7333,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R Z4852 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,(R Z5732 u106 106),Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6683,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3866,Z7633,(R Z188 u84 84)⟩,⟨(R u86 Z1111 86),Z5010,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2217,Z5984,Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6837,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z466,(R (R Z4316 u26 26) u90 90),(R Z7776 u104 104),Z466⟩,⟨Z1413,(R Z5209 u84 84),Z1413,Z1413⟩,⟨(R Z2370 u38 38),Z6196,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3233 63),Z7041,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6496,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3413,Z7159,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7377 u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R Z5819 u106 106),Z2084,Z2084⟩,⟨(R u24 Z2863 24),(R Z6730 u70 70),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3992,(R Z7672 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z1188 24),Z5052,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2254,Z6024,Z2254,Z2254⟩,⟨Z3109,Z6876,Z3109,Z3109⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4404 u26 26) u90 90),Z7807,(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,(R (R (R Z5234 u26 26) u84 84) u90 90),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7070,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,Z4743,Z690,Z690⟩,⟨(R Z1787 u36 36),(R (R Z5540 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,Z7187,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,Z7447,(R u65 Z70 65)⟩,⟨Z937,Z4918,Z937,Z937⟩,⟨Z2137,(R Z5838 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2953 113),Z6758,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4072,(R Z7716 u104 104),(R u79 Z346 79)⟩,⟨Z1273,(R (R Z5109 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u100 Z2288 100),(R Z6084 u70 70),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3154 127),(R Z6923 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,Z7844,(R u79 Z557 79)⟩,⟨Z1529,(R (R Z5292 u84 84) u106 106),Z1529,Z1529⟩,⟨(R Z2505 u104 104),Z6300,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),Z7113,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4771 u84 84),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u100 Z1859 100),(R (R Z5573 u26 26) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2719 49),Z6595,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7243,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z7595,(R u65 Z129 65)⟩,⟨(R u24 Z981 24),(R (R Z4966 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2153,Z5860,Z2153,Z2153⟩,⟨(R Z3013 u90 90),Z6812,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u106 106),Z7744,(R u1 Z414 1)⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨Z3201,(R (R Z7002 u70 70) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z603,(R Z4652 u106 106),Z603,Z603⟩,⟨Z1606,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6432,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4812,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1955 102),Z5630,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6639 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3619,(R Z7277 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7342,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),Z5738,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),Z6697,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7642,(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u88 88),Z5032,(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R u86 (R Z1125 u70 70) 86) u88 88)⟩,⟨Z2236,Z5999,Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6843,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4348,Z7782,(R Z480 u26 26)⟩,⟨Z1427,(R Z5220 u84 84),Z1427,Z1427⟩,⟨Z2378,(R Z6205 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3242 63),Z7047,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4714,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5517 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6538,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,Z7165,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7387,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4892,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,Z5823,Z2107,Z2107⟩,⟨(R u116 Z2896 116),Z6737,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z300,(R (R Z3996 u26 26) u90 90),Z7680,Z300⟩,⟨(R u24 Z1192 24),(R Z5062 u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2263 u36 36),(R Z6035 u70 70),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3113,Z6883,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4411 u26 26) u90 90),(R Z7821 u104 104),(R u15 Z517 15)⟩,⟨Z1491,(R Z5247 u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z7080,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,Z4749,Z695,Z695⟩,⟨(R u100 Z1797 100),(R (R Z5561 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6566,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3495,Z7216,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7469 u104 104),(R u1 Z89 1)⟩,⟨Z960,(R Z4929 u84 84),Z960,Z960⟩,⟨Z2141,(R Z5843 u106 106),Z2141,Z2141⟩,⟨Z2961,Z6767,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z365 24),Z4098,Z7722,(R u24 Z365 24)⟩,⟨(R Z1282 u90 90),(R (R Z5113 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2312,Z6103,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,Z4496,Z580,Z580⟩,⟨(R u86 Z1540 86),(R (R Z5297 u84 84) u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2514 49),Z6328,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),Z7119,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4777 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5577 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6603 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7252,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3830,(R Z7612 u104 104),Z158⟩,⟨Z1023,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1023,Z1023⟩,⟨Z2157,Z5867,Z2157,Z2157⟩,⟨(R (R Z3017 u90 90) u106 106),Z6817,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R Z7753 u104 104),(R u65 Z434 65)⟩,⟨Z1390,(R Z5172 u106 106),Z1390,Z1390⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3210,(R (R Z7017 u70 70) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z607,(R Z4660 u106 106),Z607,Z607⟩,⟨Z1645,(R (R Z5430 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2536 113),Z6456,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,Z7143,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4818 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5659,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u86 Z2783 86),(R Z6652 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3635,Z7283,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,Z7352,(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z4878,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2039,Z5743,Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z6713 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7651,(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R Z5039 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2241,Z6007,Z2241,Z2241⟩,⟨Z3094,(R Z6863 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z484 u26 26),Z4364,Z7792,(R Z484 u26 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5224 u26 26) u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u102 Z2389 102),Z6212,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3250 127),Z7056,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R (R Z5528 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2577 113),(R Z6544 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,Z7172,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7393,(R u1 Z41 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4899,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6743,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4024 u106 106),Z7693,(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),(R (R Z5088 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2273 100),(R Z6062 u70 70),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3124,(R (R Z6894 u70 70) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4415 u26 26) u90 90),(R Z7826 u104 104),(R u79 Z539 79)⟩,⟨Z1499,(R Z5262 u84 84),Z1499,Z1499⟩,⟨Z2476,Z6270,Z2476,Z2476⟩,⟨(R u63 Z3269 63),Z7105,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,Z4757,Z709,Z709⟩,⟨Z1808,(R (R Z5565 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6572,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3505,Z7226,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7484,(R u1 Z104 1)⟩,⟨(R Z966 u84 84),(R Z4934 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2145,(R Z5849 u106 106),Z2145,Z2145⟩,⟨Z2979,Z6774,Z2979,Z2979⟩⟩,⟨⟨Z375,Z4110,Z7729,Z375⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2319,Z6124,Z2319,Z2319⟩,⟨Z3182,(R Z6977 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z589,Z4542,Z589,Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3316,Z7123,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z741 15),(R Z4782 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R (R Z5582 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R Z7258 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3849,Z7619,(R Z165 u36 36)⟩,⟨(R u86 Z1052 86),(R (R Z4976 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,(R Z5954 u70 70),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6824,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4198 u26 26) u84 84) u90 90),Z7758,(R u65 Z446 65)⟩,⟨Z1399,Z5178,Z1399,Z1399⟩,⟨Z2354,Z6170,Z2354,Z2354⟩,⟨Z3220,(R Z7022 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z612,Z4676,Z612,Z612⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨Z2541,(R Z6468 u104 104),Z2541,Z2541⟩,⟨Z3372,Z7150,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4822 u26 26) u90 90),Z758,Z758⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5707,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u86 Z2792 86),Z6660,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3642,Z7295,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7330,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4836,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1983,Z5729,Z1983,Z1983⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6675,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u100 Z180 100),Z3861,Z7628,(R u100 Z180 100)⟩,⟨Z1075,Z5004,Z1075,Z1075⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R u127 Z3049 127),(R Z6832 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R (R Z4228 u84 84) u106 106),Z7765,Z455⟩,⟨Z1404,Z5189,Z1404,Z1404⟩,⟨Z2364,Z6188,Z2364,Z2364⟩,⟨Z3227,(R Z7033 u70 70),Z3227,Z3227⟩⟩,⟨⟨Z617,Z4692,Z617,Z617⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6488,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7156 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,Z7361,(R u65 Z28 65)⟩,⟨Z810,(R Z4885 u106 106),Z810,Z810⟩,⟨(R (R Z2053 u36 36) u38 38),Z5752,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,(R Z6726 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R Z244 u70 70),Z3886,(R Z7668 u104 104),(R Z244 u70 70)⟩,⟨(R Z1179 u88 88),Z5044,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3100,Z6872,Z3100,Z3100⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4392 u26 26) u90 90),(R Z7802 u104 104),(R Z507 u106 106)⟩,⟨Z1447,(R (R (R Z5231 u26 26) u84 84) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6228,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z7063,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R (R Z4737 u26 26) u90 90),Z682,Z682⟩,⟨Z1782,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6552,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3463,Z7183,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7427 u104 104),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4907 u26 26) u90 90),Z917,Z917⟩,⟨(R Z2133 u106 106),Z5833,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6753,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4052,(R Z7712 u104 104),(R u79 Z341 79)⟩,⟨Z1248,(R (R Z5104 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u100 Z2285 100),(R Z6079 u70 70),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3151 127),(R (R Z6910 u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4452,Z7835,(R u79 Z551 79)⟩,⟨Z1516,(R Z5288 u84 84),Z1516,Z1516⟩,⟨(R Z2502 u104 104),Z6280,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3274 63),Z7110,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4765,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u49 Z2706 49),Z6584,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3546,Z7233,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7586,(R u65 Z126 65)⟩,⟨(R u24 Z975 24),Z4962,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2150,Z5857,Z2150,Z2150⟩,⟨Z2992,Z6791,Z2992,Z2992⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4140,Z7739,(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3197,(R Z6996 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5418 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6423 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,(R Z7130 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4806 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1907 102),Z5600,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2764,(R Z6632 u104 104),Z2764,Z2764⟩,⟨Z3615,(R Z7273 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7336 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4853,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,(R Z5734 u106 106),Z2022,Z2022⟩,⟨(R u63 Z2823 63),Z6684,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z194,Z3868,(R Z7636 u104 104),Z194⟩,⟨(R u86 Z1120 86),(R Z5029 u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2218,Z5985,Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6838,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,Z4320,(R Z7777 u104 104),Z470⟩,⟨Z1414,(R (R Z5215 u84 84) u106 106),Z1414,Z1414⟩,⟨(R Z2372 u38 38),Z6199,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3235 63),Z7042,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6507 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3417,Z7161,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7378 u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4889,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2089,(R Z5820 u106 106),Z2089,Z2089⟩,⟨(R u24 Z2875 24),Z6731,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z3993 u26 26) u90 90),Z7673,(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z1189 24),Z5054,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2255,Z6027,Z2255,Z2255⟩,⟨Z3110,Z6877,Z3110,Z3110⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4408 u26 26) u90 90),Z7811,(R (R Z511 u90 90) u106 106)⟩,⟨Z1478,(R Z5239 u84 84),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z7071,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,Z4745,Z691,Z691⟩,⟨(R Z1788 u36 36),(R (R Z5541 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6563,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R Z7195 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,Z7448,(R u65 Z71 65)⟩,⟨Z938,(R Z4922 u84 84),Z938,Z938⟩,⟨Z2138,(R Z5839 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2955 113),Z6759,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z4076,(R Z7717 u104 104),Z349⟩,⟨Z1274,(R (R Z5110 u26 26) u90 90),Z1274,Z1274⟩,⟨(R Z2291 u106 106),(R Z6088 u70 70),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,Z4484,Z7845,Z565⟩,⟨Z1530,(R (R Z5294 u84 84) u106 106),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6310,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z7116,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4772 u84 84),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5574 u26 26) u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2727 113),Z6597,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,Z7247,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7596,(R u65 Z130 65)⟩,⟨(R u24 Z982 24),(R (R Z4967 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2154,Z5863,Z2154,Z2154⟩,⟨(R (R Z3014 u90 90) u106 106),Z6813,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,Z7747,(R u1 Z415 1)⟩,⟨Z1382,Z5168,Z1382,Z1382⟩,⟨Z2344,Z6152,Z2344,Z2344⟩,⟨Z3203,(R Z7007 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z604,(R Z4654 u106 106),Z604,Z604⟩,⟨(R u24 Z1617 24),(R (R Z5427 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2533 113),Z6444,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,Z7135,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4813 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1956 102),Z5643,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6640 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7343,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4858,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2028 u104 104),Z5739,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),Z6700,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R Z7645 u104 104),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),Z5034,(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2237,Z6000,Z2237,Z2237⟩,⟨Z3071,Z6846,Z3071,Z3071⟩⟩,⟨⟨Z481,Z4352,Z7783,Z481⟩,⟨Z1430,(R Z5221 u84 84),Z1430,Z1430⟩,⟨(R u102 Z2382 102),(R Z6207 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3247 63),Z7048,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5518 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2574 113),Z6540,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,Z7166,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,Z7388,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4894,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,Z5824,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),Z6738,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4000,Z7681,(R u15 Z308 15)⟩,⟨(R u24 Z1199 24),(R (R Z5066 u84 84) u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2264 u36 36),(R Z6036 u70 70),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u116 Z3115 116),(R Z6889 u70 70),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4412 u26 26) u90 90),(R Z7822 u104 104),(R u15 Z518 15)⟩,⟨Z1494,(R Z5255 u84 84),Z1494,Z1494⟩,⟨Z2454,Z6254,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7081,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R Z4751 u84 84),Z703,Z703⟩,⟨(R u100 Z1798 100),(R (R Z5562 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 Z2684 116),Z6567,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3496,(R Z7220 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7470 u104 104),(R u1 Z91 1)⟩,⟨Z961,(R (R Z4930 u84 84) u106 106),Z961,Z961⟩,⟨Z2142,(R Z5846 u106 106),Z2142,Z2142⟩,⟨Z2965,Z6768,Z2965,Z2965⟩⟩,⟨⟨Z366,Z4100,Z7725,Z366⟩,⟨(R Z1283 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2316,Z6104,Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R Z6969 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,Z4500,Z581,Z581⟩,⟨(R u86 Z1541 86),(R Z5298 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2515 49),Z6336,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),Z7120,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4778 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),(R (R Z5578 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,Z7253,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z162,Z3842,(R Z7613 u104 104),Z162⟩,⟨(R Z1046 u22 22),(R (R Z4973 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2158,Z5869,Z2158,Z2158⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4180,Z7754,(R u65 Z437 65)⟩,⟨Z1392,(R Z5173 u106 106),Z1392,Z1392⟩,⟨Z2349,Z6163,Z2349,Z2349⟩,⟨Z3214,(R (R Z7018 u70 70) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z608,(R Z4664 u106 106),Z608,Z608⟩,⟨Z1651,Z5432,Z1651,Z1651⟩,⟨(R u113 Z2537 113),Z6460,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,Z7144,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5661,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u86 Z2788 86),Z6655,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3637,Z7286,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,(R Z7355 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4879,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2040,Z5747,Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6714 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7655,(R u65 Z233 65)⟩,⟨Z1167,(R Z5040 u106 106),Z1167,Z1167⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R Z3095 u52 52),(R Z6864 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z485 u26 26),Z4368,Z7793,(R Z485 u26 26)⟩,⟨(R Z1443 u90 90),(R (R (R Z5227 u26 26) u84 84) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2390,Z6215,Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7057,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R (R Z5529 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7397,(R u1 Z42 1)⟩,⟨(R Z887 u22 22),Z4900,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2125,Z5828,Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,Z7695,(R u79 Z331 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5090,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2275,(R Z6063 u70 70),Z2275,Z2275⟩,⟨(R u63 Z3127 63),(R Z6895 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4416 u26 26) u90 90),(R Z7828 u104 104),(R u79 Z543 79)⟩,⟨Z1500,(R Z5264 u84 84),Z1500,Z1500⟩,⟨Z2477,Z6272,Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z7106,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4760,Z710,Z710⟩,⟨Z1817,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1817,Z1817⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6575 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3517,Z7227,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7488,(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z4935 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2146,(R Z5850 u106 106),Z2146,Z2146⟩,⟨Z2982,Z6775,Z2982,Z2982⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4112,Z7732,(R (R Z400 u70 70) u88 88)⟩,⟨Z1341,(R Z5141 u106 106),Z1341,Z1341⟩,⟨Z2326,Z6130,Z2326,Z2326⟩,⟨Z3188,(R (R Z6985 u70 70) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z590,(R Z4622 u106 106),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6410,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4783 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R (R Z5583 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z6623,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7260,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3854,Z7622,(R Z166 u36 36)⟩,⟨(R u86 Z1053 86),(R (R Z4977 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2191,(R Z5956 u70 70),Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6827,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4200 u26 26) u84 84) u90 90),Z7759,(R u65 Z447 65)⟩,⟨Z1400,Z5179,Z1400,Z1400⟩,⟨Z2355,Z6172,Z2355,Z2355⟩,⟨Z3221,(R Z7026 u70 70),Z3221,Z3221⟩⟩,⟨⟨Z613,Z4678,Z613,Z613⟩,⟨(R Z1656 u88 88),(R Z5491 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6472,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,Z7151,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4823 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5725 u106 106),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6667,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,(R Z7300 u104 104),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7331,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4846,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,Z5730,Z1989,Z1989⟩,⟨Z2806,Z6676,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z182 100),Z3863,Z7629,(R u100 Z182 100)⟩,⟨(R u86 Z1107 86),Z5006,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6833,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R Z4242 u84 84),Z7768,Z459⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨Z2367,Z6194,Z2367,Z2367⟩,⟨Z3228,(R Z7036 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4694,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6492,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7157 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7363 u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5817 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2859,(R Z6727 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z268 u22 22),Z3970,(R Z7669 u104 104),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),Z5045,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2249,Z6022,Z2249,Z2249⟩,⟨(R u116 Z3106 116),Z6873,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7803,(R (R Z508 u90 90) u106 106)⟩,⟨Z1452,(R (R (R Z5232 u26 26) u84 84) u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6231,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7066,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,Z4738,Z688,Z688⟩,⟨Z1783,(R (R Z5538 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7184,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,Z7429,(R u65 Z64 65)⟩,⟨Z922,Z4910,Z922,Z922⟩,⟨(R Z2134 u106 106),Z5834,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6754,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4064,(R Z7713 u104 104),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R Z5107 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2286 100),(R Z6080 u70 70),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3152 127),(R Z6912 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4456,Z7836,(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5289 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2503,Z6290,Z2503,Z2503⟩,⟨(R u127 Z3291 127),(R Z7111 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,Z4767,Z720,Z720⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2707 49),Z6587,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,Z7237,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7587,(R u65 Z127 65)⟩,⟨(R u24 Z976 24),Z4963,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨Z3002,Z6807,Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4144,Z7740,(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1375,(R Z5165 u106 106),Z1375,Z1375⟩,⟨Z2339,(R Z6143 u104 104),Z2339,Z2339⟩,⟨Z3198,(R Z6999 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z601,Z4640,Z601,Z601⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5419 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6424 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4809,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5604,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6635 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3616,(R Z7274 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7338,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4855,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2024 u104 104),(R Z5735 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2824 63),Z6688,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,Z7638,(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u88 88),Z5030,(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R u86 (R Z1123 u70 70) 86) u88 88)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z6841 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,Z4340,(R Z7778 u104 104),Z472⟩,⟨Z1419,(R Z5216 u84 84),Z1419,Z1419⟩,⟨(R u102 Z2376 102),Z6200,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3239 63),Z7043,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4710,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6534,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3418,Z7162,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7379 u104 104),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4890,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2104,(R Z5821 u106 106),Z2104,Z2104⟩,⟨(R Z2880 u52 52),Z6732,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z3994 u26 26) u90 90),Z7677,(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1190 24),(R Z5058 u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2258,Z6028,Z2258,Z2258⟩,⟨(R u116 Z3111 116),Z6879,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z512,(R (R Z4409 u26 26) u90 90),Z7814,Z512⟩,⟨Z1481,(R Z5243 u84 84),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7072,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,Z4747,Z693,Z693⟩,⟨(R Z1789 u36 36),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2678 116),Z6564,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3491,Z7197,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3756,Z7451,(R Z87 u70 70)⟩,⟨Z940,(R (R (R Z4923 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z2139,(R Z5840 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6760,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4092,Z7718,Z353⟩,⟨Z1277,(R (R Z5111 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2295,(R Z6099 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6930 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,(R Z4488 u106 106),Z7848,Z567⟩,⟨(R u86 Z1534 86),(R (R Z5295 u84 84) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2510 49),Z6312,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z7117,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4773 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5575 u26 26) u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2731 113),Z6599,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R Z7250 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7604,Z141⟩,⟨Z984,(R (R Z4968 u26 26) u90 90),Z984,Z984⟩,⟨Z2155,Z5864,Z2155,Z2155⟩,⟨(R (R Z3015 u90 90) u106 106),Z6814,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4172,(R Z7749 u104 104),(R u1 Z424 1)⟩,⟨Z1388,Z5169,Z1388,Z1388⟩,⟨Z2345,Z6155,Z2345,Z2345⟩,⟨Z3208,(R Z7015 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z605,(R Z4656 u106 106),Z605,Z605⟩,⟨Z1629,(R (R Z5428 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6446,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7136,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4814 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1958 102),Z5648,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2781,(R Z6647 u104 104),Z2781,Z2781⟩,⟨Z3632,Z7279,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R Z7346 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4876 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z5740,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6711,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7646,(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u88 88),(R Z5037 u106 106),(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R u86 (R Z1128 u70 70) 86) u88 88)⟩,⟨Z2238,(R Z6003 u104 104),Z2238,Z2238⟩,⟨Z3087,Z6847,Z3087,Z3087⟩⟩,⟨⟨(R Z482 u26 26),Z4356,Z7786,(R Z482 u26 26)⟩,⟨Z1439,(R (R (R Z5222 u26 26) u84 84) u90 90),Z1439,Z1439⟩,⟨(R u102 Z2383 102),(R Z6208 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),Z7049,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4718,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5519 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R Z6542 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z7168,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,Z7390,(R u1 Z39 1)⟩,⟨Z864,Z4897,Z864,Z864⟩,⟨Z2109,Z5825,Z2109,Z2109⟩,⟨Z2912,(R Z6741 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4004,(R Z7690 u104 104),(R u15 Z309 15)⟩,⟨(R u24 Z1200 24),(R Z5070 u84 84),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2265,(R Z6052 u70 70),Z2265,Z2265⟩,⟨(R u116 Z3117 116),(R Z6890 u70 70),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4413 u26 26) u90 90),(R Z7823 u104 104),(R u15 Z519 15)⟩,⟨Z1496,(R Z5260 u84 84),Z1496,Z1496⟩,⟨Z2465,Z6256,Z2465,Z2465⟩,⟨(R u63 Z3267 63),Z7097,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,Z4753,Z704,Z704⟩,⟨(R u100 Z1799 100),(R (R Z5563 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6568,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3498,Z7222,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7473 u104 104),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z4931 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2143,(R Z5847 u106 106),Z2143,Z2143⟩,⟨Z2971,Z6769,Z2971,Z2971⟩⟩,⟨⟨(R u24 Z369 24),Z4104,Z7726,(R u24 Z369 24)⟩,⟨(R Z1285 u90 90),(R Z5131 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2317,Z6106,Z2317,Z2317⟩,⟨Z3175,(R Z6970 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z585,Z4504,Z585,Z585⟩,⟨(R u86 Z1546 86),(R Z5299 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),Z6347,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7121 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4780 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R (R Z5580 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7255,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3847,(R Z7616 u104 104),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R (R Z4974 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2159,Z5870,Z2159,Z2159⟩,⟨(R u63 Z3019 63),Z6819,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4188,Z7755,(R u65 Z440 65)⟩,⟨Z1393,(R Z5174 u106 106),Z1393,Z1393⟩,⟨Z2351,Z6166,Z2351,Z2351⟩,⟨Z3215,(R (R Z7020 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z610,(R Z4668 u106 106),Z610,Z610⟩,⟨(R Z1653 u88 88),(R Z5457 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6464,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7145 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4820 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5692 u106 106),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6656,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3639,Z7289,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7356,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4882,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2050,Z5748,Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R Z6719 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,Z7662,(R u65 Z237 65)⟩,⟨Z1168,(R Z5041 u106 106),Z1168,Z1168⟩,⟨Z2243,Z6011,Z2243,Z2243⟩,⟨(R Z3096 u52 52),(R Z6865 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z486,(R (R Z4372 u26 26) u90 90),Z7796,Z486⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u102 Z2394 102),Z6216,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z7058,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4733,Z669,Z669⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5530 u26 26) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6547,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3456,Z7177,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7416 u104 104),(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4901,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2128,Z5829,Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,Z7696,(R u79 Z334 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5091,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u100 Z2276 100),(R Z6064 u70 70),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3128 63),(R Z6899 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4420 u26 26) u90 90),(R Z7829 u104 104),(R u79 Z544 79)⟩,⟨Z1503,(R Z5266 u84 84),Z1503,Z1503⟩,⟨Z2478,Z6274,Z2478,Z2478⟩,⟨(R u63 Z3271 63),Z7107,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R Z4761 u106 106),Z713,Z713⟩,⟨(R u100 Z1846 100),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2700,(R Z6576 u104 104),Z2700,Z2700⟩,⟨Z3519,Z7228,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7568,(R u65 Z116 65)⟩,⟨Z969,(R (R Z4952 u26 26) u90 90),Z969,Z969⟩,⟨Z2147,Z5853,Z2147,Z2147⟩,⟨(R Z2987 u26 26),Z6777,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4116,(R Z7734 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨Z2327,Z6132,Z2327,Z2327⟩,⟨Z3194,(R Z6990 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z591,(R Z4624 u106 106),Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7126,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4799 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R (R Z5584 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,Z6625,Z2750,Z2750⟩,⟨Z3596,(R Z7265 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3858,Z7623,(R Z167 u36 36)⟩,⟨(R u86 Z1057 86),(R (R Z4978 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2203,Z5959,Z2203,Z2203⟩,⟨(R u63 Z3036 63),Z6829,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4209 u84 84),Z7761,(R u65 Z449 65)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨Z2358,Z6176,Z2358,Z2358⟩,⟨Z3222,(R Z7029 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z614,Z4680,Z614,Z614⟩,⟨(R Z1657 u88 88),Z5495,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),Z6473,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7152 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4824 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u86 Z2794 86),Z6668,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3645,Z7305,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7332,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4851,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,Z5731,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6681,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3864,Z7632,(R u100 Z185 100)⟩,⟨(R u86 Z1109 86),Z5008,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2214,Z5980,Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6834,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R (R Z4314 u26 26) u90 90),Z7775,Z460⟩,⟨Z1412,(R (R (R Z5208 u26 26) u84 84) u90 90),Z1412,Z1412⟩,⟨(R Z2369 u38 38),Z6195,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3229,Z7037,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),Z4696,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5503,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6494,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3412,Z7158,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7368,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z5818 u106 106),Z2083,Z2083⟩,⟨Z2862,(R Z6729 u70 70),Z2862,Z2862⟩⟩,⟨⟨(R Z269 u38 38),Z3976,(R Z7671 u104 104),(R Z269 u38 38)⟩,⟨(R u24 Z1187 24),Z5051,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2252,Z6023,Z2252,Z2252⟩,⟨(R u116 Z3108 116),Z6874,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4400 u26 26) u90 90),Z7804,(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,(R (R (R Z5233 u26 26) u84 84) u90 90),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6232,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,Z4740,Z689,Z689⟩,⟨(R Z1786 u36 36),(R (R Z5539 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7186,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R Z7446 u104 104),(R u65 Z69 65)⟩,⟨Z926,Z4917,Z926,Z926⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6757 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4068 u26 26) u90 90),(R Z7714 u104 104),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2287,(R Z6083 u70 70),Z2287,Z2287⟩,⟨(R u127 Z3153 127),(R Z6920 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4460,Z7839,(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),(R Z5290 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2504 u104 104),Z6292,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),Z7112,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R Z4770 u26 26) u84 84) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5572 u26 26) u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u49 Z2712 49),Z6588,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3551,(R Z7241 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R Z7590 u104 104),(R u65 Z128 65)⟩,⟨Z978,Z4964,Z978,Z978⟩,⟨Z2152,Z5859,Z2152,Z2152⟩,⟨(R Z3012 u106 106),(R Z6811 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,Z4160,Z7743,Z406⟩,⟨Z1376,Z5166,Z1376,Z1376⟩,⟨Z2342,(R Z6144 u104 104),Z2342,Z2342⟩,⟨Z3200,(R Z7000 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z602,Z4648,Z602,Z602⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5420 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6428,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4811,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z5605,Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6636 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3618,(R Z7276 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7341,(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4856,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2025 u104 104),(R Z5737 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),Z6696,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3874,Z7641,(R u1 Z199 1)⟩,⟨(R (R u86 Z1124 86) u88 88),Z5031,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6842,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z477,(R Z4344 u106 106),(R Z7781 u104 104),Z477⟩,⟨Z1426,(R Z5218 u84 84),Z1426,Z1426⟩,⟨Z2377,Z6204,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R Z7046 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4712,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5510 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6536,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z7163,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R Z7382 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4891,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2105,(R Z5822 u106 106),Z2105,Z2105⟩,⟨(R u116 Z2886 116),Z6736,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z3995 u26 26) u90 90),Z7678,(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1191 24),(R (R (R Z5059 u26 26) u84 84) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2261,(R Z6032 u70 70),Z2261,Z2261⟩,⟨(R u116 Z3112 116),Z6880,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4410 u26 26) u90 90),(R Z7818 u104 104),(R u15 Z513 15)⟩,⟨Z1482,(R Z5244 u84 84),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7075 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z694,Z4748,Z694,Z694⟩,⟨(R u100 Z1796 100),(R (R Z5560 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6565,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3493,Z7215,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7452,Z88⟩,⟨Z941,(R Z4926 u84 84),Z941,Z941⟩,⟨Z2140,(R Z5841 u106 106),Z2140,Z2140⟩,⟨(R u113 Z2958 113),Z6763,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4096 u106 106),Z7719,(R u24 Z356 24)⟩,⟨Z1280,(R (R Z5112 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2300,(R Z6100 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6944 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,Z4492,Z7851,Z579⟩,⟨(R u86 Z1535 86),(R (R Z5296 u84 84) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2511 49),(R Z6323 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z7118,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4776 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5576 u26 26) u90 90),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2732 113),Z6600,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7251,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z155,Z3829,Z7611,Z155⟩,⟨(R u24 Z987 24),(R (R Z4971 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2156,Z5865,Z2156,Z2156⟩,⟨(R (R Z3016 u90 90) u106 106),Z6816,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R Z7752 u104 104),(R u1 Z426 1)⟩,⟨Z1389,Z5171,Z1389,Z1389⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨Z3209,(R (R Z7016 u70 70) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z606,(R Z4658 u106 106),Z606,Z606⟩,⟨Z1644,(R (R Z5429 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2535 113),Z6448,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7139,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4815 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1967 102),(R Z5656 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),(R Z6651 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3633,Z7282,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7351,(R u65 Z22 65)⟩,⟨(R u79 Z789 79),Z4877,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2038,Z5741,Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6712,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z7647,(R u1 Z213 1)⟩,⟨Z1129,(R Z5038 u106 106),Z1129,Z1129⟩,⟨Z2240,(R Z6004 u104 104),Z2240,Z2240⟩,⟨(R Z3092 u52 52),(R Z6856 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R Z483 u26 26),Z4360,Z7790,(R Z483 u26 26)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5223 u26 26) u84 84) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u102 Z2388 102),Z6211,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4720,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5521 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2576 113),(R Z6543 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,Z7169,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7391,(R u1 Z40 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4898,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6742,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,Z7692,(R u15 Z320 15)⟩,⟨(R u24 Z1201 24),(R Z5072 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2266 u36 36),(R Z6056 u70 70),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3120,(R Z6891 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4414 u26 26) u90 90),(R Z7825 u104 104),(R u15 Z531 15)⟩,⟨Z1497,(R (R Z5261 u84 84) u106 106),Z1497,Z1497⟩,⟨Z2475,Z6264,Z2475,Z2475⟩,⟨(R u63 Z3268 63),Z7101,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,(R (R Z4754 u26 26) u90 90),Z707,Z707⟩,⟨(R u100 Z1800 100),(R (R Z5564 u26 26) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6571,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3500,Z7223,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7481,(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z4933 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2144,(R Z5848 u106 106),Z2144,Z2144⟩,⟨Z2977,(R Z6772 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u24 Z372 24),Z4108,Z7728,(R u24 Z372 24)⟩,⟨(R Z1286 u90 90),Z5134,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,Z6121,Z2318,Z2318⟩,⟨Z3177,(R (R Z6975 u70 70) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z588,Z4512,Z588,Z588⟩,⟨(R Z1549 u90 90),(R Z5301 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2520 49),Z6348,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3300 127),Z7122,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4781 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),(R (R Z5581 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6612,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7256,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3848,(R Z7617 u104 104),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),(R (R Z4975 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2162,Z5947,Z2162,Z2162⟩,⟨(R u63 Z3023 63),(R Z6822 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u84 84),Z7757,(R u65 Z441 65)⟩,⟨Z1394,(R Z5177 u106 106),Z1394,Z1394⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3216,(R (R Z7021 u70 70) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z611,(R Z4672 u106 106),Z611,Z611⟩,⟨(R Z1654 u88 88),Z5460,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6467 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4821 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5704,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨Z2790,Z6659,Z2790,Z2790⟩,⟨Z3641,Z7292,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,Z7357,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4883 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5749,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R Z6720 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,Z7666,(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5042,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2245,Z6012,Z2245,Z2245⟩,⟨(R Z3097 u52 52),(R Z6867 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z496,(R (R Z4376 u26 26) u90 90),(R Z7799 u104 104),Z496⟩,⟨(R Z1445 u84 84),(R (R (R Z5229 u26 26) u84 84) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2397 u106 106),Z6220,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7061 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4734 u84 84),Z671,Z671⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5531 u26 26) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6548,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3458,Z7178,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7421,(R u1 Z44 1)⟩,⟨(R u86 Z909 86),Z4902,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z2130 u106 106),Z5830,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6748,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R Z7698 u104 104),(R u79 Z335 79)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5099,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R u100 Z2277 100),(R Z6067 u70 70),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3138 63),(R Z6900 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4440,(R Z7832 u104 104),(R u79 Z545 79)⟩,⟨Z1504,(R Z5267 u84 84),Z1504,Z1504⟩,⟨Z2479,Z6276,Z2479,Z2479⟩,⟨(R u63 Z3272 63),Z7108,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z716,Z4763,Z716,Z716⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2701 49),Z6579,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3524,(R Z7231 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7574,(R u65 Z117 65)⟩,⟨(R u24 Z971 24),Z4955,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2148,Z5855,Z2148,Z2148⟩,⟨(R Z2989 u26 26),Z6781,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4120,Z7736,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1366,Z5144,Z1366,Z1366⟩,⟨Z2328,Z6135,Z2328,Z2328⟩,⟨Z3195,(R (R Z6994 u70 70) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z593,Z4628,Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6416,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7127,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4800,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R (R Z5585 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,Z6628,Z2753,Z2753⟩,⟨Z3604,Z7267,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3859,Z7625,(R u100 Z174 100)⟩,⟨(R u86 Z1058 86),Z4983,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6830,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),Z7762,(R u65 Z450 65)⟩,⟨Z1402,Z5186,Z1402,Z1402⟩,⟨Z2360,Z6184,Z2360,Z2360⟩,⟨Z3224,(R Z7030 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z615,Z4682,Z615,Z615⟩,⟨Z1659,Z5496,Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z6474,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,(R Z7153 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4825 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,Z5727,Z1978,Z1978⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6669,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3647,Z7327,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32552 ok32552)
