import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 97866467393556) (lf 57349)) (node (lf 15100813469) (lf 963883583041880142) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 981894675969933356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 9150666047623862812768) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3539297) (lf 1098993765584617510) (lf 1155085)) (node (lf 102816619602099) (lf 9150395787665754980368) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 819754093865517108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 14966882372) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 1062960569982206008) (lf 12013723795)) (node (lf 103916399583387) (lf 6715398554930970476572) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 918834385179476022) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058959936815324) (lf 945853783786012680) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 51129237020685) (lf 900827139937992756) (lf 972885278631592004) (lf 51129237020685)) (node (lf 1026932878649893058) (lf 9150512887853136592924) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942181) (lf 8855419045659984740416) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 7231925394598193938444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3227975) (lf 107762072190996) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1008926176385433690) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 131948912214060) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 12818939916) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787531) (lf 3342701) (lf 9002902914162754109482) (lf 112709673787531)) (node (lf 33538661834773) (lf 7600923328666862616592) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 7896071253637961613364) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 14496292952) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156100) (lf 878307490923020316) (lf 7453367414664683094076) (lf 10182981059645553156100)) (node (lf 35738221977629) (lf 810733700471226396) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555817045) (lf 8855301948771138011194) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 891820483057057800) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 927848737836482614) (lf 120959835799626) (lf 121506840682645)) (node (lf 127007083520135) (lf 810743593928343596) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315726437) (lf 963880277192114248) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7748479264659274694668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3440975) (lf 8117513229723985657876) (lf 1105927)) (node (lf 59927477723179) (lf 8855139796094808195088) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322848423038629232654) (lf 8855247898978539700270) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 1004410480452206634) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3375481) (lf 7305793456577180106802) (lf 5301739535)) (node (lf 16443220149) (lf 8043699229632225706000) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164759) (lf 8855355988668131672116) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708437720) (lf 1099008066416705644) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159251) (lf 98960543219756) (lf 12617318460) (lf 12282159251)) (node (lf 1564859) (lf 7600896313666168111132) (lf 1564859) (lf 1564859)) (node (lf 15101305051) (lf 8855446063959214129210) (lf 15101305051) (lf 15101305051)) (node (lf 8658034753) (lf 1062964968028782600) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 900825483422752832) (lf 129757136912476) (lf 270351)) (node (lf 57730333745221) (lf 981883680853491756) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1008918473160163404) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 891789699013197836) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989885118226436) (lf 3359067) (lf 134148203675686) (lf 1188989885118226436)) (node (lf 1433745) (lf 7379481334988652527632) (lf 1433745) (lf 1433745)) (node (lf 50033483997203) (lf 8265042160611307880494) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306159701) (lf 122608700391480) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971784716) (lf 107215269134371) (lf 990895278289027128) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 9150666003643397701648) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 9150666023434607001652) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846332141) (lf 846758097832804360) (lf 16846332141) (lf 16846332141))) (node (node (lf 3959660571) (lf 136347495268387) (lf 111063828348996) (lf 3959660571)) (node (lf 614467) (lf 7600959364060951412764) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 8855355995265201438784) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 109964249694280) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 102260219002924) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 9150593980134220103758) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 9002983962463372509196) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 9002812830075578630164) (lf 548869)) (node (lf 12953329809) (lf 1117005970372755534) (lf 12953329809) (lf 12953329809)) (node (lf 42336231399437) (lf 112155823800364) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152652) (lf 105015977410568) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 24740957888523) (lf 3309923) (lf 882798990016839722) (lf 24740957888523)) (node (lf 133603213615283) (lf 819734302656217104) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 7379535397975390371892) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 852024) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 7527055294175667142684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 1080963973643927606) (lf 121510733439179) (lf 121510733439179)) (node (lf 1126034063100707004) (lf 107756703383560) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 85837127537679366701088780) (lf 963877534721294388) (lf 8707854102468317904964) (lf 85837127537679366701088780)) (node (lf 1026932878448541828) (lf 1080949679992766492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 9150666030031676768320) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 801717706465624076) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3424585) (lf 882786897804951572) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1080983764853276716) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855513644349823500462) (lf 14966489108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479126669) (lf 3441009) (lf 129753781469226) (lf 112710479126669)) (node (lf 64325524332597) (lf 8265006115321614434320) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 9150449850652492824628) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 1564776) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 882808888037507132) (lf 12147990677)) (node (lf 103916399665309) (lf 9150395794262824747036) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398294557) (lf 8043681238323460374586) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 990899676335603720) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 1080971125167358006) (lf 8117513259410799607882) (lf 103914386137229)) (node (lf 127008023044231) (lf 95663149137964) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 1117002666804412488) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 8707709956493916209164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9002983966861419020308) (lf 4764803079)) (node (lf 1351139265865949226) (lf 819734300642869264) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 113813078204559) (lf 7084387489496965791790) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395719213236274) (lf 14966669354) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745239183) (lf 3506553) (lf 9002893911361545863218) (lf 11745239183)) (node (lf 1499191) (lf 8265069165716397735952) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8265069185507607035956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332411) (lf 846753699786227720) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 107214866432044) (lf 8117540273311982485564) (lf 14429905047)) (node (lf 35738222010401) (lf 8855274910680699322396) (lf 35738222010401) (lf 35738222010401)) (node (lf 14832853149) (lf 7600959383852160712768) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 1098997064119549960) (lf 2105593) (lf 2105593))) (node (node (lf 188431) (lf 918841539252813888) (lf 134156257230956) (lf 188431)) (node (lf 12101532535098123534404) (lf 864791188308672556) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642341) (lf 9150548943038434689100) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 9002920912068589207564) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885902347) (lf 3539291) (lf 13153894438) (lf 2885902347)) (node (lf 16174669969) (lf 8855220860888101011472) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 8265060175009817395246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316468) (lf 1826872) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 87970662170764) (lf 107212047745040) (lf 909834881834975288) (lf 87970662170764)) (node (lf 1405189058732695606) (lf 837755296490553372) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 123709622509769) (lf 8264979114614571089974) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846266557) (lf 945837291111350280) (lf 16846266557) (lf 16846266557))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 1663171) (lf 8855337961075482624028) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 8265069192104676802624) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 882782497342275596) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 1080973874818842696) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 900825483422728236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1117010363385823316) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 1062926485121990668) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 990873288056438804) (lf 1106053)) (node (lf 352291) (lf 123151745450051) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 1080976068271767596) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 122609103093768) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3260777) (lf 1098971775351849002) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 7084387473004291375120) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327135158341) (lf 8043618184630142189620) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 13557555274) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509587) (lf 85766403620892) (lf 115455700910136) (lf 46731190509587)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 9150666024534118629430) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 129749620293640) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736230924) (lf 1008913530995081268) (lf 9003074065242245660740) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 8855401011470265925660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 8043699260418551283784) (lf 1925351) (lf 1925351)) (node (lf 3522835) (lf 9395699724) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 111060607123476) (lf 4630618117)) (node (lf 129205167055019) (lf 6641530507245635469328) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629901) (lf 1117024657037197356) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171752) (lf 1564710) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918813498284261508) (lf 3539313) (lf 846774590507515954) (lf 918813498284261508)) (node (lf 11363716799950764785684) (lf 900799095949033488) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 15839518828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 981891931620196380) (lf 7969885255928744820796) (lf 3691175955)) (node (lf 12953559197) (lf 7527091322972686172188) (lf 12953559197) (lf 12953559197)) (node (lf 53332555702301) (lf 918836584202731578) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 972886377069330440) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 927848738104918074) (lf 14093713490) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 819754091852234796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 9150566955237920948296) (lf 1941733) (lf 1941733)) (node (lf 3490079) (lf 107761535320076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 108861718642823) (lf 3359063) (lf 1098959680724336660) (lf 108861718642823)) (node (lf 1433647) (lf 918813493921415184) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 9150422825756193669166) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 122607492333618) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 3416479) (lf 11946229810) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1080943082922999824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 1008905279020630068) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 945832893064773640) (lf 2056427) (lf 2056427))) (node (node (lf 118757994446996) (lf 109964249595948) (lf 990895279094595644) (lf 118757994446996)) (node (lf 11806492703664705601568) (lf 7600923335263932383260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1008927827197264028) (lf 8265042170506912530496) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018097) (lf 1099008059235991560) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 963877535526600768) (lf 9003002015344788996178) (lf 1319063)) (node (lf 118760746303684) (lf 100061195714604) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 1008919572671791182) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 9396092940) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476770955) (lf 3293533) (lf 1098986069003108390) (lf 11476770955)) (node (lf 16174817425) (lf 7084360451406527102992) (lf 16174817425) (lf 16174817425)) (node (lf 133605361377491) (lf 1008901980485746734) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087123332661300) (lf 12617244732) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 107759119401016) (lf 3422724115)) (node (lf 67624059232299) (lf 927827290380140572) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384969) (lf 8043645207327418089526) (lf 14564384969) (lf 14564384969)) (node (lf 17248985277) (lf 1098959680723648520) (lf 17248985277) (lf 17248985277))) (node (node (lf 12550627475) (lf 95663149137955) (lf 13154189380) (lf 12550627475)) (node (lf 46734412128261) (lf 7896125283639350624284) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474265) (lf 1008911876090396736) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 76972793577484) (lf 3383707) (lf 3383707))) (node (node (lf 4362346525) (lf 927853686511222860) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 963875879145439276) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 1080987063388209236) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277113) (lf 882786895388786708) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 103364025614356) (lf 1138823)) (node (lf 1876101) (lf 981902379597906006) (lf 1876101) (lf 1876101)) (node (lf 12249052438445024641036) (lf 1008919572671741996) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194343) (lf 12818645000) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217805837) (lf 3195245) (lf 107763548586026) (lf 42334217805837)) (node (lf 1482805) (lf 8855274904083629555728) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 7379562419573154644020) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 1004421477716131914) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 878301993364799516) (lf 129749620686904) (lf 10182836931262867980292)) (node (lf 33539064504365) (lf 7084360458003596869660) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 864793388674187322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 12616957960) (lf 909407) (lf 909407))) (node (node (lf 103914386186381) (lf 900819985864507427) (lf 134153707094086) (lf 103914386186381)) (node (lf 127007486189767) (lf 9150566931048665137180) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 927851480038883400) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1098955282677432332) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 9932963860) (lf 13221601413)) (node (lf 128655344124075) (lf 7379400270195359711248) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062970472097464460) (lf 7600869301964008489006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 122610311200806) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 3277173) (lf 97863514652722) (lf 1171471)) (node (lf 12148170901) (lf 8855337954478412857360) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748119) (lf 918833285667848244) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 1004423677276291154) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237139) (lf 1080971123422527516) (lf 8707773033276978577468) (lf 1237139)) (node (lf 516155) (lf 8855256896282189807644) (lf 516155) (lf 516155)) (node (lf 12839366271999406604316) (lf 1116994970223018042) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445859000902036996286) (lf 14764703752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414155484147122316) (lf 1008913531397734458) (lf 14496366680) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 918833285130780716) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 927853679062138956) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 882782499758440460) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 103358120001574) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 1116971880478507024) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 8265006131814288850990) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1004413779524010034) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 3441023) (lf 882808885621522488) (lf 1187857)) (node (lf 1107989974220161174) (lf 8265123208911926280208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769431) (lf 8855401024664405458996) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 1062926485121237000) (lf 16846315707) (lf 16846315707))) (node (node (lf 14496825492) (lf 117660831105068) (lf 9003074060844199149628) (lf 14496825492)) (node (lf 1153027620231151776) (lf 8265006121918684200988) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778327) (lf 918839882737614912) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 7453151215494289850380) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 1116998268757737507) (lf 1098997064119681112) (lf 1269911)) (node (lf 14497161414) (lf 864793387331960876) (lf 14497161414) (lf 14497161414)) (node (lf 16040960235) (lf 8265105228598277226574) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 8707809035685718540300) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11476885643) (lf 3440993) (lf 14764703782) (lf 11476885643)) (node (lf 32439284424723) (lf 810727103401459728) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970954113218) (lf 9150666020136072118318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 909834883244310596) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 13288128568) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1008892084880769052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 900819986669961270) (lf 16711885001) (lf 16711885001)) (node (lf 16443613405) (lf 97860293378056) (lf 16443613405) (lf 16443613405))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 9150503880653881835548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 8265105220901695832128) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260681) (lf 93467883945996) (lf 3260681) (lf 3260681))) (node (node (lf 6510092321) (lf 1008918479804039244) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 1116998268757737516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429720636300764741676) (lf 9150566962934502342742) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391803) (lf 6567806583544469602324) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7748434233061047418900) (lf 90117)) (node (lf 1319057) (lf 981897981551394894) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1008916274136809516) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 122606955347976) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15944059559947) (lf 3162467) (lf 801734195918815274) (lf 15944059559947)) (node (lf 100617462112403) (lf 7084369458605781860368) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 8264961099116549947444) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 14093533240) (lf 14161207443)) (node (lf 138001394393259) (lf 6862972507520915324956) (lf 138001394393259) (lf 138001394393259)) (node (lf 104575551798932480008470554) (lf 8265060179407863906358) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058959936815292) (lf 97863514603528) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 51131384569877) (lf 918841538447507508) (lf 8707836088069808390212) (lf 51131384569877)) (node (lf 918844288368394372) (lf 963856087936303132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942183) (lf 9150566950839874437184) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 7453286323483111211020) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7748515297854340235284) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1080983770423492698) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 136347495596076) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 9396019212) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093899) (lf 3285391) (lf 115460130095146) (lf 112710479093899)) (node (lf 64325524299827) (lf 864770298930003984) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 8043645206227906461748) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 14765514844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 107764756545596) (lf 10537312403)) (node (lf 35738221912093) (lf 8043591149838238384156) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817037) (lf 9150449853951027707962) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 13153894408) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 107214598209590) (lf 13556842570) (lf 103914654638221)) (node (lf 127008023109831) (lf 819750793317302316) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 981894675970031688) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 7969840193544191967244) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 945837292588253204) (lf 1006706695)) (node (lf 59926403964941) (lf 9150287701274697891856) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 9150395804158429397038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1004411579963850794) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3424633) (lf 107764085456946) (lf 5301985295)) (node (lf 134702859460757) (lf 8265060158517142978576) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 9150503893848021368884) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477912) (lf 666609712007053320) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429642899) (lf 107214463729708) (lf 129754989428796) (lf 14429642899)) (node (lf 1564855) (lf 837755298235498524) (lf 1564855) (lf 1564855)) (node (lf 123709890977949) (lf 9150593969139103825978) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 1098993765584617480) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 900827140743299136) (lf 134155183489116) (lf 778273)) (node (lf 48933166948361) (lf 1008905279020367916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 1080976068271833164) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 111060070252556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3391835) (lf 12616957990) (lf 1138699)) (node (lf 1974447) (lf 783705505637187600) (lf 1974447) (lf 1974447)) (node (lf 63227623530515) (lf 8855337970971087274030) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306045013) (lf 122609103093816) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1224996691971784712) (lf 117660831105059) (lf 103361072824376) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 783712100156801052) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 7084387493895012302902) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846332125) (lf 882786895388639240) (lf 16846332125) (lf 16846332125))) (node (node (lf 6107144219) (lf 136352529055788) (lf 7748542345840383574084) (lf 6107144219)) (node (lf 680003) (lf 900805693018800156) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 9150503900445091135552) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675))) (node (node (lf 1564823) (lf 963880284506996808) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1008908577555300396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 981902372551442516) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 990868890815528972) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 882786895388934164) (lf 155655)) (node (lf 15100813457) (lf 117660831105108) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 963882476215304236) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 122608163454984) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3342691) (lf 909820588183715882) (lf 15944059559941)) (node (lf 102816619585683) (lf 8264961079325340647440) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 7527109350565335220276) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 1062972120760156228) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 15838576696) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 783712102706954268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 1116992771199762486) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153055660864929980) (lf 108856349229064) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85837127663781805736280084) (lf 981891933230809140) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1116978477548601372) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 7600977402648716738632) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 8707664920497642422284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 8707745989688981749780) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 1117024662070427760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 1117012562409111596) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 14965735462) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 3457393) (lf 134151828045866) (lf 112710479093893)) (node (lf 64325255864341) (lf 8855301925681393827856) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 7527172400960118521908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 852063) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147925125) (lf 927848736091652124) (lf 8707746011679214305340) (lf 12147925125)) (node (lf 12685107381) (lf 6863008536317934354460) (lf 12685107381) (lf 12685107381)) (node (lf 51133398229021) (lf 8265042167208377647162) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 1062957271447273480) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 878307492936286266) (lf 8707854105766852788298) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 963865983540641836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 8265105225299742343240) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9002857861673805905932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 990873288862040084) (lf 4765048839)) (node (lf 1351139264859291660) (lf 837748699420786704) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 131405532684431) (lf 837765193840148526) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 1004418177033715754) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 3539321) (lf 108863597101106) (lf 13892722831)) (node (lf 31339772796967) (lf 963849490866536464) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 9150512901047276126260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266875) (lf 882782497342062600) (lf 8255266875) (lf 8255266875))) (node (node (lf 14563860629) (lf 105557411594275) (lf 972880880585080892) (lf 14563860629)) (node (lf 11806208975238779568160) (lf 9150422815860589019164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305037) (lf 900825484228100160) (lf 15101305037) (lf 15101305037)) (node (lf 2105585) (lf 1098999263142838280) (lf 2105585) (lf 2105585))) (node (node (lf 778255) (lf 927848738507571264) (lf 8117540285406610391122) (lf 778255)) (node (lf 12101532535098123534344) (lf 900819985864507436) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 8265123241897275113548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 115458116829196) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5033517067) (lf 3178845) (lf 945863679390810150) (lf 5033517067)) (node (lf 1581201) (lf 9150368766067990708240) (lf 1581201) (lf 1581201)) (node (lf 102157552558725185994768402) (lf 927837186387722286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272185396) (lf 122609640030264) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1204243) (lf 878297594512916496) (lf 13153894456) (lf 1204243)) (node (lf 1405189058732695604) (lf 864776894657429532) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 136904298930391) (lf 7379562420672666271798) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846135485) (lf 990873288056143880) (lf 16846135485) (lf 16846135485))) (node (node (lf 10537361547) (lf 900827139535339566) (lf 115461874925636) (lf 10537361547)) (node (lf 1728707) (lf 9150485866255372320796) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 9150512907644345892928) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 891789696731234316) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 1117002666804314147) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 918839882200645676) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 1008926169741606996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 1098955282677825548) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 81370840236052) (lf 1138821)) (node (lf 417827) (lf 123158389325908) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 1117004865827602476) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1564680) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 3309929) (lf 103365502009386) (lf 42333143965709)) (node (lf 1089971177462849682) (lf 7379535378184181071888) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 46734814781461) (lf 8264979113515059462196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 13556768842) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 107212853051420) (lf 1098993765584617528) (lf 29139004465157)) (node (lf 35738222026805) (lf 9150368772665060474908) (lf 35738222026805) (lf 35738222026805)) (node (lf 120410684874907) (lf 7379562422871689527354) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 134148203675656) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 1080971125033140276) (lf 115462009143366) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 9150548916650155622428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 8265060189303468556360) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 972854491232010252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 8707773011286746021908) (lf 4630683653)) (node (lf 129204361715851) (lf 6715317483540607893520) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 7084360467899201519662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723052) (lf 778278) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918820095555379338) (lf 3424627) (lf 882803388063350834) (lf 918820095555379338)) (node (lf 12685058227) (lf 7896107262643771342864) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215052822) (lf 8265042163909842763828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 16375513183) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838659603) (lf 1008892084880695324) (lf 891816087292264508) (lf 5838659603)) (node (lf 12685058205) (lf 7600878299267658596380) (lf 12685058205) (lf 12685058205)) (node (lf 51132995575837) (lf 8265060181606887161914) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 13556596744) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 107214866645050) (lf 129756465823826) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 837768490630152236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 8855446071655795523656) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 7748515293456293724172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133315338247) (lf 3408215) (lf 93462246801446) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 79170474704912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 7379562416274619760686) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 3359103) (lf 129754318340146) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 1116971880478834704) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 1080962874132299828) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 972854491231649800) (lf 2056411) (lf 2056411))) (node (node (lf 118757994446996) (lf 112163272884268) (lf 8707854098070271393852) (lf 118757994446996)) (node (lf 11806492703664705568800) (lf 864776895999770652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1826911) (lf 8855337980866691924032) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 6567707499954620760076) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 981891934036115520) (lf 1098993765584797778) (lf 1319055)) (node (lf 118760746303684) (lf 1008906378532012076) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742763) (lf 1080977167783460942) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 129751768203276) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 13288128550) (lf 13624254603)) (node (lf 131954281660560) (lf 7379508356586416799760) (lf 131954281660560) (lf 131954281660560)) (node (lf 120410953375891) (lf 1080959575597416494) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 14966816828) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 864770297587589136) (lf 1062957271447273528) (lf 5570207763)) (node (lf 67623924883483) (lf 85767544471580) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885015) (lf 8265006136212335362102) (lf 16711885015) (lf 16711885015)) (node (lf 17248919773) (lf 103358119854088) (lf 17248919773) (lf 17248919773))) (node (node (lf 14698111123) (lf 107214061338670) (lf 129755526299716) (lf 14698111123)) (node (lf 97926681115943860034904130) (lf 8043699236229295472668) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890961569) (lf 1080969471202066496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 1098955282677284876) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 112163272949836) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 981890277923356716) (lf 120410282221707) (lf 120410282221707)) (node (lf 59930162339885) (lf 1117015860944044116) (lf 59930162339885) (lf 59930162339885)) (node (lf 3309881) (lf 9932423188) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 9002857866071852417044) (lf 1204359)) (node (lf 15302295684) (lf 1008923977362178134) (lf 15302295684) (lf 15302295684)) (node (lf 12249124504285601153036) (lf 1080977167783411756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 134153237331976) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 7748515309948968140842) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 9150422809263519252496) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 7527136372163099492404) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 1099000918181838922) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645553156114) (lf 878304192388087836) (lf 134148204068920) (lf 10182981059645553156114)) (node (lf 33539064504349) (lf 7379508363183486566428) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 7896071256936496496698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 972880879511109640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 900819985864613942) (lf 972886378143219782) (lf 121506572230797)) (node (lf 113812943986823) (lf 8855446047466539712540) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 8265069196502723313736) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7231970430594467725324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3490125) (lf 129752305074196) (lf 1220741)) (node (lf 128654538793098) (lf 7526974222785304559632) (lf 128654538793098) (lf 128654538793098)) (node (lf 8707854107422429315212) (lf 810743596075876398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952557) (lf 134155384815654) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973579) (lf 3309941) (lf 1098976173398360114) (lf 1140973579)) (node (lf 16443154611) (lf 9150485859658302554128) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415303) (lf 7896125296833490157620) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 1099000918718709842) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237127) (lf 1116999920441557020) (lf 115461338054716) (lf 1237127)) (node (lf 516151) (lf 7084387479601361141788) (lf 516151) (lf 516151)) (node (lf 12839352759550854397980) (lf 8265105217603160948794) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105473) (lf 851976) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 1080971125435793466) (lf 129756868477016) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 927840484519739436) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 8265069198701746569292) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 8707745985290935238668) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 108856349229094) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 6641611572038928285712) (lf 16040452239) (lf 16040452239)) (node (lf 63227757764691) (lf 9150449847353957941294) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 11946156082) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 3473791) (lf 909830483788398648) (lf 9346855575561)) (node (lf 135252682399894) (lf 8855419019271705673744) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526426882121) (lf 9150566944242804670516) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 1098955282677071880) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 119859854393388) (lf 7453376426261984362564) (lf 1269787)) (node (lf 1597507) (lf 8855301932278463594524) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 7896125303430559924288) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 81373255860236) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 1116999922857476160) (lf 9003074076237361938520) (lf 1269903)) (node (lf 14497161412) (lf 900822184887795756) (lf 14497161412) (lf 14497161412)) (node (lf 16846266603) (lf 8265123242996786741326) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 9002956940865608237068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3473761) (lf 852006) (lf 13624369291)) (node (lf 63225878437907) (lf 8043591143241168617488) (lf 63225878437907) (lf 63225878437907)) (node (lf 981902380672499858) (lf 7084369478396991160372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114357) (lf 1004413780731969604) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 108858631045176) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 1080949679992438812) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570696) (lf 8265042165009354391606) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443613373) (lf 882803388063301640) (lf 16443613373) (lf 16443613373))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 945863680867319876) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 7896134290838605381660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 8855401031261475225664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 7969759128750899150860) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 1080976073842098252) (lf 1319069) (lf 1319069)) (node (lf 8043708269824413548682) (lf 918844280247222316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177963) (lf 9150593984532266614870) (lf 16175177963) (lf 16175177963)) (node (lf 3473723) (lf 7231889370199221420052) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 801722104512135188) (lf 155653)) (node (lf 1581217) (lf 1008919579315667022) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 1080973869248479276) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177933) (lf 12818251784) (lf 16175177933) (lf 16175177933))) (node (node (lf 24740152582155) (lf 3195235) (lf 97867943788586) (lf 24740152582155)) (node (lf 133602945179827) (lf 7379517363785671557136) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 8855256909476329340980) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 1004418178778546244) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1008885487810928656) (lf 14496235576) (lf 12013756563)) (node (lf 102816351084699) (lf 7084333436405832597532) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 9150503894947532996662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058959936684220) (lf 1098976173398310920) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 51131384569869) (lf 927848737702264884) (lf 9002983993249698086980) (lf 51131384569869)) (node (lf 8412634141899923931268) (lf 981870486714220572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 8855446067257749012544) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 97865930522636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 873778601320824964) (lf 3342663) (lf 7969876226739257507860) (lf 873778601320824964)) (node (lf 1400875) (lf 1117012567442522202) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 1080981565829988396) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911023) (lf 14966423564) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 3375473) (lf 120957688315946) (lf 86321394720901)) (node (lf 64324987412501) (lf 7896071233846752313360) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 8265006135112823734324) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 14764728412) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 918820090991108124) (lf 7969876248729490063420) (lf 12147925139)) (node (lf 33538661785629) (lf 8264952078723155656732) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 7527172404258653405242) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 945863679390810120) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 981891933365026870) (lf 129755928952906) (lf 121506840682637)) (node (lf 118211393151111) (lf 837765192095219756) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 1008916274136907848) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 8117414146134136815628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 9002956945263654748180) (lf 1543577607)) (node (lf 59927477723149) (lf 783705503087034384) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339913230) (lf 819750795330633774) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 1004413778987139114) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 3449251) (lf 882803390479368242) (lf 9731956875)) (node (lf 16443154581) (lf 9150503874056812068880) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571270) (lf 927840484922605620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200461528) (lf 765688905285599240) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12282159239) (lf 107214597963820) (lf 134153036005436) (lf 12282159239)) (node (lf 1564847) (lf 8043618171436002656284) (lf 1564847) (lf 1564847)) (node (lf 14832853197) (lf 9150666026733141884986) (lf 14832853197) (lf 14832853197)) (node (lf 8657969217) (lf 118754235842568) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 918839882200645667) (lf 15838576744) (lf 221207)) (node (lf 57729259970569) (lf 1080962874132037676) (lf 57729259970569) (lf 57729259970569)) (node (lf 135255904018630) (lf 1117004865827668044) (lf 135255904018630) (lf 135255904018630)) (node (lf 3244331) (lf 8117477196528920117260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3473755) (lf 972880879511109670) (lf 2885787659)) (node (lf 12953444497) (lf 8043564121643404345360) (lf 12953444497) (lf 12953444497)) (node (lf 50033618214931) (lf 9150485876150976970798) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 1564728) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224996691971768328) (lf 119859854393379) (lf 1062952873400696888) (lf 1224996691971768328)) (node (lf 1405158271937331252) (lf 810733698323677212) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103972048137830297584173128) (lf 7379535399074901999670) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846332093) (lf 891794094777597960) (lf 16846332093) (lf 16846332093))) (node (node (lf 3959644179) (lf 878300895061114926) (lf 8117477227315245695044) (lf 3959644179)) (node (lf 1614019) (lf 8043681221830785957916) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 927847081992372288) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 76969572352012) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 981894683016511560) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1080966172666970156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 1008923970718318676) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 8707854071681992327180) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 9932570644) (lf 155659)) (node (lf 15101075617) (lf 119859854393428) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 981896874993221676) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 122608700391432) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740152582149) (lf 3178857) (lf 11408965674) (lf 24740152582149)) (node (lf 133603213631667) (lf 8855256889685120040976) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 7600896326860307644468) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798679) (lf 1099000917779185732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 16375513144) (lf 1220629)) (node (lf 9224227824150619963546) (lf 7895990175650529263644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 8855446061760190873654) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 458760) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 1008905279020367907) (lf 1062957271447568452) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 8043744272225569259548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 918844280784126024) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 846753699786588172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 9002893894868871446548) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 702640709660016656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1080987063388209196) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 122608700391462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3482023) (lf 8707836073776157229098) (lf 702640716170477700)) (node (lf 64325524299797) (lf 9150449830861283524624) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 7600959377255090946100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 1826920) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 9002893916859104002108) (lf 810733704834072708)) (node (lf 12685107357) (lf 7084369465202851627036) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767885) (lf 8855337977568157040698) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056383) (lf 1098986069003108360) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 900827140340645946) (lf 9003074068540780544074) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 1008901980485435436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443613413) (lf 9150548940839411433544) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 7305793435686459179020) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 9003001981259928535060) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 864770297587662864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 8264979110216524578862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 1004423674591936554) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3187075) (lf 891810589734125618) (lf 11745222795)) (node (lf 30239992635415) (lf 981863889644453904) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 963869282075836468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 891789696731021320) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563942549) (lf 105557613084716) (lf 8707836083671761879100) (lf 14563942549)) (node (lf 11806492703664705601592) (lf 7379562406379015110684) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304989) (lf 7896107289032050409536) (lf 15101304989) (lf 15101304989)) (node (lf 2105569) (lf 129749620686856) (lf 2105569) (lf 2105569))) (node (node (lf 86441664369572614215221262) (lf 105558753935395) (lf 9002984000946279481426) (lf 86441664369572614215221262)) (node (lf 12101532535098123517960) (lf 918834384642424876) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040712) (lf 9150593979034708475980) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391789) (lf 118756651761676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3244381) (lf 107759119400998) (lf 9597722763)) (node (lf 1974465) (lf 6715425569931664982032) (lf 1974465) (lf 1974465)) (node (lf 102158438020455122562727954) (lf 963865983540953134) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 134155384815672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1543675923) (lf 878300893047848976) (lf 945863679390810168) (lf 1543675923)) (node (lf 1531963) (lf 900805692213264412) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 7527136373262611120182) (lf 15101272279) (lf 15101272279)) (node (lf 17248985325) (lf 81370839941128) (lf 17248985325) (lf 17248985325))) (node (node (lf 12550643867) (lf 918841538044854318) (lf 118760409858116) (lf 12550643867)) (node (lf 1613893) (lf 7600977378459460927516) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695200) (lf 963875879145603136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9395552268) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1117002666804314179) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 927847081589604396) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 1080983764853276756) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 9003074034455920082956) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1098959680723943444) (lf 1204357)) (node (lf 1482885) (lf 131954482479188) (lf 1482885) (lf 1482885)) (node (lf 59928551661581) (lf 113255335444524) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 778248) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217707533) (lf 3342697) (lf 7969840210036866383914) (lf 42334217707533)) (node (lf 1089973376486105234) (lf 7527109330774125920272) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158293) (lf 8855274923874838855732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 14966931530) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509573) (lf 878297595318222876) (lf 1062970465587003448) (lf 46731190509573)) (node (lf 35738222026797) (lf 6715425576528734748700) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675210) (lf 7527136375461634375738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 882808885621522440) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186389) (lf 1116999922052169780) (lf 13288407110) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 8265123215508996046876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 8855355999663247949896) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 76972793724940) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 115458653700116) (lf 10000375941)) (node (lf 129205167022219) (lf 6862891436130552741904) (lf 129205167022219) (lf 129205167022219)) (node (lf 990904631520952460) (lf 7379508373079091216430) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723048) (lf 1826854) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095354028164) (lf 3178869) (lf 891810587452309554) (lf 918820095354028164)) (node (lf 103915996995733) (lf 8043681215233716191248) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8855337974269622157364) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 16376389748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691175943) (lf 1008892084880957468) (lf 111063291478076) (lf 3691175943)) (node (lf 864795044787683484) (lf 819740899725983772) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12839366271999406669900) (lf 1008908577555513402) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1958111) (lf 14093533192) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 963877535123947578) (lf 134154512400466) (lf 8117414157133615939732)) (node (lf 1646665) (lf 864790088797028396) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 9150593976835685220424) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 7969876222341210996748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338245) (lf 3424599) (lf 97860293378086) (lf 40133315338245)) (node (lf 11142328850567594819598) (lf 1008885487811002384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 7527136368864564609070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 3383707) (lf 134152364916786) (lf 13892968591)) (node (lf 104465887019158) (lf 8265105194513416765456) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426882133) (lf 1116991671688134708) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 990868890009567240) (lf 2056379) (lf 2056379))) (node (node (lf 14496743572) (lf 113262784528428) (lf 9003002003250161090620) (lf 14496743572)) (node (lf 12953559201) (lf 7896071240443822080028) (lf 12953559201) (lf 12953559201)) (node (lf 794719) (lf 9150485886046581620800) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 6936642381429482881036) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 1008913531800387648) (lf 9003002018643323879512) (lf 1564833)) (node (lf 13490503876) (lf 1080963973643681836) (lf 13490503876) (lf 13490503876)) (node (lf 7449960523) (lf 1117005965339295822) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 134149814779916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 1098987168514752550) (lf 11476787339)) (node (lf 1466419) (lf 7527082309176361648144) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1116988373153251374) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 105015977771068) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 864770297789153296) (lf 1098986069003108408) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 963856087935975452) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272265) (lf 8855301946572114755638) (lf 15101272265) (lf 15101272265)) (node (lf 17248919741) (lf 134148203528200) (lf 17248919741) (lf 17248919741))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 134153572876356) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 8265060165114212745244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 1116998268757901376) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 765688906225369100) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 963882483530252364) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 1008911876090232876) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144652) (lf 1117024657037197396) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326265) (lf 945837291111497748) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 7305793440084505690132) (lf 1597575)) (node (lf 30239724199943) (lf 1080981571400237142) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285601103884) (lf 1117005965339246636) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194287) (lf 134155384815624) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136196747268) (lf 3260781) (lf 9002893906963499352106) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 7379562399781945344016) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 7600923348458071916596) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 14093639762) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 864776894657355804) (lf 1099008059235991608) (lf 10182981059645083369476)) (node (lf 33539064438813) (lf 7527082315773431414812) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 8043645209526441345082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 990895278289027080) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 900827140072210486) (lf 9003074066341757288518) (lf 121508719730843)) (node (lf 127008023060679) (lf 9150593952646429409308) (lf 127008023060679) (lf 127008023060679)) (node (lf 1089999768121016514) (lf 8855365006862502707272) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326229) (lf 7453331359479384997900) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 134150351650836) (lf 13221666949)) (node (lf 128655344099466) (lf 702640712344371216) (lf 128655344099466) (lf 128655344099466)) (node (lf 1062970472097415308) (lf 8043591159733843034158) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 122606955462698) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973575) (lf 3342709) (lf 103366038880306) (lf 1140973575)) (node (lf 134702322573461) (lf 918813494458548240) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 8043699249423435006004) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477940) (lf 1099000919121363032) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1499287) (lf 107214061027372) (lf 118759872987196) (lf 1499287)) (node (lf 516143) (lf 7379535384781250838556) (lf 516143) (lf 516143)) (node (lf 12839366271999003951132) (lf 8265123232001670463546) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 8658034801) (lf 15838576648) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 1116999922454822970) (lf 134154915053656) (lf 270363)) (node (lf 57730333745223) (lf 98961684070444) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 963882476215369804) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 9002893890470824935436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989884648439812) (lf 3211609) (lf 458790) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 6862972500923845558288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834460741651) (lf 7527172397661583638574) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 1099000916571226162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 3506559) (lf 12616958008) (lf 18143082815497)) (node (lf 35737953558581) (lf 8855446040869469945872) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 8855446060660679245876) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 801722100888010760) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 123158389325868) (lf 108864805060676) (lf 1946378259)) (node (lf 565315) (lf 9150449837458353291292) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 8043699256020504772672) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 7748299120674179547148) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 918844288233209928) (lf 1098999263142936668) (lf 1564827)) (node (lf 1663051) (lf 918836583665713196) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8855419053356566134862) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 972854492306014220) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624500363) (lf 3490145) (lf 15838576678) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 8264952072126085890064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 7379517383576880857140) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 13154902084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 13556596792) (lf 12013707411)) (node (lf 103916399648939) (lf 1116978477548273692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 8855337975369133785142) (lf 1794139) (lf 1794139)) (node (lf 16443482301) (lf 891810587452260360) (lf 16443482301) (lf 16443482301))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 9002956971651933814852) (lf 1286173)) (node (lf 125907840344261) (lf 8043708243428550230044) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 9150548936441364922432) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 1117004870861127756) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 109956800512044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873101) (lf 8855446081551400173658) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506491) (lf 93468420816916) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 8707664924895688933396) (lf 286725)) (node (lf 1843361) (lf 1080977173353726030) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 1117002666804314156) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 14965735432) (lf 15906676941) (lf 15906676941))) (node (node (lf 42332338626571) (lf 3228003) (lf 846770192461004842) (lf 42332338626571)) (node (lf 102816485367955) (lf 7527091316375616405520) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610195) (lf 7084387492795500675124) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 1004421477313478724) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1008885487811190800) (lf 14764703800) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 7379481341585722294300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 1008906378532257846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058959399813308) (lf 103358120001544) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 85835946946058649289785356) (lf 107214463991860) (lf 990899677141106756) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 1008892084881096732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 8117369110137863028748) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3375433) (lf 8117450179329202356244) (lf 1089541)) (node (lf 32438747504683) (lf 1080987068958376032) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 1117010363385823276) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 9932890132) (lf 16040714415) (lf 16040714415))) (node (node (lf 112709673787525) (lf 3408241) (lf 11409358890) (lf 112709673787525)) (node (lf 33538930286613) (lf 8043645186436697161744) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 8855301945472603127860) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440295481) (lf 14967079004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312389) (lf 918820090991370268) (lf 8117450201319434911804) (lf 10537312389)) (node (lf 12953559227) (lf 8855247889082935050268) (lf 12953559227) (lf 12953559227)) (node (lf 51133398294605) (lf 900822185693216826) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 972885277557686280) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 1008913531129298998) (lf 134153975529546) (lf 121508719763613)) (node (lf 127007486173319) (lf 900815587817930796) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852630117) (lf 1080973869248577608) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 846753702739410956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 8117540251321749930004) (lf 2617319431)) (node (lf 1351112876580225036) (lf 810727101253910544) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 131405532717255) (lf 8264961095818015064110) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 11409285162) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 3473785) (lf 8707746006181656166450) (lf 9731956871)) (node (lf 1098981675319574676) (lf 8043708236831480463376) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 8043708256622689763380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 76969572139016) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 102259078152236) (lf 9002956967253887303740) (lf 14429642887)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 121510733389981) (lf 7527172407557188288576) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 1062968266563715080) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 918839882200670272) (lf 16375513192) (lf 221199)) (node (lf 57730333745161) (lf 1116991671687872556) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 8265105227498765598796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 8707773006888699510796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033271307) (lf 3490139) (lf 1098981670956531750) (lf 5033271307)) (node (lf 16174817455) (lf 8264925050528321617936) (lf 16174817455) (lf 16174817455)) (node (lf 63228026183699) (lf 918829987132964910) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724918087124272316500) (lf 778296) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956877) (lf 878287698908119056) (lf 1098981670956531768) (lf 9731956877)) (node (lf 1405189058262908980) (lf 819740897712635932) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691792317210438565960) (lf 8043618185729653817398) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846266589) (lf 9932275720) (lf 16846266589) (lf 16846266589))) (node (node (lf 6107389979) (lf 878301994572759086) (lf 8707773037675025088580) (lf 6107389979)) (node (lf 1630403) (lf 8265042150715703230492) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695256) (lf 8043708263219759530048) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 846753699786440716) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 1008916280780783688) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 1116994970222805036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1080981565829988436) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 9003001976861882023948) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 945837291111645204) (lf 77978150488493595035746308)) (node (lf 319523) (lf 123151745450019) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 1008918473160097836) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 122608834625544) (lf 7584211047) (lf 7584211047))) (node (node (lf 42332338626565) (lf 3211625) (lf 1062942977796014122) (lf 42332338626565)) (node (lf 837769598330101906) (lf 9150404794865009737744) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51132995624981) (lf 837768492375031860) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 13288333382) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 85764860043292) (lf 990907372917112888) (lf 29139004465171)) (node (lf 9224227823600260169882) (lf 8264925057125391384604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 9150593966940080570422) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 115454224302088) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663780156267462668) (lf 1008905279020490804) (lf 1098986069003403332) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848834) (lf 8265105201110486532124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 7896125307828606435400) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 882782497342423052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 891794097059708948) (lf 1409392645)) (node (lf 102816082649227) (lf 6420169578360718196752) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 1117015860944044076) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 122609103093798) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 9003074050948594499626) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 900818887158333492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66527500640313) (lf 15838576735) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 963877533110681628) (lf 108864268189756) (lf 1237015)) (node (lf 12953559221) (lf 7379517370382741323804) (lf 12953559221) (lf 12953559221)) (node (lf 53332555767837) (lf 9150485882748046737466) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 13288128520) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 918841538850160698) (lf 120960372670546) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 1116988373152940076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 8265123239698251857992) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 7453367388276404027404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 1062930883168501780) (lf 13355901063)) (node (lf 1351139265865949196) (lf 900799095143497744) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 999912930287337614) (lf 8855274920576303972398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 1099000916034355242) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 3219847) (lf 120958225186866) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1008885487811330064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 981883680853753908) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 9395339272) (lf 2056435) (lf 2056435))) (node (node (lf 10738647188) (lf 107215269134380) (lf 9002983988851651575868) (lf 10738647188)) (node (lf 96718788228421268288241696) (lf 7527136358968959959068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 14832738461) (lf 8043681241621995257920) (lf 14832738461) (lf 14832738461)) (node (lf 2105537) (lf 134148204068872) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 107215269298240) (lf 8707854110164899299410) (lf 1319067)) (node (lf 119310502125765) (lf 927841584031383596) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004680) (lf 981897974504915022) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440941) (lf 120955675049996) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10403029131) (lf 3277149) (lf 1062957271447273510) (lf 10403029131)) (node (lf 1974417) (lf 6862999522521609830416) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222074355730) (lf 981880382318870574) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724904574675183108148) (lf 12819333180) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 990899676335603768) (lf 1812111379)) (node (lf 33539064487979) (lf 918820090991181852) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043081) (lf 864791189650931766) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248985309) (lf 1062930883167813640) (lf 17248985309) (lf 17248985309))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 120959433146436) (lf 14698127515)) (node (lf 46734412161093) (lf 918820091528314908) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450662432) (lf 981890277923520576) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3482023) (lf 990868890009780236) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 1117002671837872200) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 105558753935404) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722662957) (lf 1117012562409111636) (lf 62129722662957) (lf 62129722662957)) (node (lf 3178809) (lf 801722100888158228) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7453331363877431509012) (lf 1597573)) (node (lf 1876149) (lf 136352529055828) (lf 1876149) (lf 1876149)) (node (lf 59929625468941) (lf 981897974504865836) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 1826824) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957888517) (lf 3178861) (lf 9002857878166480322602) (lf 24740957888517)) (node (lf 1089973376620322962) (lf 8264979093723850162192) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076869) (lf 9150422829054728552500) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 1098999263142838328) (lf 46732801187861)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 7600923351756606799930) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 891816085010481160) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 878307492667850806) (lf 129755660517446) (lf 121506572230805)) (node (lf 118211393167559) (lf 8855419025868775440412) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 9150503904843137646664) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 1062926485121597452) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3342667) (lf 120956211920916) (lf 1155205)) (node (lf 102266259726474) (lf 7084252365015470014480) (lf 102266259726474) (lf 102266259726474)) (node (lf 1062962225558880396) (lf 7527082325669036064814) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200706664) (lf 122609640030246) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 918820095555379332) (lf 3195253) (lf 11945836594) (lf 918820095555379332)) (node (lf 134702859460787) (lf 8265042144118633463824) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415315) (lf 9150485879449511854132) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 1004421478253002834) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 7748542341442337062972) (lf 5838921751)) (node (lf 532543) (lf 8264961085922410414108) (lf 532543) (lf 532543)) (node (lf 105180088500219139439820828) (lf 1080966172667183162) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958079) (lf 14496235528) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939724) (lf 981891933633462330) (lf 120960775323736) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 900818886352863276) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 9150666034429723279432) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 8117450174931155845132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3473751) (lf 11945787430) (lf 1188959098322862084)) (node (lf 11745452175) (lf 1080943082922672144) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 864786791604420654) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 9002956961756329164850) (lf 7600842263877932630150)) (node (lf 135252682399922) (lf 9150548910053085855760) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287348809) (lf 8265105214304626065460) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 76972793364488) (lf 16846315739) (lf 16846315739))) (node (node (lf 14496825494) (lf 13086916652) (lf 1098981670956892220) (lf 14496825494)) (node (lf 17248559293) (lf 8043645193033766928412) (lf 17248559293) (lf 17248559293)) (node (lf 778331) (lf 7600977398250670227520) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 7231790286609372577804) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1080971125838446656) (lf 1062968266563846232) (lf 1826977)) (node (lf 118760746303684) (lf 1116992771199516716) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 8043744299713359953998) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 8117513225325939146764) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 13556596774) (lf 13624270987)) (node (lf 32439284441139) (lf 7600869285471334072336) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361344659) (lf 9150593962542034059310) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662517) (lf 1098983325056270396) (lf 16443662517) (lf 16443662517))) (node (node (lf 82814444134824463330082835) (lf 878307490117713936) (lf 909835981346619448) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 981870486713892892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 7527172402059630149686) (lf 16711950553) (lf 16711950553)) (node (lf 17248788669) (lf 11408850952) (lf 17248788669) (lf 17248788669))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 7969939303522319876164) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 8855355975473992138780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 8043744292016778559552) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))) (node (node (lf 6509830161) (lf 981896882039767116) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 1080969471201902636) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 8265123247394833252438) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 1098959680723795988) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7453367392674450538516) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1117010368419266646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 123151745450028) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 1004384090159480844) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3309933) (lf 108863060230186) (lf 86321394720907)) (node (lf 64325255864371) (lf 7527136352371890192400) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 864790090139303988) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 14966997074) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 864776894858919964) (lf 7305793462074738245692) (lf 83418980840616371454885892)) (node (lf 35738221977645) (lf 7600869292068403839004) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 8265006138411358617658) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 103361072824328) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 918841538581725238) (lf 115462277578826) (lf 88521223348365)) (node (lf 118210990497927) (lf 9150666010240467468316) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 9150512912042392404040) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 103363488743436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3408207) (lf 7969939277134040809492) (lf 1613957)) (node (lf 33538124898317) (lf 8264843985735028801552) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 8264952088618760306734) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 882798991828877354) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3252619) (lf 7969840214434912895026) (lf 3154255887)) (node (lf 12685058197) (lf 7896125277042280857616) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164807) (lf 8265060178308352278580) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284696) (lf 1099000919389798492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1761431) (lf 98959536521251) (lf 120958896275516) (lf 1761431)) (node (lf 1581247) (lf 7527109337371195686940) (lf 1581247) (lf 1581247)) (node (lf 123709890977997) (lf 9150566947541339553850) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034785) (lf 16375513096) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 900825483422728227) (lf 14764802140) (lf 270359)) (node (lf 57729259986953) (lf 963869282075574316) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 981896874993287244) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 108861046964236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989885118226438) (lf 3277145) (lf 129749620293670) (lf 1188989885118226438)) (node (lf 1581231) (lf 7084333429808762830864) (lf 1581231) (lf 1581231)) (node (lf 63228026200147) (lf 900815588623450158) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 105015977410616) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 107212852977692) (lf 972880879511109688) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 9150593946049359642640) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 9150593965840568942644) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 81367618715656) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 131954482479148) (lf 7969885260326791331908) (lf 1946378251)) (node (lf 581699) (lf 7527172387765978988572) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 8265060184905422045248) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 927851487487967304) (lf 1099008059235991656) (lf 1826971)) (node (lf 50033081294923) (lf 927843783054671916) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 8855446074954330406990) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 8707836057283482812428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7453250302387237781643) (lf 3514795) (lf 16375513126) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 8855247882485865283600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 7527091336166825705524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443547829) (lf 13154115652) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 107212048072720) (lf 990902974870536248) (lf 14161191059)) (node (lf 103916399648923) (lf 6641611578635998052380) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 9150485880549023481910) (lf 51133398278219) (lf 51133398278219)) (node (lf 15906611389) (lf 11945787400) (lf 15906611389) (lf 15906611389))) (node (node (lf 33537050976269) (lf 878301994975412276) (lf 8117540277710028996676) (lf 33537050976269)) (node (lf 112713432342661) (lf 8265069172313467502620) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 8265123235300205346880) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 9002776796880513089548) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 113262784577614) (lf 12953329821) (lf 12953329821)) (node (lf 8634058123378647646346) (lf 963880277192015916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 9150593986731289870426) (lf 15906726093) (lf 15906726093)) (node (lf 3522875) (lf 7231925398996240449556) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p38221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ade2aa87430ad94ad62d385f8a5671f7c3c952b1a50a1d2439c52af86ce158c2b083b2a55b1d6495647df919a1f7a956c55d041a15f2955c2032553032c07452a7a54645cc952c5ab23914a8e2d385a922e905668b785ab238505560aa81d102b10b3e19d82ce80b300b41bb805925431dd4409529f805a00a47d85269866e49a294ec02d06ed4a6e1b3804d01aa0eca842c2110426421294cc07307f54a5e0b7816b07f511ce2398dcea52b23543ea529383aa079c07452918aaa15b40c4928f90ee4a3646887a0a5170814944c13f02ad4a1e92d883ca50b1b44367859c816f178431440b38166004c05b528380e60ff2940d28122e649dc8b05281a50210242038fd2a503469420a8fc2a4ff3cf42038f32a4fb071c070527b8da61524383527982c6141a93bc40f080e3ec23dbc56301aa1eda93ac07307fd49ce7918f3d082a3b3a938d27122e6104c7e952718822105c7d8526f9f9e470420a916ea4db15540fc92690ada49ae405887d90fe21f2934c1f906a5499e01a80270049499609e820502ad498e366816705ed49862af83410dbe1ce292fc65b02120a4a0ddc64b0b3a1a4c34041b98372073c0dd524b8b0e492c2fc525d854a12a4078811e8eeb233c3ba525980920172362c6d50e711b06362871f0d81495e0d780b4a4ab1d2c3805251882e17e2927c81d1021492e44b88cd11054926253866e8bef174c12185f6a47f07ec0a95237815a064c0cf81eaa46b0ddc917c5f9243f205444dc8bf11351f0690f87c0a4571a840a482d8905b20b490fc8cd1021484e2d5803309520dea8ffc59b0b1a41de2168388a0db1a840a484c88f33228c3cc50578bbe1674010823c906b1b4c28c47c380e202b23b4c55d0af91d861b485e900fa0ff210fc5a30eea1dec3b08769116e224c33685830b9d03e636e8308804f03ec07c81ea800f015405f80070f8600ac013821f0b6e48d4217903b04364714885829905720b1486991c9106a41f210fc02d0056009c10f902122e616c4875821b05320b1415c9175218620d48344f5f8fbe233445a48358d56487a3dad2370f69087e016922b005a00ac013902920da087a3e1d2131ebe16dc014802b004e086c7ad82c51faa3db42d19250800f02fc02a80c101b2001c92747b78c4e11423aec1ab03521c22385c5630c4e11521c1c36507051c26384871d0e15002615e91fe800f00ac003923f0eba1edc20184232062002492c8ff28f6f009c058807100e63fcc81885d10f863ff23aec5b7004e492410d840308460a6415c82c50eba168483f905d20ee415c35580090c8620d4334876911751d762d085bd24961ed43db875d0ec2223441785cf0012469c35590fc80130024001922ea47f00b4015923f2041490e09e814e8f87168400480030b7a492c3da87b70eba1d8444687c3105e173492185f107c948fe0168027247e086c162917524aa41a291fc5b5005a45d4016923f24ab16842de924b0f6a1d7444685cf0d5643aa3dfc56308a1087e10f821b058a463a10fc5b5231d001e015903924aa16dc91a84030846009c10d82b90012001c001800120f6468c884821f21a11db63b687bea46b009c92448238f7a21cc411506d84360ae483690f0843f0b2c2e883e524ae087a836c02704360a6400380050002431491a906ca4ab00b48b8524f817e015492a924ea46348c43e0525b91aa229292ac5b7005200ac0138f5f043649547ea82c51eb5496692592578f6e233c4175255805216849288f6ca4a7233441652518b7a492c3da875d111a173c3558f90a49f0154909c02d0052484c7af524d86ca0e2240ec75d1039492e00380010b7a0882924c3650b6e0e2291bc8cd1119484e9098f689ebf3d7c91b522986ca48a2923c8cd0f81491600f812ca487001c00185d30451490609f81eaa47f00b483447f58eda1fd2426c7ef05cd1d963b2884ca47b10ac1c4523b8b9e223e3b0888ea473173c2c18666a46f00a47b8481f8ec2207a917c5d107c9484e00080070b7a08843da875d111a00b4014802b004e3d5c7c7923704360a6491782c52426487a91bc59f0b6a173c909c6ab1f793e2641888bf10950e1e1b283869ebf00a4016802b004e001c00280011f12484c14c8f5f058a3e547f592358596190c10f827d0f6e233c3f052338bf220b4918c8cd112d48be7ab82b91f0148b646787b6a45716dc2d8918ca45316cc1c44f89a4263e2415c8f5ea44f03f409652258ed220d2911c7b7119e1f0a910c73d0d65487e003800105960b9c90d821ea43b23343da521b8f6a23343f747e38fc6486645f87c4a42f16f42e7521581fe04b2909c21b0b6e3ee2908c0e5241f21ec906c8ad0f15482e0a18147004948260a281410049481e09d813900494816369816f0a31480e05f80e28ee3157c1f5845086a30cdc1a8476f8c261d0c2ab80bf03ee15b443a887b0ee21dbc430878b1156141c070840f0c65480618c8d1895972b4c56784d9159547fe07e91fd8ca20a4a8fdc1d103b206da8fcc1fb23ef04f40ab51f582d605bc1ff5121882a44828f9c5a30d56199a8f8c7250e46065c0d081eaa3df47bc8f890b7054644328f8c2a9053643528f7d0bd21ba0a7c8a251ed83a6076c0db51eb8946122c8894f3187720f141e08f30a3d327dc8f3c45913e9478e01c91e2a3cb00d409651e388460e228f0c1f9069d) (ReplayFast.packedGroup 6 0x235c38d488991ba1c6a442c8d90e35220e469871a8c9322cc3244587910a161a3d9c8830b0d1ec644585868f5f22242c341cd8f6207323d6c7af03991eae3d981cc8f231eb40e6476b8f56073207bc79101ed003e3b5800e8ecf1d9c00747638ec6003a3afc75f001d1d6e3ad800ea6ab10f41ff5353807a493217dc33905f50bd619c82f485ef0ce417b42f986720be2282c5570a0912b62ac84ac8963156425844af8ab212ba259c559096511062ad8440888b156c22243e386c20f8a1f3c36107cd0f861b083e088db0d8c236456b8aaa15aa2b3c5550acd15a62aa8568a47b0d9491e533d8abe4cf299ac1f926694c6e1a0931a906b157c41a457d8aba15f2976c33f25d94c162ae9304a0ef0d9483b530386ca4c0a967c561259d4bbe1a092eea5c302a497052fd86d64bf29a8c1f7256d49a63a39268a58b175c962529786d24a5a94cc369253149d61b49274a4270d7490952638672498a941c369250547fe01c91fe81f30d0407c52058a92481212ec34504b911562b18454a3c70da48f1438586ca0e1228ac55f0a290e061b2838088030da420043fb86d20fea1fcc36907f1113e2b1844e889b158c22644538ac6114a16bc34305ad0b6e1a182da88f30dac23c430f86820c3a184c34106110c1e1a0830689030dac240447b86d611ea1d8c367076113362b084cc8997158426544c98ac2132216ac34305a90b661a182d887670d9c1d943af86ce0eba1d5c36707550eb61b383ac87fb0da41fe43ff86d20ffa23fc36b08fd13162b084c4898f15842634359867e0d622bcc55d0af11dc630d87708a3b157c28e45198abe146228bc55f0a2d146e2af851aa3eb0da48fa45778aba15da2bac55d0ae915ee2ae857aa65f13c499752f986d64be2836c56120d948ae1a1922aa69f00f4914534d838e061a9a5c16319b5414e7b2905f0486414a0cac19503d54d26019837890b321fc42c47eb918a1faa9a3c379228f206445d4ff781e2451a7f8cff11fed4d1612b934380ea08ea9a0c79b117548f62d7923ca67f17ec300859ca67b05dc41a533b8daa1b3c14b533981a20334012437986ba0de299bc3430d2e04f416c53358aaa1d1c2b5503fa07e121c250849d204541ae18b9330a07f40fc24a8491204940fe81f84a922ed3fd636985490e0911f61b5847c9fe33fc47fa84a920d53fc624a84911fe14cce19193318a5e4c32997c13f20e1062e0f8831702c2062a996c49522f145ee254849522f54ca639f8559263e1164430886311aa234443a88532652221a995c1610ab24c7c22c886110c62354468879f10a6062c994c1bf09614c9e39f84df0a5e3b54992c1f311021ea40c553238e7e137c76a81f311024c843d4c80f0f514c860c5824503114c360fc930ca63f059c36684590a094c76101814ea6371b541845319812249f40c4531784620c222b7c5550add4c562b0855d09f54c4e30c86170b393bae1a1813d05a93b8643c88c3918a230a76ac55503e614bc2b54ec39dc23b540c181851d853b56775817f1da93b867708ec903023c727e4c407082a3f22988d02d230a12248be530fa09a462c24991d0a57b1c7c3938700a28f0d74019811d257a0de223ec65b08f942065f38b5d16960c5457e50718ac21a741ce84ca9fef3fdc840849320e1406e80d9147092644b223ec10908f93d567d08f5509263e6a986c5550e8e15ac93583508a07058c22c8502a617276c18b89bca5eb0da42f4859c97cf4bd45fc831717cd4c262ae84f5040e1d342bc5077807241da185c34106154c1e0e781d9029d4c1627a82070af11f2640087c88713107c1c441e583ae07940a75303807e0e22980d2f725ff07ec0ec81b4a5fb03fc23f52fb852e0094117817506194be62af856108f109f6109827ca5ef07ec0a752f5863a0c8c69152f3971634e418b8d74a5e30dac07f847ca5df1b5418552ed8e9e0d62975c36b08f94ba62dd80490b9e4b9e02e889391261dee439877aa5cb080c0ab525b867e081419783588fab496c3ea52e3817e0952970c1fd065a153c96e430d86820c3296fc3410daa0c3296ec16d036d4b6e2f4807d04794b662da82bb04354b5e2d285cea5ab1894310859c86eb0d741ba519b84220194115457d8eae15f28c0caaf16be02445fd4fe59fca46041df915e8f83090c3e04fe5878a0eec8cd4fc595be02445ce4faf9f5e3f147db84071fc93f167d78fc5080a3eea7e3c3c50b4a0de27e2c40b1f5f3f1c7e284111f5d4b4e923877ea5a31c9c38e86c2a59f04fc26452cd86821934328830ea31310342049188a59700c496152c9839e07640a852c7868219343288308a58b0844035822aa58716a41bd47c1882a16a42e9835d04220194018822b0f820dea40cc87310314b060e781d902ad1e6e439879aa57f00dc10d52bd90361e76400879c8f430c5c0f88167067221d443b88d511a21fdc3d09263031609d408682c6a577045c0c5488789be15aa228c55d0196114242bc33f0eb208341ac47c58ab220f442188d5115a1e1442b80e1037e12ca3c5c7590af51a2e3a78706826307dc3a185550c260cf405f82ed10ea21ec46a88ad0f561f54469878b11564ae412a80e101c618cc31a82250b7a011c03280290ba6168411587c70f8a21cc45f8767110e1ee40078587044604c434581cd0e36056c363830ca573184c19e80bf04a5)) (q (ReplayFast.packedGroup 6 0x182c2225409978e4e4418881f7280a32a49c788030fee4e1428f87472812330c04a93d304c6310aa04d31f178e0cb464b939106224fe466d82630d9a059c6219407844e0be2a02c26d2721500e42a84b2a7234c7c9cd9390a7bf13b4944539b8e9a4eda9c8d31f0622337c1988ca903f24e149cd939119854e6e6708cdf263e0cc465481f906222f1c9ce8803252a0cb464b93df03fa02a49cd80e8a7bf338466f8a8106224c7c1988ca903f22f1c9c2851f0e864f7ca00cccb27f24ffe66d93fd8a4233529fcc6d302de4eb29efd39d101222ac40588450f1a184406084450c6618d49e880e30bde02347e353cf83f24e129b7c1f906224e129b5d36b0c654d2e12f8c42a63f4f3c670826f1502098c62180bf165209b465481f1178e024498f8cdf062203843c3928d27f6330c059934b26de3f3a9a5c54126964f7a9e7d31f19be2ca418893f91502098413593f1178e310c6548cc30be2184c9e753f9965207bc18893f919524e84405878d0f4e4ff4661809326de4efa9fed31f19be4fee3a6854b2797081c2bd537f911e226298fcb29062207cc98f8ce104da09bc1318bc719522a0462180910e8e4f4a98fc743165207cc188937f19864c7c540826104d60cd46218ca90daa184c9d093851016147c292884519b64f2c0bc8ccb0a36030c9fac3dd08854c7e594874326fe330c0f9831127ea147c2928cdb0da64fe46548bc701224c7a9fccb2904be0c9c5e38c43192e4fde04893e8a7eb2ca4188938d178d4fce01c8382a79f1d149e753f18e9a152c9d553ef83b620d29f6c27505ed4c7e19a93d127964c7a9f5d20f0add4fa605f822701c24ae49f3d2950f094f960f0814ea7c71b341ef8506a7c3030c22253df8a3e152c0c6809319854f7636f851ca71b07cc0489351271a21ec0e3920d01c14f6e1c693d98d1e04dc25953818c224e029ebc0c1088a0efc31a53d58b1a0a4a9e9c0bf27a30d449cb80e0a79f4e844588632a79b21843cf53cb87d605e428d53c982ce1b3417c535b831a4d6c07053c782ce141a9e2c12300490a2e14582d4a787074c0f08150a78304f416d53bfa4fa06329dec61d0c794eee2d78380a7734e5c1a853b7840215342bd53b582de146a9d9c61108854ec624a916aa75f076c074537ba6f64e129d6c3eb0a354eae105857aa71b07cc9c653a987d61eda9d3c1f70182184431988af10fa21142b78445099e0e2c1e953a587d64e8e0bc86df0a3518de39784ca8c6318dc3878630a74307c49ce539f83f24e4a9bfc31103e614c42b6938510ee32a4946937ea73b1d141a8539b8172032462186132733089c12953978f1a202a9cac1f90e8e0d4440287cd048e092420b9384a7274e149c8c52d19a9093e1a8824f0fa220229c7c74706a14e369a8938ba51e06329c4c87d0fb94e1e0b1818ca70b1d1c1a89383a4d615b29c0c0c108854dfe1938bc7192e02649bec16103194dee2978cd4a6f301cc05a5377831a4a3c2b653758da6146a9b9c611071a1112458c80d11614dc610384f50ed14dbe2998cd4a6db02642f8824ea6d74d8c2b7536989ba33529b3c4590a094d962b6936390fa22ba9b0c83d0f094d7e071935da58618d29add20d0f494d663b28816a6af21e442a84b0a65707840ab5329a6a24c8e90780e2a63f0304665531990321eba98bc88310e94c4603a807d0f7d48460fb8095242215b2974c7670f5d4b8e9089350839b073444452cb81c218cc961c78f11614a7630d8452a523186c31e5279872e132a938c0c101c549be3ff8880a4db042432d8294a4bb004400d812c82630d0409852518a524caa924c1ef263148de01a92368f4314943d0523586ba48d291cc5a324711dbe291876ea3c31a1c99451898a5e4c8a7e3c3bf25d123760f9929080b30d7402c48dba07e4c42281c5570a05221e39f888691b3169c92448d78b4e494246ac33724d9234e938926e91a3155c98f48cf868a4c5a466c40f2311231620a92ca917f00b47e3438986d20e2245cc33d25c51e2e2ae878a91670d7496148ad86ba4a7243fc55724f121ce019925c86a70cdc1a94253867a094a115c211045508b6108822c8453084411443e986c20fa2433c1f5240515b62aa856c871f0d7c1c7439586be0e52168c33b05a1088e10782228443083c1104255867a09521f2c36107c90b4e19d82d284ff084c13f480f866e47821a7c337069d0d3619b834c86970cdc1a5437786ba0dda1b9c35d06e50dee1ae837a87230d7c1c8439386be0e4a234c36308d111be1b1846e88d70d8c23545078aae141a221c55b08851eae40787aa81ef203c07b480d901e20323ffc80f0ffd1e3e407878e839b21fc0e647a790fe1e9a41dc87f1075211643f8844900321fc433478d90fe1e32007c801001d1e0e40087828efb20043be476790e61d9a438c87310e122ae45688aa908722b4421482b915a20aa3edc8ad0fb51f4645687d08c93231432447e7918a1f9a42ac8c510a920a6462882890c72344431484f91a2213a41cc8d110711fe646887f88f9b23443e6488391aa220a3b5c8d50ed5218646a886090a32354428483d91aa20f23fbc8d50fed1fa646a87e89147228c45c486f914621ba42fc8a310bd1fc645187f090db22fc4364831917e20c23c0c8bf0f012176467885c8f6723343d9475b919a1d6a424c8cd10911c6e46d871a9117) (q (ReplayFast.packedGroup 6 0x521e139948583fe0cc4976538f83f2089c18a86cd02ce4e3c17c87f91009520e03894818bbe08eaa3fc613062a089c12687cb0fa24a54404825303824e72a1cc32d287151f60fc938ea7f315149fc547b82da4bba547c2dd151d51e63288680a8ef07d495c8745252a200c1a9547582c614a495d547383b64d14186539f8d9a4e7a3fec1610d9a149417c87fd03194efe0f7878d0f4e4efaa38d20f01c151463a181f728a11d8e3b1876508d91eb63d680e0a8db51b40b9828ea8df011c111546da4be0a4432c8518a8d7110ca30c84310f5514e13b9262a89303f414754478292132aa22c13f099550ee1b583690a2d4e7e11392b9273e0be2a17c227257150b634782ce87e70fcc0bb851aa75b0fac9d6542581224b2aa01d403108150369b080e2a75b1c74390851b03b61efa3fec7a70ff94e7e3fc87d6a6f7011c2de92e8a69700d4056531f827e49e2943c1630a0933860ed851a99bf059417b47c78456011c3b387c699b7223c4094ccb86825092661c32328b532de2f487be9953170c1d84c978da64eb25e3c75727952ca63ab937095030e6c22749958c0a18f2132c4f5255908265408b2904124e6c66f8a8104ca02a466180e7014a027c9a58ca9178e07f498f89950be232dc6658315192e0d040b692ef25be33842918cdb0abe4814a2281ea99c347042ef8cd584c208ea665ca81041209940548cc3269632a49cd939f19bd32de540820904ca02a46618bc70be24d2c654939b19be1d1c0fc80e70102147c2a4856d19b621dc43d88391156106c31983dd07be182c3df8cca84cb2a041328b2984de3382132c2092736337c3a18bc7150207f498f80e9255202e48f68ccb0a9e15246618cdb0be24a1a104cb29263e4dec6618bc70412099466f874d19aa4d2c654832326e232dc1b793f32245099654081f3289232a4138826519c108265e3937b19862ca404c8a81263e3e7c1918ca904124bb2132ca8103e609929ffc74d26e14dee5948a81178e4dec1919446a727162c2cb8680a6f72ca454093f119be07cc9a5937b19514d2e1358a80988716c410d4a8195022f1ca06939b19be07dca308ca92696330c621816f02da336c64b8523062a4e12621d34b281a51846548c4327fe2f1c98f9393062a325c36a830d00e202c401a940183f606d29fec85510f14e4e540940d2736337c0fb946119524d2c9c98cc2a6975184654940d178e500418a8c970daa50b4670816d269650349cd8cdf28c232a43a393ff01022a040fb943b28a650eca178cdb281a4e6c66f8c4327fa4702a1dd461263e2f1c6549401062a325c36a830b27fe50340558c430bda4b64384542f978e51846549401062a325c36a8c4327fe0204540940d2736337c0fb93f90a36332c1ee86110182504c2215401a81a4e6c66f946119521d1c62193ff01022a040fb938527a20304a00534ba81a4e6c66f946119521d1c62193ff01022a040fb942f04e5310e9ff8081150250349cd8cdf178e147c621943b269632a29ffd31f281a2f1ca308ca927fe3e7c18a8c97188607ec96e53ffa81a07ec98f8bc7281a4e6c66f8a8103ee51846548c430372025466193ff270a091401d91c10c0e086a621d40d2736337c3a38a8103ee2f1c98f851f0a9e15249c2856d19860c5443d8095192e4834a1d816d0daa0c340708c43046208bc06083ff0f6e332aa30d31f281a07fc9765455844a0c32a06cbc715024c7c59481ef01225154670874b28c232a41918f9f01661814a068cdf0a9651a638394638e5218f2a06d40d27095186a309455978e2a04594809103de4c7c3159463195209cc19187451f3e4f4405981c728aa516c66f851f28cf1d349e554658a9615eaa31c25f0e9e2f1c5408b29012207bc98f8c43017e4fa40708c970f0a4a5495c822525be073c1ac546184da3382a2fd20f282151764318876a8b70d440c687a71015515654081ef27a24e14060852528aa332aa2cc0c101c1515e2da8680a8ab4ea466d545388521edc66594518c220304965544f87ba1edaa26c13f0999512e32a86a2a89314c41919384a88f09ac6545445a412497aa21c16902d60092132c7430a6215b443d88ab04ca310c5e38613288317c4319543f862a5012a1ec64f25e14a1e30883df250d1eb690687aca50f18cc9438442907f218c41f543b83ee4c7c05f80e10f0a483494a887b0ada1c3c1298225044e325ca1cc16d25bd4ffe0db816f27fd50de21d85b30d01507e30980bf10ea21ec94a920d11564ae4a0f80e08edf059c366876ea86b1c7c3938706a8671e0c45054318e9a1b54383542f8e962f1c98f8c4327a60c5464b816d0daa4b7c38380710bf608eaa16c74b263e153c3028706a8571a6439c542987be509e30a8442a84b1b6418594238caa1ce2a10c61504a5507e1218632a83b00ec10d541b901621f42b754198da615043835417817e184c965541582c20c5c0c65413a6c20382a08c0bf01c1503e397825ca81b4c7c28f85250e0e1b4c66d540b906a497c97754098eae15ea9dbc5df04714e461b79160a6d316cc1c3531fa72209bc98f52418ac2490298fd391263e4da43ab93b6a80b07d404a93d0a6d32a049b48cde905720ac43d53c5824e4f129b4d40519521d1c0fb8311271e202c43e856f099e21149c8874b178e502466580c127a202549b48cc3196e18141ec863d0716) (ReplayFast.packedGroup 6 0x26eadf8e292b6a3ab409a809b03d316942d181d7ab263a3209ac0310052383204dd5bf1c525704ada9587262a20443ef95c50136102474a409bab7e38a498a881b0f061be4ae0851f0e561c8c2ae856103ae077c398855f2afe560404d830b1816303c6068bdd0d7a0d647228c1317d613643d0933481374c5440d86f92b0e56d4ae088110fbe5714409888f102e228c040872b03d21c8c0eb81df2afe16c4ac0830b05320d6407487831c8a1cc4395865d06ba3ab439a81e90ac2154c2b185ff0c0a09cc12e823d20ae018c00c85b90b8a026c1d683b525ae173439e8e59039a04d472886ab1cb9073675d86ab1cd504d610981ef0fbe03d4323800f04fa09fc3d980bd067604d434486cb02c217540e64e599d2e3a6c72c86472a39391604e94e500c6019c72295cb8bbe08f2ae2ce851cae03d432395810532398413e82cb1c594c56ada95871d021be47434ebd86ee3ade1e28e169d0f3adc7438e9709223a6a743cead0e461cc435e8e869d6f56c474a4e8788123adc1bb8e87076a4c5275bc40907820dda74cc1f90e8e0d4c93593349d0f3a1c74c8ebd1d6e1244ad855858dfa5612233c75b08ce1ecaadfd5bf1c5137be6f78df30a4a2e2aadfd5871d3e56fc75395c5091a3ad2ae2d5bf1d4e3a5427f95c52b7e3ab475a86ab1cd157261e294f8a7d703040fb93eb01c5571e2de8e2ca47748ec45b55c58e461cc435e855f1bdd570e07e8294ab8316c4a444e398b7a38e2adfd5931c5156f69b18632ab7716d4160821aab73194407e82bd052956de212957a910b1ac44618884ab0b41dc2ae81d703be157c9a79584a9e700e42d794f2a55f164c95743e79dc21ad2001c4070ba2212c3b28831102e0f9c00188b2ab6b10acad9c5af26a556c6204837aab5f164c14948d78486235aad6c1ad0aa156ae2af85632b5301f42f48400ab4f194414a55a3883e568aad2c0190159568e2af856307f60fe4009858b249956862da92beab3f15842af856307560eb42c880190801567617e8334ab37564c380559988260deaacbc013080150860619420ab2b10340c08b70ab2700eca85559183e656242b6558f89ce563642e8812ab171d0c9a89589a6c618d2448c8a31121561e2b0855f2b054be632792f8ab0b06c42a8558381fe11eaac0c5b1283955fe2d8957d857e5072abdc55f0ac655e62ee83f8aaef1b7c0bc830caaeb3b84359557386564bbaab8c7510d851b163a586c4a56703c432182a5023a4acc13f4cdb99b61732ab7d49925d54ebe0e793aeaadb012c110551380ce1034a89446d8b0a11b2322c6450c8e0bdaab5c597047955a6397863caacf0bf411e55658da61452ab1c79b117619baab0c5df0c11557e2ee83fcaabb17a41ff555b8b7a011c110555985fa0a521f2c0670ba20f92aabc5bb077e01241c9519b8ba6090c8cd55558daa1c0aaa9c5bd28dd55462dd83bf0b9d0f9620783e4aa9f04fc263554d882a0ddaaa5c7270e3e552633f8702aa8f01ec03e830ca9431a84a50554580320ff2919c0670ba2103c91983e4aa870af4a3c5525806a549409655418a124bf2a9fc7470ad954f63a0834f11961acaa2dc1f128b554ee0788118801b003413f48cb901a232aa9cc7410d66232c4068352aa6f1044459476d8eda206aa9ac58304f91e7640d879d023954ce1478291002a54c62c6821aaa5f22d4334552d8e5a1c0aa95c015003e02c2a94c0190161549e00a9525803e02d2a91c4952a431904337551f89660e2c229551d892219baa8dc04700b954661e2805caa2f1cf4a0b55158d5619b246bc5d311ad544e27f83e6aa231abc2e754db8e6e1c94a6d550f8b761732a86c64f25d553e601694f8aa1716d4162821aaa131dec92c55078cf61af2a82c5890b221822a81c02d24b1540628484789fef1c9439986bc9c3712a47fb4e059c361aac70254ff8d560822a7ed4f906ed53ee3158272a9f3206c3be805ca9ef174c3d954f5802a49321c7c5bb071d41de2d99076a9e710bc92654f18212196c14b4385885e0e12a77c1e303aa053aa76c341068a5382a75c341068a4eda9a0c11d268219b2a74c5b1257d539e2da821aa9cb019404e54e383564792a70c071046d537e2d7842b07010e561df85bb00920e52a6ec3b90b764b5aa6dc63d29b30d1419f8272a9af12d497854d58c8619b2a69c64f25f94d5e252849326ae4cd2a68d20f2959533e3098632a99b1d149e8c1f527a1532e2c983af299311d426654238cb2508aa63c75727555316103813f0af21c7c26554c38d0e136c35854c18c2618d2a13c0c3284d52fe09f8150a8d707dc060946b0add52f605481fd036d0dd6023802d00ba4a841ba54bb82f21b7c28c54b9818a031c01254658e9a5192a5bd39706a51e2e106878aa96b148c1ef91a0a967082c3b454b18e8e52b2a57c1f728b152b60fb856ea9571a3c09b82d0a953526401254a7a412009414182d8a4cf01c493354a583e6058c292938ba71615aa3fec1f30ff9477ea5291190d5a477aa52c6a90d5e4472a51d2db0a3a01e40b9823d0b320092a50c1490999527e34386b2a93b05a40d8549b9f5e23348b2841523555266083810303d5525e0db92dd02d608f2a4ac34102da07aaa49c16d061952460fe80a9018e03a265bc23b0c3e32daa47c627291b0354229542d826e50b2a45c315044e4f22a44c2b92839)))) (q (q (ReplayFast.packedGroup 6 0x3fb29c2c30d292605d405a5357805a0f14023955b113e016a98cccdb06ed4c560788e02a5f34be4ab7530389a24d5a91ac5a924693a7e34c8e9ea5c7168ca8a4e1d8a423872957c2ad2a4547860fa93d29d6313648f04e61893a3ac272ece611cb939460f98e509c7b07dc71e4e1f8a4a387a92dc0312b611b161a086c4a45f00c4acc521f840a053a902c0c3285147ce0b393e2a0af07d4a084f2f83ee4e12281c5290a05221e2aa88868453090c1144f21828a0b6a760c32327413afe34c94c89d7b13b4a624c978a8a325a75dc20727bd233e36e88ce918b0d7446248bf86ba22fa407c747101d018e08680629d73032c94e4eb78e9e496a2afc55f24093ad62dd85bd20e507362d281cc845301942e982289d6316ac1e183789d5b14241ff4ea7807606b415f812c9d3f166c9058025073e132a74dc02702593a5e35094469d2b1a241674e8d82de1462745c72f0e5219749894e89809e0eb2743c01b0286532a742c5e108013a062e083ae9cf701340f5444181821102739c1fd018e07aa736c4a30952412a735ce6b1cda39841df91709cdb39747914e6b9cd639747904e6b9cc24572734d1990772471a731c5bd044139861e283bb2329397679d83b91e5d3966a1182949caf158c06581ea9ca314942b54e0f89b2383a727c86d1095393663b80bf15bd0abe13b82ae9c9717a403e854f0a920ffa724c6110182202c404878d108a22ac9eb80e29c8b187c2ce4e438a7e0fac9d6857b039e074c28d8e418e521efa71ec0bf28e24d42661c1f30e8e330a46ac74711a938ee0608611088938e603d851107fd38be038823c9c5b1c8439487009c571d2435d4e298daa0a04195830b03b20b520ffc1ff06b13896308958a9c3f058c70b4e1d89a22344a2e85689c2f07cc0c64e1183e25052707c73f293d383623d858d29e9381e2db93029c07190c13e4c2b8e7e5292236c4ff08da544a395c5b7007e1caa613c01b052525863ba8794913f48743b9481b808e173c3da82208f8301c411d43858b5e00e41c2409b80720e1a031c063013615742af81ab0f8210c42a847c18136018c0d5855d0abe1544ac98ead00c6026c3e0881b0806561c44f8e9f0c823ad244fceb71d6a561c7348e9f09220dcc40b88a323e5206e2168e808f8316842d285a31d163b04216958480c7018c712472b879e0e1a391c1f725c504d610885a129ed026e39587230136566c09a478381fa0ae49ea94888e63011c0efd4f91159075e149830e826b026c09a872b0e461c0209ac09b00c6387c39587232b420b04383409b80c638a409a82c5013504d6abf872b0e461c1204dd4e91c49018e04d95ab03ae55ec2108e29026a39242af85630bba1004031957b0842100cadb8ead1d4e3a04abf8e071ce6206c3c1823f030a02720ebce291d5a3ac404d873103ae561cad587c103be258444f8e4a92c356ac3209593113e393a0efd5870e56077c74286410c8e3a3472b86fd061a56e23e0ce810b4256ac0188415113e1f043528c2706ee380c71e881b0d561df4727925900ba16d416286811c860104957489f882a00c42d08ebd0ba6090c20a922e8f8316843e095931c9d1f06ac38e4b06ba124446288171146199a0ebc7311d5a1684ad5889f03ae3934720835d2b0e392c24588c5102e204c451888f0f82190433347c1ab563ab470792d729ba0ed4acf8e4283af1cc4756958712c2075c75687312b0e258470785a11856383431f95931d76122c32387c11cba0bb407e82b90529383e75685bd2b2638ea706c41506ba174c1218211249530aeac98ebe92c3174c10885a118560d744b08e391d7212443209319118930ae2e982430422168474295c718563a2244fc7311d5a1684ad595872b26227c7208e852b8e3a2474682110486174c615c363082e1904925489fab56309c44f8e4f0d5638f2613c3b507720f14acf8e0e913f174c12184150062227a4b0c35d0946235c90f88c4913f168491a4731ab261cac39195a30e0111960148fc6839b0f14456409b9c521194ac98e111c52026c0e68eb10ba2561c44f84651c1a105470e8ead0b4248bc74344659c52026c0e6889f0076387475895871d5a385c1b080670ba238ac742950b1d5a571c2d087230ac21cc42af8e8d0c82398435e86ab184e30ac4b084650f62003c0238e2c9c573ab40e6809b1d62103c2e88e1d0b420f1491a4e178b4239ec20a83c5115a206c3be951b1c5d227e70e8eb11d5a385c74a803b0b6e493420185a10ba217e444f877b1c5538de16282bf0e0538ae01d85b7070e0ed4a8d8e349c3b00a470b4e0baa620a4a703c5a51d79073604d81cd1d611f9602395c8839b091471481cd1ce616e615f85b72839073671495bf0136091404081cc8aa71a2444141e99716024456941cd8aba157c73984372b59026e71495bf2b6a026c09a8ead2b6a07a4ac3872b03be1cc42a9803b2afe16c4ac0950b29120a64743865d0616204440b8813243a228c44781cd1cda397471d8e1d0b070b2caa941cd9d5a56d40f495870b06073435584911cc638ac7038409078a0dd22c1cead0b721f941e292d70b0616f433684911c6d1f96705823f1c0516e675687350ac21cc42b185df20ae08f42dc85c50032173c1da83ac8bab16f42e64553ab6a561c73d836100ce3a142d894891cae57147168e0d042603d43f280470ecd) (q (ReplayFast.packedGroup 6 0xe6cb1856af840659d4a5c80e8ad575a7c05080a7240d51ce1959472ad435a845a3831515f151ce13085d90e5251ccb5596ad886203a2b55c7290e420cacb54c70505765612b53c7210e5e541ab52c8b127395a8e191831717c95a86191831717c5561698d958525dd5a7e0e881e101d15a760a79657025602d2a45cb65167a2c1ca458aecad3734cc1138c6897331a1c25643d386ce0d941e94b4b90021e9cb4d8b8116962de48f98b98ad3734fc0c65699840e1c842768768a937102487e4e0f8e7e13647708e0ea6ef07640f0807f240d459e0e282f69f5f07dc9bb48cd9f5e526c46684170826459a9bbc0930a624ddab4bc54b08794ed61ef8fc28097012c1115071a0e216722a1c5432769436e86c90e5080e436ab4ac5272c39527eb15965d0d01232e465949ead2713b40a95691a2121aa488651bda20a46e68de86ab23715a3e0fc856eab5714bcad553838e8e4e0a98fc4f1263d5a36084847eaaf715043804a8fa01a0a8485b4a6d94da55ec5564a6d951e0b8c1708a6c951f2a3c104568b82524bdab44c1cf0af55a1e1d28050ad0b0e6c0285683a21a403415690dcad03058470b482b8636344a1e5c82b079559fe1d8844eacfb1d041a7567586ce59d2b3dc5c1076559e6204902aacef32846438ca311a2327ab3ac3692c4e59ce065844eace31cfc3a08d84acdf14946c154a7818e0142790cf21294d59b6b3683c1078e3c52b36d12907863c7ab35d14b224a0f1478d56698a4a14bc6d156678a5235fa79bcf3722da0f148dc5665803e0a52b31c5c1075559762c4965cacc30064008920900a150b6a1682771a3d33fe1718cfeac8f1d043a28db69afb35f4b2384db09aa352ab2fc4e309b23532b2ec58b0c5134fe0b181611a7d596e2d48058a9531cdc39a872f00a213341b594a8ac4f1654b1356598bc20ff2b2bc7370e6a5956037806d03d5594e008801301ad594602683ae9fcb1a1c1c68fe50965178e2f1823aac9f09dca16564d87aa0f6c27883b2ac9701e40f5564989e25112b23cd5509a635d26becd7d1a9a13846b65631a40e58c4012557589be55d2b22c1292601590e0c980b485b30a04ab981d905b15906008801901693b4e1e28ed2ac7f2c643328b52a62f155498b8e50abeb57d42b555138bc608e28d2c3df23490abe0b08665022e0abca898186a4df07cc0b095c524de0bd2b1ec0370f8558ee39487210e0610c438256398a622372b1bc6770cb958d61c6856f28c24f82b19c14f024a04aca5c5631824a053ab17c4710cb958b6abb8550ab570b8cad5562b8b26165c314561d8ab647cc366961c92b30dac1b394a112b158a6b148ae5062e2ecab14c32106262ba2ac2c17504751e46ac28790ac471ca4397828d2c460b62b13c5990c5158960b0831b2575588e0ec830eac4305b419482810615587e2f187c0ac3b218c44553d58bb21822722c6231c8944e6144830aa25744e49ea912aac37005c01080b4ac33199408b80931ec556de16e95b6ac2f172ca0a56158e421cbc27c86c2ac270dac1b384c4ac230dac32d859cac1f258c2ce495d92ba1672a0ac2e12829583614282d6ac171b340b38504a8070304a0156098c9e1a02b03c16f08fd581604c8e10ac0705bc0d9560183e628daabac73f0cca14b4aba55ff8a8a146a9c1c1f906424e0a1f3c689282a09dc1f388c1037e1fa474a55fd83e657f270bce170ad157f62b4887701324a3470f55d98996576426255fba5d61472afcd1f3107e4812afbc0992b9d57d643b8099251a573aa01c137071a1a3ca015575aaea159aaf9c549276957c639f856eabdf024c57655ed850248aa853d0a7078a4262af5c20d28c957a609b84b0abcf1bfc3c555e58e421cbc35e5325a64a15b270bd28f1c2d578e7e886ab1fa957867678fd1078a3ec2aefc327065e0a52a01d4030889459629383df22c957761708c30abb70f7c8cf55d9828611faaebc36f0a663eda734ce6922e957561409572aba7026429895ce80b7016cae8c7750ebd573e0f9937d863a4df2ae6c51b0a2a05cc97555c7863e511a9c1c5312706203aae2c7430add57063a185668c5f172c31755bf8a82146a168c7eb05a156de19094469fcb07242224f279fca3c9aad8c32516b518be271862eab3f567c79e462f8e8618bc2b755ad819601bc0398e572a3a113aad5c321298956960bc817108fd05260a482daab471244851559fa2e60eec8cb556d8b7e55b2acdd0eb1e1a0eec87c509fa132427c1dd8ef6aa2b0414a8a41bd913e556a0c8d49908fd063e0c781bd0321552639487212a9156660b09587822e4c9aac2c7eb1d2955ee54182df14e155be6fa8d7305c23422aacc2b72ab154c688c8f11078a43caa7cc06f29f1548e39f83e6a54315143804f4582f20c3a798d2a100c11ed63da85cc9e4f3d147988f26aa3b013c25e83b0aa2b0bfc14a55138fce1e8aa85d0291cda4142a6ec0112b492f5ea6e8bd705ba2fe2a7cc1990159511e0fc9446a9ef13b4a22482b905615baa7ac3010479537616f82e31791532e07e8292a99306bc05954c5a66a49ac40754478e8e506c40751db8d56476a98bc6cd262d50a600f80ac87cf138c1f3856ea82b1a2435a4ee19dc215ba9f1c42725054f7e46188a88c5f21ec455862ea7af20640e64f9d9f3a101c7cd53d588123ea29e9c071016146b68c891ad0812) (ReplayFast.packedGroup 6 0x1132900c64f08f12f869009709177a0c4c5f05709863e0c54647520197de480464f57078b961ad2828d051231d5c1630896d6a7734ee4072570392a20092b80d3df0c695bfe1d596fd876201343df56fb807a0e0a8b3c5e507f10b3e40388030fd61fdc8b382cead7b1cf4b5e541b8e8207e493484e328350486a109427108a1f7208dc20709ee1d4c3b440058242001408d55918e865642b7cc4a509263f5ab7bc3672ded5b36297852116ad59c687583c122114abe2d392ae9d631484758560d8daa5b32af9c73d2ce156fe36995bea7c318549f04e878d323a1a730c02d1cc151ee34d960c9d7f1b4caf941498d4205226d6c1431d7d36ae196947a88cf0d8c2334da19b4236ac6da84d11b5933f667e95c4adef17042ce56f5a2163e4420a90eaade7090c84656f18e7e15aab77c4131f2136ae6d084df1b5536866d28da909b236829bcc42726f15bae50e8a2308b22852b64cbeb2d922bba1ded6eb22ba0ef48b856eda2da104c7e656eb876e0f048ca56e991b640fc24f848520895b9e6b88b530a4a35bab72d2db08695b8e2928d4eadc314d440ac86d10293f0e2028fc2adbf14ac2988deaadb701ec289817a9f6712547d956d99896315c18b8b0aa3a735641918b6ea0a3474c2499050a68f16ac01984a9268e19c2b50c073085202d2adec7432b7a57029b2c74326ca18ca458c8b12d7159b6140931aa11717442e9908aa46b105491a50a9ad4242a2b35d66d2cd55b5e458939cad9f3b1c1e28f8e9d9b3b341dc8ed6916322c4b5756c3ad462fdab60cbef15e60c5c5f0533da67a557ab55c5af27a95a76903931cad1b402c80a8491201d59fe983851c9e4b3c94254849322253c9687a849521d93c062a2817a9de319043218f009dd33c947718ee909223bc2792cf250952124c7a14f259e5a1254792466f8c8619ba70bc1f31c2d36ae26a8daaaceb513427d56578cfe595aaa4c7290e421c0caa496578cee4c4ab19c3172db1429e8758f0d078a442277bd0a71ded589e78c9141078a448a05bc447016d587e90381569e6322b40168f309ed70ec402781569c6f01240238f6a8e6b196cb46424d840609bc130824d0e6a59d4b55814f0e521c8471b50a9a1522d62839c049008e41caafac2e111a94aae18b89b89a37346c5a68be9063a344a126c24d04c20ccc0fe826f02525a2c983813b0362029404f96752c610936b53824c99fb1d0cac4461f83e65a02126c26f04c20934b13861f19f947fe94a9420a153347c18e8bf49a7f0b845734b4b89e24a2230fc61f04c209bc12682030e6a1ca43908d3f169536fe2928dbe9a7f5a7409f813903b258ac39492eb0aa214742f093e28c3f0984137824d04d61cd439487210c3e2d2e38382c10e01187e39093711d76589c28f85410c3e2d2c67ec20301d25a7cb194b4bac5611e4b2e83812cc6080c04092991cd65a7409e8b4b1a92351c6a58d4d1a9e0f7c22c919e9697346c85481f1169633f43a2945b1a7e0b846734cfd9b6e0b8467e50a996be2c1c5b48aed2d862cf268dcd1b06460c5c5ed4d1b95da0c5459e461f8406187c39480e9275e03142f196cc8c3f0cac394961f270a5b340959306849b09bc13087350e521c8412687010cfe19dcb3a8e44849b098439a96cf0c3e544c10180cb04de09ac39487210c16147cb3f92ab0102154410a80b5003e595c0378073027e04f4227851d0716115c975867723fe1c0c18896c1049a133c1ed424d849a357c5a78d6303e6346a126d0a9049a07ccafa8d1b26d62fe2126cbf51b0a17c412650a996762c145ad8aeb0be2089c85456c1ad82133c0aa810d2db65b5c5ba8b792dbb137c5b756db831e4a3440293a128fa5b6ab6bd3cf2dad5b0698696dd2dae5b02b6ed30d2db61d149d0945b100e058442a8d3b1732350ab6dce011a821d04b6cc16128b557d6afa8d88adaf2c3c5cd8b472d862be2b3fd6cf2cfd5b5627d92c0ada70854012567f8406032c95596412cfe02d4b68c12b2d7559fe311965700e604fcb3f56bb829e055409f84fa8c3f187c19596d12a92178c01096baada31ca4390832b2aee154438356cf8c46187c0658721041615ec2a092ab1d764dc493a96412cfd5b36195830c9a53058c0b08d28a6d71d0c9b547fb8ff61f6ca1055f5ace257d2b65cfd3228608fc85456c9862e0c8c5ee56c196ea2cfcb608aeead8f0c7468a56c5a93211eab61c5f128fd5a8eb518afb062a2d229b5c5f126d55b0618a930cad7f089ca1056bdab8a172cac4548b8b9618d2708c5f117f12d2e1a5880b10061e9c5a587f70e82522ca2d8e1102c634a2820d0410922409ab1bc7290e5e58dab5cc74506a5339e0b1816119cd34fe69f8b6aad5f1d1431954a9ab824d8e9b18630a8e7506c9344fc187763f02126cbf518b233cc68f8d79044e04dc347824c8e6b5ae4130826f2cea080c9f896a728e65aacb45814f02ae5abc092812b09f61cdc3948735297203a40f58429086202840bd8515096a52a2b5dce4506560a24ac256b984de1764afbc2170c1157d66b08bf716b657dcafa8d20849b093425956b78e864daaafbcd610a622d6a68dc73f0ad621e443b8855251a2e645f88d5b16aa57dc68d424d90a61f3412656b590aa1e8ab59c1f92d631d1c2b7926b28f95abe2ec826104de59d410196ab029e049409596af085e02841ea85c10c52))) (q (ReplayFast.packedGroup 6 0x5ccac05c1f30a4a15b2c04c5f10a624d92b3bc8612ced57c60fb95f0b00f190c14f827cb003142439a511d840a490a1f3c5cb07cd424688e90911f3154462de9510872b01242dd83630052168410880650ba6161c3d7881f0ece11741ca55ef882a60048615557abde293a411d5571046556a287c5e50a1e0ffac02c07d0bd208eac01d74b08fd60062018e06afff193cbfec50908fd5fee27c8154aff3123c25851f7840e47dabfbc52f11a94ee60fa832301224ee29cbd39701bd5c1e34384db2e0d4e8618b93a0a46309042fc923125895ede3aa97b6afeb128c917542b8b2e11fa9fac80b108a184406093f50182202c404878d11560384b9c80810bda10e2858c277216115862b0942aa683508c14b48658a665892421c09928b51ad61ef86cd02ce47cc28388650382210c22142f582c20bd2228c64101e64d0217fc4c307650656013812d02960652105c2ff052d0396105807308a21c8439b86232b5a52ca06fc0df03820392030c73d100e202446188ab00c21ad21f3c4e30e860f9abf9c1d90615533606094cca8bb148c1ef8506a81b0304a068e3a8a0f15b4a2e8506a2731b6489c53638daa1a2a8acd36326a142461219090a12f4564121909683230354ba58190afe31cfc2b657ef8a9e5d4ab25c23700ea592abf6c6970d855fae30997e98e865624b9957e78e86507cb9953f783de4fdabf2c50b08f15a36792968cafc35f847ea57e393920092bb0c0f52ec15f868ba841523915f7e8b8841523895f767f486ab1fd95f6e2ee83fe9d231024748549b9f22526c87557d9886a5ca421e52a58b524a92141c28305a95f5e27a8154870700fc1c157d583c607540ab52e3805e05fc04e4bcd979a2fac1708c129c5719ec71551478ba617e22e7c373228e4b8a13ec5bd0596173c446921d0fbe088c005827c83cb50cca72406380c60792b8ec03f2e39435e248925b228e5482804c6f90df63e92801d0d72012124480150d78952124c86b57d3ae6649acb5c52878a524a1a9e6c52928ea4f3446857d1817e1eb2be7c50510a7218c42957cd868a189439c57cb8586054a9c5c1f327155f263128272af8f1d342a08574af8b150441a57ad8a8a0fca0bbc1772f595f0e2a293eea47f04fc91f57c18e9618f240ac1fb036514de40a8536af7f0aec18557bd879e5ecabddc54127951936326864f1d195ee60bc86df06155ede1028358af6b20341a857b38b660e02bd8c64f259d5e3e1b485ad2f1d49e6390871f24f15ebe1cb931f0e5e1132bd6c173004939060ec81e11c8214722bec2070af91da63a68768af570e643118452af53024ca2d4769840e1da2bd3c44d089e1cbc0f084ccaf4b1b4c28e57a38e4e1c7435e4ce1889a113c3948ce0a7bb05e49ee57a1865e0d62b44c74d0a825a24adf46d78dae1b6c2ce579f8c361efa065c0cb08a55e7601e8386a6b316ac9ac579b89da37aabccc2b304355e5e25a85091d5a165c23c5795806e02b2bc9c0ff0a8a11eabc8c86f0a6d5e3e2ee859caf1b207c1c7578b80620f8c41683768baf18e439c406b8ab6155c03585d707d1376e2ad85570ab215546fb83971bb55e263a694b2af0f0f84bb5977aaf0b186cbc1c7510c791aee34a86baaf031d5c31e577f88525df603980b087c7156c2ab83e2aef7155c2aa8534a6b312441bc935908d3155c2ac864108d1393e2ab85590c821234bbd8e4f08d15dee2ab8555091a14d2bbcc01b25d522ce2ab855909221904459935908d15dde2ac85550912139c235884910b55dd6036977380e61efa1f0c55b0aae17441f0438f8ab615641c7577190be139a1f1c06707c55dbe0c0853688d7155c2ac80f308d55db61f1976ba4a621aabb4c42f016541c61b2837d20e15d9e3ab9290aecb01241c85763807a16bc210924c82cb06ac9bc4069a48e01a411581650eb55d86323827caebf00fc2db821aaebb18442979590a62357149fe84b28f23186c988948081df03bc07680f10f215d6e2a0878aaeb319cc33c8e44aeaf0d0c34b8738aabb01f4aae5755840e15daba9c3330e115d4634a86bcae9f1d5c30d857b03a6114aaf7c0952bdd5d3634e84caae97195c3298738ae931a6439c865709995d1e326864b0e71232e0fa874111960d4aba2c6d5061d5d0e0fa831506a15d06185810b0dbe1b6423c506d840e1d3491584ed20da15e42a08734ae7f1264250818ea8e707e4a3952c38d261a442ce48678e8a219c96194c0ae7b0e2ca474e2f8bbe38bab9dc751267e1a4433986bcae73184431953dfa7be522a9afc1f501821d14308935ea4f30e5c93c81e108a55cde34b93c0ae6b09ccb8ac0d50c4e5c52aecc6d30d9e1c9c2778e2b0cf257641ce9284a4fb49f40c357338e8652b2b98c7490e015cbe1cb948eae5b1cf4a56887910f6230c45586b100c31c5c31a405f8dfe06ca000c0610002017ab95c2c12b4121ce2d588730c86558a194c32929255ca62ee8400ae4f0eacb3197258b861ce2b91d2c903655c8621c84352e3f16bc1c3571d8b6e0e1ab8dc4db1fc95c663a984f70af15c5e0938123068a4ce40f5816b27895c563db92db04b95c4e02683acae23184ca45570f83ea0d42b80c5cb0c265c04a61548b8e7a522ab86c22702413f96308873d0b9618d445488af10aa3f92b85c32d036952dea5b80e0ae130d941b38e6a9fcb21147f256fdadfa) (q (ReplayFast.packedGroup 6 0x272e34186872c2627d24e4c6130c222824c22897c93871c9c38e86be809716fc02549aba092124c8e649978e4e1c0a4b4c36706ca0f52490c26d059923de13582cc8a0300842cc823b2871110e29195f8859b270c47b836506ce0da4b3989cb0886272416689211d7e274c1ef93a722c10b3622189c9272227544e1836711ee0da4b3989cb11c225a406186153092155419e859b00460d941b581f30a6215a443a883d088a48141c689d313a24f744eb94a1052e273c0ad899706de1dac83482cd2185110e9c889d513860d9c47b83692ce6272c470896901861854c248555067a0d941b597e3135652f44e989210a4a07cc2b48875107a1dac2228443025e0e344e884cd0d061a544ed873f1106140479a83bb22d552f6bf1802106ca153c054c0a92fb126aebf189d311ee056c0b18167124226ac2a7832d2979270e00e89c311ee5ba41b285952c995f8e2a2985aadd30d9c1b49672a72323dc3a69391138613d4a595391b0da274c47b93f113920d9c1b483b52ce6272c4e783df272123de4708273004600740108365002e0da447b97e30c0a10dc00e80170046008447b97e32dd2153c05656e9803a005c011802111ee5f8ca38c60530e123de47b947093af0da41b597a491ef275c47b89d4929f133cb7448f791ee07dc470896906d20dac4a7809528224f9c3c28227107a26ac902984e93af100cc2889d7139561d60fb80e0a8e361444e550a383ee51c42b64ffda146124c7fe587383ee4d92c38c36506d210ca263c13f098d61beb0d9280b0a30d9c1b49850a72327241b283692722270ac36c54130b5238613088e0b0d70d941b480a90a9e10eac34c3312f6d619e3049280898f0d9c1b584ed098d27961b4836b135a4f744f25865934e528450d5863a942267a480c5ed0c6523be47794a11201618639f856709c6136447c971912015626ac48566b0bf617c51487431455617e39e873f144d238612f88e0b0bb2464a50892eb0b70da41b5956490ff1844b5b483fa76620fc43f585990f64834a57584989ba273a470c26311c13af60108365002e0da4056843493af272447b8021002e0da49cd9689124202bc4e980932769238647089c91d7a270c4eb93a786de273a75ecfe51d79275e4e489d70b1e16641b2894f0c1217c48b94ebd91c2272447b98451396275c1b289d50e863af49d385f1129d3af647b81f70c22270c75e89db2d7b138cb5e4ebd91ee270c9b989d106d66032470c9d7308a272c47b836506ce612475e88e11cd6270a470c8e109f20f4a470c3b513aa1d0c0fb861111c20d6c4ed971913a21a1c26c856f28d621e443a887b10aa20f49068e3b295e0124033802900ba1dcc4e7875b8eb6615e099845d09615c661b3836b027e13c42634ebd9d7a3f9627a83d29d7b61144e589d71386081c1b3874d0a9615e475e9719099e27447f289dab093275cc2487430e7a27544ed854b30ab081cb8c584991ee275cc2289cb0c2203041b2836930aa2754c2c854b01c61e3445798490c656156c2a89d30182615ac2cc1ef27362482c2bc1f701c6483443d93510a42273ac2ac36906d63afc36989210a2a147c2a2854113922754c29c0930e4561163139844b09f4f744e9584586ce0da406a8454a397472c8bf849123a94e3e1b584dd09c2134c514980d143549ae3a394b124d65d0a8b2c36f06ca0da41c691651431203e496826784ce4e6c509426784ce203c0b78a0d271e23fc1b28369086a6112c26c36706d2182c308845513fd61164ab89f30a4602547e7538f92ae099c407816f141a05b44d9938f04d6273a9c7c36506d24e3c4b98269086a60ce2c7859906ca0da4c1989f284cf203c0b78a0d02da26cc0ed939b1426099c4e7984511fe02a44f989570a460c5489f58458e8e0204c228957062a4f42133d39b14260204407816d13660d9c1b4984d11fe613c133895712e6089c9f389ff30a3186c22653e7a95e4f9ca10584f901e076cc2688ff308a4e6c50981f7010205bc506836506ce0da450a8743089e27fca5a861113e610cc2f692cab09b4e6c509880f02de28342c7859904e202a450a89f312ae18242f88523238161161b38369017e0304c224987aae61b5415e8704901f203cc2589868e170354385584b83f604a40da58498bda10ca86bc5ab21ad611e4d194a1141561164ff870b12e550ee131823a901f0a642c7859b101e1a0438481fb29d206da407c299287628342cd80232e6e268c1498dab13661b3413b836b2f6e07ecc0689cf2e32282c16e831314261a3c167880eb087569c93681051069610632b8478b07f07eca4a560383f6580ac1ec4e309ba35d2c1dc5ad0c1160e637986e70e7160de33e86c0b06b138c66858338c122332c18c1610a620c7404c938a87971d0c2e584e3079560be297938ab05b40f424991b4970b148c298852d170960ae03d8400b05317642ed8738b04f1c7432e58258e921b0ac11c40721f960862a28834b03f193c23f581d8e5e1c84361581b8ce619e42ce51dba3b6475aaaac74f2aa960668168499204d336e2de8cdab02f564c36057dfafbe3f42c0ac3b30b221002c09cd5f09be356223acd5f09b2356a0a1c367073a050c23a44c98c8609fa23ac4c908ea1672c08c031263316942de9318801b0bbc006822ab01f186cb3d580d827e1a5427984c8a6e7030426b937328c2) (ReplayFast.packedGroup 6 0x522c46889e7143613c44e843d38d9a155cc22985f067202a41e8836706d2148c2b3887d0f420f4c44447a18d0e1a244b3876f11dd0e5619c80a907a20d941b3836906d62834510897712fa240c29685550ace02fcbf5861303ee38f443a887b26ca4a54441920d081e105412986c901c6456c1ca91628887617c1e883650f42238422186110d6a28345108977120614b40fb946b1c7a4d9404092768f43617c1e8890d0d6a28345108a23120614b42b381f928d621ec9b2920d0f41258e83582cc8887289c511844312f524eeb7481c112c624ec4de86110c2a25ea4ded85f07a21ad45068a21144614b4ae0887b115651044ad497d86ce0dac34386891431258e2ad985f067202a41e8836706d627cc4fc89fb139e27dc75885210d9a27d42a995c092775ba40e0855b30be0ce4054836706d6238449d89f313f227ec4e789f71d6207e429086cd13ea221c2a9d4a110ea154c4cf493b91c25ba40e0985f07a2243435a8a21144607e49b5895a8d6b24ec29186b492770ce405498652d2a284a486c7150c22289c51181f902ce51720e0d85f067202a41e889ff140a281c50185551d621484366987b0ace1a2443e88890c2625bcafa88e0815302a448689bc81530dac1b493dd144a0f444f78a29015227f44be8a2b142e14b4ae08875107a272449d8eb914120f7c9d981c126d6258a75cd8450a0124361e889ef145202a44fe897d1456285c29695c110ea218449d890d06d23afc51291f330e125f649d836b12fa157c512497d93de28a405489fd06ce243475c8a09142e14b41e88271059a4cd443a883d240a61fa49dc90d015227f44f78a2906ce0da44be8551144a24ec75c94b5141124ee49d897d144a058ca3889ef145207cc50b80a913fa14b42cd858f0b321654515985f256e23744408117101a082475b82cd1d82583a4bec93b13de28a405489fd07a2166c2c785990b2a0da41b593dd137a4c2cc2f897ca61726f4a3889ef145224ec0f9890d142e02a44fe852d07a25a04138930aa8e324ec05489fd0b36163c2cc85950132583a4bed8312c1d2436486988713de28a405489fd142e14b41e881f70ad221ec9068095282225f4c2294af14111e8620794ae815327bc5148a1706ca0da43d08a2b30be5f8c5128521310621ec45580a912fa62244868e3d28e2533ac44c0a912fa620c43d88ab10ea4a54bf18a250f4228ac4e489ef30be28a41e896e9141218cca1085ed310e090412194a530d624ea054c7a11456620c440880d11c2621c0548ec1127502a62a780a8b10f166c2c785990b2a583a098d7e70261620e4f78a29142e5f8c51285210f42617c1e88566b0e35ba450440a993de28a4bf187a114560f44010836530e25ccc48696e9015161c6c38887b115617b43d08a2b139227bcc2f86328f435f8c3d054718bda620a3d0d471144a166c2c7854f12761e8434098871d6e0b32c43c59b0b1e16642ca98870646583ac43c9ef1452285c29083d126191e8649d816313de28a40f98a170a420f443d08209022e621c94688770ad11e864f78a2903e6285c29083d10ad227bc51486050e96285c29083d11d6e0b343d0831126191e864f78a290e061e8436a89bcb10f18141b283690312620e0408436a3270e348c954b381263ec24f7ca1700420d9400b836906d6620cc4389fd273624ec4f7890d015e024c9408fcb1f621be450fc4911fa927bec368a250e9a621c4fe8a1706ca0d9c1b4836b2ce652cc50483df22c2467c1b7845913de13a450f58878a96620e1b2836931064fc621a8021002e4e6c9f880acb107285c010801713fa1d34c36939b2756289449d80af121a149c0498fceb0ff09a44be499d87a257c443d920d03ee0d941b4899d12d65044bf3808130fe27a24cec3d12be22204406873f11c25d0ca3e9269135a0c8c17086d51246620cb10899cb10b0c9c976588387a2008c00e8021002e260417195c72e0557f619195fc9ca31cfc7285881818202fc495984512295c0639e9700b0ff181421d57e783ee5f9ac3ec99d0b9626a23f1c36706d61a1c34487e2a64707dc99156358c265af2aa7c6152c692216c32954f07a2584c2e58884b0cb0d9c1b586870d126192c3dc36706d62684a508a0091df0d9c1b588ee92cf0d9c1b58967294225d2c2ec36706d61a1c344985cb0f30f444e84a19943252844d2538fa61a0b32955c0c127a12626955893684ff191c13f43d38c1611321e8c3d3099e0d941b3898907a24e3c4f3554f866e0cf447089789313262426b84d12a9d61de3a28634a71f4e3c50956138c22184c502984512f10f4e26783d32c25612619397b6ac272624c2484d309b6584ac24c9e109aa046c4f74989899e2624c24585990fa602ac27c26912116126c248a1b1416133c1e989e309c2046c50f58499416133c26e83d313c55fce49b854f13f1553eaa789e0aec361144b956138236285aaa7c4cf07a54e9e0498e3c93130d9c1b5954e92ff0244a2d47e392fe52844c447e185965d843f0922d009509fe07a82ef04fe1f8c962539182da0c1a8f4d8592e654126c3684c70a9647a2237c5590aae11ba4edc00f106e0fa24eac0170806008405849d186ca0d9c79389d093a70a0416b82d50e4e5fca4e8c9d107a6274c162815493a71b048de89ee839b1f940e649d18b1e005c10d49cf8c2618444b6984513e1))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6c133880112f62454c28896f23e621a43d487e3059a581449e48018a0e147c0e0939b04ce200449c98512bf224aa400c6cb0a0e147c0e0826701521f8c16681f1062e2004c2884c710c657e450048638e822344bda886890030b3418b874102ce0d9c1b488012ce657e45034801859a5ea448547e3872a4e6c1b283692c364a0437f88568d97141c28f81c1072a4e6c1338a1513e624b4c2889ff23e621a43d486cb2bf225ca365c8e12c0a255a283c51f03820e549cd826701520d9c1b4873d0d96141c3f1860b0c2211344ff450781520d9c1b585068fc727cc3668557067200841b2801706ce0da444488832c3a200445289ff278e6114b398973015e49dca6746cb81521cf428f81c1072a4e6c13386cd0aae0ce41b3836906d61b2c494985d0f562224b0e880112562344bd3892e8f570d9c1b4860b0c22113449546cb8c5607041ca939b04ce02a42c7859906ca0da4b0d98670d951e867d88a1f1f951b2e1ca86cd0aae0ce4365873d06ce0dac4e788890d0e1a24c3189f483170c5c366836506d6062a365c80120924a1a0c5c7a71002062c943810d092a406a133c1c100420d9400b836927360e544fb8267016a4a02133c26703820e542a9c58f0b3218221cac36506d2152c9f84267941a0704054895b06ca0da49cd893102c20c7413389f72c3614cc04c928120123f54332898b072a0cbc37f82cd298e1d044bf8902872b0d941b58f9b09223e82133c36506d218142a58432838302a40e08267141a28844ad873f07a20d941b4839513ee1814c288a030aa6240c21b986b08660204498851f02c20c749c5455387a252b443a8881252a2034ba188e12d7e25da1cac73f07a214b41ca890303ee1ad42b78977110223844069742872b09c41668315279d099e1ca81c104ce154c49046b583ee57c404a945e8aa718541e8933510ea218435a91f330a2154a35ac61501520f441b3836b13e63ac44fa94a10886267a30ac5210a4627ca2a9c0a907a227fc7588552872b099c0e089f9072a02a43a08a130a4e166c2c785990b2a614450291f30d6a21a430a880d12f22574ba1984e872b27e4509852711c225e4c2895f91409099e0e080a904ce1814201816705da0d941b48433086e147cbf9854f01020e543a0898928b50e561b483650c0a10cc2a784370042005c16682710159099e30280a907a20d941b48267072a24b4728852510ee4a3421b80812b9e255a1cac60506ca0da41ca42678c0a0d941b48267072b153c21942678a4202a4758873f30a21b342ab833907a20d9c1b5826730ba24ac49794a11232110c47089150c2a220c43a856684cf0f44133906b11c1099e29081f307a202a47288877251a5894758985112c6099c75b896484cf02a439f833907a2099cc3d8615262e3adc3f1426787a21cfc19c8689262e185475b8984838302a41b3836906d6617c0e08267142a289c5118eb10a422874a5089a9072a1b2c470897b0c2a5e9c50346cb87a20b84a62831512bd0e561b3836b1d622874a5089a90d121b342aa852106720f441b49317110624e443a888703ee5e9ca5e890a84cf0704201985f067202a41e8835b04ce28344728a2112fa15541ca8a03308a5ba44bb89030c2607dcb9997e72fd621d4b5b85c70b921a1644186c90d96492a1cac55512fa0ce43088395252a220c36486cb0c222394201868507a25a3c440880d10f622ac0fc835b06a25adc31a83150b8e1724925468591c225dc061939912b50e5630883d110ea229476a97331262240c480986a84cf617c19c80a906ce0dac2ab86cd04ce619450996131106222438d88a510021f6c1ca87a1134e528450d84590d091e862ab985f2c2602a4c32888910b2284c1e883d314361e84b8c8a1330be02a41b289e70b96221424891708f43155cb0998651112200444188a50d0b4a1c20197f3140a0d941b484330bda5ce21e9c4592bd10e562cd858f0b321654c2296e912f2242495c822712b9099ec2f80a907a20e541e996e904ce184430989ff12de3ac429088e10aa761ec221c2e11d31099ec2f80a906ce0dac22182670a0f1a1c344984684cf1b342ab833907a2220c98b8875125a5a3c2a7826706620b32221d85f0d9a155c19c80a907a20d9c1b58eb10a42159c43a88830d12110c2e5896930fa52844f1444387a256221e9c6cd0aae0ce405488ff1d621484477868907a6220c43a986087a7184430988fd308a23aa1cac1670d9a155c19c80a907a207dcb998875072a1a1c70e83d2872b0f44b9988750aae02a41b3836b072a282ca5089a30d120f4e44186110c265d844ff439587a25ccc43a886103ee155c20185210a0e141422f839511c60f4c34488830c22184c500984512e90f4e1e8973310f622ac43a81f706b6110c44186332b161a142e885c90d4e492cbe997e711c2259a1cac3d12e66220443a81f706ce0dac1ca844311061a0c266812f0f5602fc06083d28887184430983d3b0f661144b3439587a25ccc43a81f70d12220c3088613072a238417097d2872b0d9c1b4836b2f4e25ba0e0d85f067202a41b3836b127607044f989f913f6273c4fb88fb1d62155429086cd26a2154c4fa41c181520d9c1b4836b088607041ca8a15144e288c75897a714390e5622181c1308a617c19c80a907a20e542ab86cd07a6619450996130e36222c29388ab10c6) (ReplayFast.packedGroup 6 0xf440108599002e08ec3658665130a04a4b1081b1134202c434483d30192490450046cb86ca45d41b5836f13be5c6450084592369141e04389b1040209c4054859b0046163c1b2801706d61b543a585070d0226143828665065a04b4987450787a23adc19582cd12aa57f4495816d3095110e054873f07a2159c43c88c3040209c4043859b0b1e0f7c4be89b70d96269422186d50e96141c382865f0d021acc75b82e10599141e4be83270656141a3f1c16d0b36008c1968dab30960a4a221c9a5010e26dc054840307a21544221835a8d970f7c36545078a0e0b32365c36706d6528404389b704e202a4365840306ca0d9c2a883d504e2021c1e8836506ce279427d836f22ca457a365c6d512fa58841ad85078a0e262a2caca2107be2812100c271010e0da41b5820113764f7451185952dd60d941b3836906d65e9c50383df0d9645822cac20106d60da404389bb27ba288c1b38595143a5e9caed8a068d970dbcb8c89e88b2b0dac1b2916b015209c4100808713760dac1b493dd1446149c2ca86cb144e1fec343816d0b36163c3f186812ae65754aa189a9290a04dc166930305c2403a3fdc68706d60da49ee8a2307a219944c986d5065a58844d483d310a221d499a8887059a07b497647e386d646d2365d39b0b2b08041b58369010e26ec9ee8a230fc6281c1ef8595144e131c36547e384020dac1b4808713764f74b7489390806008400b836b015e242c04987e32dd63f2a3f1c36706d20dacbd3459584020dac1b4808713764f74511893902c609c4293840301520f440108365002e159439f8ed50aa221d441e859512f6481450396e9015e242c3fd80931f6e124c46e459586d60da49ee8a23308a52d450342018402100c2c7859906ca0da4c33455386ca0dac3d042018806008400b80b10402154c37c8087080600842cc836706d259ccb0d8ebf0b2a0da44db89b1129217c48d245538806008400b80b5010e09c410089d506ce0da4b3980210b323afc0d585530b2b3354a1c4553936e26c41b4836b07be469c8188495233d0806201858f0b3218242a986d530b609c420180a90b36163c1b28369119a1f8c38494350d161c1c34082cd0e9a080440785951001203e1e88a211d320b8416c89a48b2b154c36a840306ca0da446687e30e0e1d3434582cd04e2149c22c85950be247022cac0a907a2166c2c785990b2a25744ac844312891f8e196961a8aa7616c1388087136e149c2a987e310030d941b4836b235245e420391ce8fc709c4043985b136e149c22c89b50fc617c44a447e386d21f8c8d545538806154a3fdc36506d20dac8d4917908123f5a3f1c36706d20dac1ef97a713610806195836b06d24f74293853305f224c43a6820102da261c0da47a98daa5882283c2e32ae91406393870485f314b42938a2084e302a41388a150e7a021c4d983d105f205f41969439101e1534509850112e6238412b81f912ae61349b54501865a05f4407854d14260f4428f856710ea20f41b5836927ba28349028eb913fd0be60548271142a1cf41b58369010e26cc9ee8403125a0be428085512c3660ca17cc36b06d24f745068327059a0be44ab45018e9a09c404389b30daa100c2c785990a02182438345018e9a09c404389b30daa100c2c785990a021824381450188060d941b486f930dd09c64ab80a904e21d041b58369010e26cc9ee8a0d0042166417c892d287650e217cc1630a560c8c4214271810e26cc1b5836927ba283420182cd04e223fc17c835b125a024cc2893b513fd0d6e470850085f3008400b80b084cf46b47e49169081e3ef20c5d0032191016e024805a810f099c043818b30b6147c4eb815b2fc661b41e8859b0b1e16642ca826f04d6617c166831728b64c344fc809912b9099e043818b30b6147c1b5855f2fc661b41378929126e24e4b74892b0c220f44ade85f1122507060108017016a4eba043c18b30b6147c1b5855f2fc661b405483d1038224dc494892d11ce1cfc0fb856b110220341338939010e02a41b2836f0b9645c2043c1c106d6062c2af892311ce6204c36893703ee0f44054873f30b6147c2b5887b241a21d4bf189290aaa237c4eb815b06720d6cb8c892f0ed6038c0708045010e023c0998269aba20172133d85d04ce245caba82e31241099e39f8eb7059a5d0c48941c183165f8cc2d851f30da02a41e881c104ce27e439f81f31daa21dc946962513063adc4b14267831661b405482670e822484c2f426784ce0b3418b818b30b6147c4eb815b30da0f441348909306223a2134c59b0b1e16642ca8faf12fe2572133c1c10042062cbf1801706d6157c05789d702b661b4054859b0046163c75b8681025a099c48488ed0636561a133ceb707a258644c89831128507060c5985b0a3e275c0ec815b2fc661b40548a1313e623fc39f8faf01260c5c46e82cd021a487a0c5c1c10e9a4f2c0e0939b072a099c0b386cd0152147c283818b13f624a4c2889f104d225b44a9831d044e1fec17c4269a7360e5449488e104d21d0418b88fb12fe254a0c5c5070382099c1b4836b0f5261140c58a07098e0f7c365d6eb233d062e05487a911c21d04c2286cb0a3e07041ca939b04ce00841b2801706d209a405792810dfe1be40c5892b11ce244c060943e831702a4470874103e20c5c0c5880b06a11ea6283851f0382)) (q (ReplayFast.packedGroup 6 0x26d605f8994936714c49d3412187ba04824d8c93702a126be0278e7a935b05e436f94bb08fa0c2a4d5c09127a126a60bc940a934f25ec0d949a58e3a518a4d1c1fb260e06c24d0c0d30049267e199816f0a92612a052c323279d027e04f80a5126d2676ad292ee932b07dc994499380a200924c8c6d30e05262e0379642931352ec9f193dc930b07ccc04462f824618ba4c1c4d12d652606015805c92fb1704b9247ab8f56008200bc01730351b5e00b86d682ef005c0bb497b802e510a4bcc0172bb125de00b973a92eb005c9614973802e5c5a4b7c0172eb125b600b961e92d7005cb4e4969802e595a4b3c0172a91259600b937692c7005cb69495f802e59824aec0171e41256e00b963092b3005c7224957802e3a2a4aac0172971254e00b93c492a3005c933494f802e4b524a4c017267d251600b93129287005c97d493d802e4ac20ddc017037524ee00b92849273005c9044937802e481a498c0172415009600b80248b3b005c2ce492f8b96530a496d27926e124ae26c96b29253149466149239c6238d40f5401d83e60072221c49908852486309987692371cf4b83491988125e2a48bc1f92fa52456068805092271d1cb4742ff8b860bfa32bc6572fc9243627a91f684170414105490b8da657fa484c5ab2fe9240e09d92e492031d54bd0428382820a0a47fc431299123f6195966c91f7005c99c42af85be0aba47cc1f3264923de3a0961691e3135caa748ef8c9e4be2476c5332dbd23ae302969691d3034cb4248e78e825052472c54f0871059e0b3939e91c7431caf78f8091c302542f892ca810f1d0c04348df8e9a506246dc1f3256d222e405834a91130c4c16e90b0910b081497648638e8618449ae94ae90a70cccc254851ae8a0cd2427c74b1329210e0fc936486cf07d43a28366907f07d4b5c480f8a7e1002400c1e104b91fee0fa97048fc71d14b1947ab90a623421efc3df107d1d8e30896ae8d971b4c38246b98a624f3a345c62104b918be00b8203024e4f14a5c809f01d1185631396588b370cc43454113821e044c3b1404b877600b4165804b2a121ef22ccc30b060e16562f387c08b1f1adc35c87388aa71294249910e8a0f1a4c2e244c7a07e236c4a789aa895732cc46a8c98877b0ef479344839de23c143238f4288871274243917887a7126424b848322f90f467cf913f030240621cac1f303e207bc554436b86d63c541df912886d70eec1dc8f1e86d34ebc0d843679c925ae21b2c5ab06f10b3611382772105021e0fb941680471d1ca3940218d1e0f4a00bd709002d00762979624802f25a41b38023003a008400b9703010e09ac16683d113a213dc4f381f913c2163c999892304de0d94b5889ad06220c7c0b689810e9219ecb0686d525c255843814367810e25a447c987909ee279c1b383d111c20b344b5826d13d25f9c4a84367810e61e427b89e713c2008c00e8021002e5c0c1e888f903ee5ac41888021002e4ccc18f8315124626044d6812903f64c042a7816d016206c21b2c3152d610d6e3a4950685f31ca438242718f3e061a100c66505c6232a0e0c4ab109e1f5a054c2053109021e4b481c106ca5c24491808704de27a2043c95107a202a41ad89e7010e27947288881101a3b0447b41c186ca0704b7494bc83830d940fe835b0382021c05483d1004216644d789f904e227741a0943902da3ae430a89f1040221e442a823b0192490427d89f505f2272c1c684ac86cb0d6c0e083d106ce0dac1b2836913a213eca508953010e153c3f1894886d30d6c0e080a92e12279c4ee88f90a9e26721b2c35b038202a41b289371252248c47381f706d217b430289390f5618ba1b4c35b126e021c48d892d038224a4bf189310a420e5449180a907a257c443c88c306ce0dac1b4967513a10e561e88311064e4e3a1b4c71f010e246c36a80a906b624dc39f985d07a2166c2c780210b321c0c32f86810d661ac475b85cb059a24e4170891904c608ecb36436586b6070404380a900420d9400b836906d60e544d789f313f209c447d80af27ba14a439f81630aa2110c0488fb72df22372221c1c112a50e5675e802106ca005c1b38369015a10dc37c8e6b00460074010801713c223e4b8180910aa50d6e26381c106ce0dac1ca89f505f20d6c4f88fe5232627721adc39503820be4c2889fb06b63f944ee435b81520dac2e591b085f307044f991e704e30704043836906d626bc9ee89f684031cfc2b341c1838209c42cd858f06ca0da41b59161233e080424991a720620b14340420186ca0da41b591610922467a0e0c1c130da070413882f90a9a141c1ad82010df20f7c498844312b5141e2a684032c35080610098510a9a24ac138835b0df22554221c0990aa50d6e1b2836925010be65e38200838309c40e0851f30b60be20e0c403010e02a41e8836906d60d6c9ee89b90e7e159c43d920d0886157c4eb89b10b2a10240e085068b2b0dac1b493dd010e157c48d81f313ae056c36980a90e7e0f442b3887710724a341b5836927ba246c201801d06ca005c4a494a32c3602647bb841d04820632283d4af11e10d6e100985106b5110ec28820086b709c4201808701520f442cd858f0b2a1cfc2b3887910aa230c22189b11406141c2a8835b0daa1b2c32f86812c42268434482e10d651b2e36a832d287207ec0b683410806) (q (ReplayFast.packedGroup 6 0x1d2c9f88738a87740348818f9121fa11b48835167a2ce1c029f2c5e727c9508e2f592e0a83307ac080903e9e8b1b7c7a254178eaa13baa0aca2b0169502e30385ff25c14fc64be83b10d3225229f2c30304714f8e51492eaa78f0fbc3df4fe18c0a02ca4f1c2370472004c4f14fdd9fba1aac7f053c581222c9a71ac7551c694ed603183b0a74f007c06b539f944e1a042c486a2984f309c10d8011002a56bc1d74c278b12163461383aea2cf1bac369916711994e6601d921523ed1bde37586f6a71f573423c523f8bf61d2c30086e923af4b8439c4fc189e248fa7d6c4f102a13b367d68ecd078a3f028c1c06307593d1e7a39183078a475a9bbc74914454dae09d80509f5b3eb47dc83bf1d954d762528e50a6933944254930e8ac3158434e859ca19343246c3534195160b84554533f873a171299cd3391545227e44f805ca6732b4c1708a88a65300dc9e95325802e579298bc20514414c561a2897d2535476e8e486ab2389413e8ef91daa0571b5cb174eefa09e40ac1e28eeea6271424ad4530b897613ea981cfbd0d563ee297dc49309523f6a819ca291ec728649754f5d9eae3d8c2488f5c8def1bdc39c4f939f261aa47ca4f61acf240ca7accf571ec2101c7ac52f9a91e56a2972d2e5094a129c87a52e5a1de12a488b502f8946404280ec4a9094e45fa776c49f0942126c8c54ee592fa0eba771cee320523bb41dd902e9dc73b8c1e283b91dc93b8e77183bf20394b8634f869b0b394b561a2822f060224dc0f552c38dae146e0bb851aa56308f42cb82968bcb179439c52a18bbe1672943c30106694a1618081eaa4ef0d1437a85ff0c0e28a42ce4fbb8dd21bd439c4f77878a3dda76ccfbb1db20f147f4526799d60b7c6aa51a99f4e46a47cd515783a60784790814e8987013c261514b96b60c7469050e7a1ce499c8ab86ad2295499e35586af229d48f60fd81b0823f558c08f46cf8d9e167291dcda52cd22d8a91cc9750d7948de04c80951471447e0488b4c9e2f052c0a681ea86d70dac78b911e9f6b578c7c84ed39fba3b4c7da5231ad9e3e52873d0e721c61aa486f52178d56168cc0352138d46335236ec30d0dba27e2905c761250148268f9872706b5481ebfd84f9302d45968b28fa6a3ef5e942a851a5a34a448a8f9c67b23cf1d2438151cf846227e610b89f8a35b076c0e981b4a26713e4351498980e217a496d898908013c5e89983c51e2d46ae0fd9240a3530f1476451a5a27e101489a519f92ea24f28c9c9371b7d39863768a268fbb1aa424e87dd1cc145e6513859ca2d312f41d651658d563eaa058ca2b0161458e3a886d50c0225d439c861912ed457eab886c10b5a25d2389c0fd004912be43c887510aa218425684af0e260714282515b92761c02894ca8515760b8454e50c985be33ca858cbd717622ed4841c2e1041129265268a4905c22962824c1770a31411636b851499f735441708cfaa083217c272503f943a0a4a818c5e5080140b62e9923088db03cc0c0802f08da1e4c08f4a039406138c26d8cd6a04705d4012501b82e20092807c6bf0d220a4a654c4d71941130e2618ca8a01301ec1ff5003862a5aca4aac95501d13f960e993e49faf0d0c09e81ea9f931a5c27c98249f4313dc3a997ec9e8755dc39a4f27827e07ec4b9814e9e43049409588fa8af31d342a085789e3f1d342a585789e2b081c09f96929e0b23ec12e4ef180920efc4c04ebd85325d7a75cc5a3242d3a6e7758e8b829211f273dc5ab269139ce15293149cb328840c9c19303d539467288e59208a128c8114e59891612348164e51a0824132724c6d5064e1c12722c07903d538d634b86bc9c630ff41fd85e50a3113be34a84ef0d8526be65283271925018e03189ae92fb018c4be45d780c6175a2c7c0630b1d386e03198289bd3018cc014dbf80c660fa66ac063307106560318194999b018cb254ccb80c64d02661c0632f9932c603196c4978f018cba44b7380c639624b9c06312e528ae03196549453018cba54a2780c65d1a512c0632e4d288e03197569443018c74d4a1f80c639ca362c0630d89287603194229437018ca4a495180c6254250cc0632931285e0318cca942b018c91b493d80c624f2013c063004d1ce6031873883d7018c0f54a1383f65c8a506c74b0cf60d6c393869312ee1c0a505c9750d7d28263db8cb6940f018c4d783ae8cdb168c91d866c89d71d4c27586ba940b1944aac4a03996613646584a0189ae37a24ffc5bf0f6527f626f84d519ad27ee66884d9199927be2d589ee93f344e42ce49f7807e48f24fac5930d0127ce3f288be93e3005410d49ef854a386a236d253109211b24f4c0f10f3921ce15288728f3b484c019879c93cf2e1c5c184d9171527961c583d893c7162c10d49e1808a09a24efc4db1bc90d3e43d920d30e90b3e34782dd04ee0b3c1a749dd84c62c224ebc9d70a5e36fa4ebcb730a422dba4eac5970b1a18224e8c0112a51158e26f8ed48abb0d042ae874d0daa25f20c8c6270ac60d140c846038d1e57a22ebc63b0bad17f62fe86030b39273e2ff860712e919f616097be8ceb19f433a859c88a30aac22847dd902e204c451888f24711c3e11380bf0fba202c38749cb8a3e4f2a387c2530e1e5d0a4e4c2530e2a501a4dec3b11cd526ee36992a093731dfca7243e785be0f9a4dbc0910c3d) (ReplayFast.packedGroup 6 0x3e4c7cc573b8b5a275434057279c76504e06094128bc709642f15725838e61d2b91c31f26195c6630996b6ae2f024470f570982020a52abbd57721d5406e4ac844c86130c24185822f20355b0e5c38d71062e34d2b58d5f31c015626ac48da4a04b409477656a38a1a144c21a55899d32352a9aec63d252259627e1d35d1f8656228d0c94f04b923b64768b86a14b1544728502799e635fc6bc87ab1a3d2f8e57c816117c509fe8d790a5234209fc8674fb7b01e18f27abd0271f6e060c7ab5027830a05fc81356298dda1b848eb55738c4e59eaa85d55d0f6d3f0e2098fc2a5874b0c21b5423ab960972987c39907da16728bec1d92c51452e0b7982a83471b5c28c4199834606640f5501f8e5e508a080c1012d613d86b51914b2d8539469878e51094e45f27accf591ec2103c20a901e9d5b3ab42cb97fca3fb47f43288105820a0404ab98290a30f1d2435e4e6daa1639b48c3564b8e9e592a818d62b144d17962f085e49d0b40c47428a22ae0f142423d56efa34e10247ea55899f6210348b051dda2e25bbc8d146378c6e56223b0c761300939b6a858e6d094a4772b82c74924715c0e3a48704a3af0d0c8eb56f9a27e3f3c0bf9036addf10247e8450f8a1e1ce24f4c4a913d11d86a478760addb09342e2893cadd719ec384417180fa05c496d53138e5e1ca432e8958a39b10dc989843c901f203c21e448b891647328cfc24d0a0e467a0b8c171004959a63a49668add325642295187a31e129c8c356df8b5a1bb470d8608ac5307440d847dd878a1f724f4c2a513d126ae19189aa88a31254228420189aa0802995c1d3265525ce0fd8972abf358a418f95f8a03b128480e492f8e7a24ba439c4a910e55abe36c96ae851705041454e49827a5a2a496c74f1c91158e39f8562922b13a449642ff82762452027c04f05fd11fe284841f0b160ffc00f858d08fd599615982fd0b1a162cb32823c93b70d844ed45cf8b56173a034c21100d103be19d80ee82e305c4ba042af86360aba421c611108525fe191897e930f0cac4c353cd86364f32a87c5cd2a1e16f482d520b887a1514742517f8806482a826d8232215409624b904c9ddb40947769818a04b45fc8c284a72049203e4078436a09b127482656cfb026358aad2d0eb201a12a48865529aa5210da9aed1a11f9e10248b7517d891e4d748be526d8cb6569493655d19abe2dd469995d11b9956de978851ca4cf4b8416d4cffa4ce0b7467f4d05ad9e341463f908319353416b698d051ac656dc5bc56d385c60b7c67656cf9b9a32fc1718d5ead8b442c8758411220d5afe00b86bea1ff101c87f56b1820a07aab57c2890611277e4ef8df283af007c0ba81d6ad3b04fca2287332b115a5eb7691b6ad2b26442a8534996264f845c0532db07a355426f8d4aa61f4c3c9a4932d1ca15a4e2b28da1140313742718a00926324c425a8050943328646f4527f9e7245bc1e291be9e5349fc794568f97d2301c1718bb6ad0b301c5f482e117955a0634a9824acf3251439c45618ac21ce2b36cc0300462fa2b34c97514161b8439c566180f60feab2bc8590041584eb09965718061384617565789ba137c60356558daa530ab25c6d30e71590e0118c2e8e0f1ca438356318e820d32b17c12b024a0092b10d6b31769587e60796b317d558769bc85ea813f053c04f969eac372fa4b598c02ac332fa46018bff13062ff2748ce911cf919d630b86190cea5792b0bd4bb08fa3d12b09cbfd1846138c60f560f92fa4ed2961c63d25223a1268ccd19063a2d4a1cec39d073e4b0ab02d6cd2dcd11b6247846c9273076403f8938abff0c7458c55fd862a0c8c59f55afab5e3c5aafcc31506462c5aaf7c30d02e240fc18455e9803e557aaa1d5d92a85576e6ac96b31b8157664eb8dcb1b8214a45ba49d7970a275aae8c7412c65573e1ea897d2c991e463c8948100320ecaad7c98b275d55d66c795751b2d56265e3974d0b391a7634e85c4a67f1a7499f5577adde441a23bc477106955d626c8d92aae70d040f5557189e613e4b315569ac4e090477b5563806a2882aacc7250e6e18f27d6d54f12a23eb41d9554f809e04fc1d947b58b7a1ed4aa955498e3e55a2aa1cdc1261a35627bacf7504823e32a94c4010a2210f2a38d47112d9114601584509e833d442488f40aa1324dc012802702a5179e2f38238a127424c12282411ef1424e7cf8243212542268798f8f04864222a0cd08d1f22090c8854f9d997e3a6464d4f779eee3e728b4c341060a5062890c06322d207aa7bbc40f22413b1612282411efa3ddc7624f7d848a09047be508f9a965acc6d25087a10e091411f908ea10f43941219086a13f3b3484f82432b3d541e8728f8d082a43621b5cecd2b3e09141b554f58a622352a63cd93279e351aa62c13f0d45530e3a58702a97b17ec300893b23ad52e610a895aa96b0824c1a8caea947351c0118d92a943528414f82ab2001528681e9499853a4352a4ad2e105ad4ec68ba93b1204151ce0b088f89d3f01e4a7a479d89521e7225fc4bf0e7136b62f5859c82873a7c0a18daca8e300d40aa5463814e02844b5504d9dda4132a2fc12b12b551765ae8b1905be2cb24c5c0351315510e39787210d7d2576350895c89971ccc0f184caa8831b641874f5f9ebe2362a11c72728454a169428ccca87f43ac3559174a7e3)))) (q (q (ReplayFast.packedGroup 6 0x1ad45484d15979a4b9c68a8ac3279e382c1ca8b4e9a2b57449e78d1492af147c9488b2904de18f4ae790db2a26255c00d81ed2e0e4a045e692e71ef2382c5614fb78e9651a43a592911652185c7728fb716521d2c87f8551260e53bc4c885b504361a040098015144e5964c034fb78c2e1d2c7db81549dcb1d2c4b3863c9a7f3b945249101012634fa772c099012a28d480188fe9dbf4c64b4a91fe9d8f0e541a481f7146d39966da82e31aa123ae36a94c31133564c983867c8c2f2b5c13685f511d6399413186050e9609bc4278437087a55249488617300a147c2a293c1258660ac63e9685003e58344b38ea71a3605542678fe111313996302874b252210f44d295590a8a573c66dc01925852b5e2fa826f0c563b7c66d918116522b5a66dcf951f1e3b1c7b285a5005a011c2de89fc95af2b5c31c85f51dbe1d2c31583d51dca3994abb949b12921544886850919b6600e875849122055d0626780228cd7564c33557258bea5782a87cb2f05c22daa8ffca5501262be2561cac301222dd28d4d1a91589445635686af1fd5422e43d8e17241a5c927f0d0e3279e5d02762cef72c4e08fc7624ee58c56445256bcee50bea2b5a772c5f51dbf18ac20191148beb09bc7f085f49857589c205466ba3fe1c222fac26f016617d43354b2b9ae2341c1708df293df0b8459548ff95220c7451b466b8cd65e522fac26f016617d4218826f28523a9cc0445f584de6044a64826f302223fc1888155099e53bc7f293070a3e020421389a52a925e7c9e094dd300617d4136963d0e961514bc58c7d2c1a4fec44cc8991aaa2d346a78c2b1aa12266986980f1b6917d69fd90a702aa53bc137981111fe53742138fe52f3e2694c019549080618ac76f963d2e56422c3a585451dca59d439a89ef0b4217d444c888f2a1d604613780b308626022c07c74105c22cbcb198ce4b013269442794c312ce5682c03cb2909e215443a589910da6543428e58038e96573abfed0c9041232941708c82afeb373426d8dc69dc329f455482e315bd1ac639f8ee10e7e1ac2640c209193e0b846404bc7827e2f1abf9cbf5185e0b845e957ed840e490abf2c93b0e05281e03181eb140e033c01250c9a1920b741718d0ea9670dbca594cf799ee351c1708d96afa71b744fc867d2fa55f8e4738ae6afa7177c3814c0b926e0142528d2e1278108065dc8c1314a2302c5f5820118115f3613690b0ab474264ad190aa97a32f4461182e117dd5efe49b92f6af6b14bc74c4c7d99fe31f2722c0751c8931f663e8208af63455c12e4c7d98fa0b8464c5429802a50a2bd4c0ab014624dab43c14b2aaf28ac9a54b7381fa2dca8c0d11f2301114635585a308a14f9e1d893e72769551625d90869d0f3a1c50383af27cf00640bd52e5876a26949489559144a39aa91bc3ab075a1644aa24ed39da648dc76b83c11d9548de1e183c71f7146a60488b78a23f48dcaab4ad784de18ac56b9114a1d346cc249903a9fbf1a4c7ef4fe7a5d65a327c3c6e50b1d186630b86192649048611381209a2b315454f8d1527ce355a7b7cf871ede3f8c90b8fe6a1c7447c54e50158f7e406c06983b08f8b1f149f046758cea5e0a565c26f0c5640542018acaa05f54c41229230a02b438c86c8f07078a43a2805c23f1ded051e0a380d32d0d3b66972900b205e4052762d1a91d8a3b6266dd0a7221243ac82e8f0d0b4a336c45f50b3854a42cabd0c07707fd5e2e4d28e6b25223b9288ad0a7222924e616b82d525c207842ee8938aec31efc0f082d48817450489185a5081523f636288fd2d5e170c35147918bf618e411c87910b861b12bacc07703d5252673086e112fa2522b4dc3a112c55a56b599100a633025404c8a3f2d6628da973cd152d665a6a68acc55044e34528ffc2bf24aa446636a8334a22b4424875905d30223e42880caeb0126293287fd5930e123edeac996949c1715a498688751aae47fc62a47e584c62694aac863d12fa185c2f195130026006400f80791f6e27e418581491c15102e8a08f1922461f948314405880a102c20890fea0bf1c9c2e24edfa23243cc82f8edf263110168799115080a4402874d0e31e0e436482c802d2631436e31e83d500c6603a4f9cf9b1f4e3d9c4f98ec895af5bd482680372ef92b2e86d977d2a0d27f697385cc881743bc20590e8815f28ac05749fb96de356418b8d3093272b2c4c98ad509aa2b7a4c9c4df09a22b5a4b2c20913fa27ea03fc07f12ca264a826d04d21d54f36b7d8154981b29446058aef181a30245dc8bdd03de4f32babd7570132025451e575796de024455e574d8e9a1bfc2ba44c189823d8aba5c1ab01655bde21880b28c6f04fc2b086370e5e5ec4b7b57498dca4e7e9cf8738942b00d403894ed126e28529f2c35727ca1ce2ba3cd2f1aaa400c6da4233846609724fdc9fb04114f5e9e78beaa6af05241d58e890b860b6a8a6c5a50fc942b6aad93570f7a02549eb404f85ae013c16a47e58fca22b284ac6272e8d3f7e34a83b09f470b5c26182d49ef73dec7d190ad047e45327d1c245048642527bdcf7b1fbe09047d1574781aa0972ba0cab701222d9a85cd79d086d421e39c897d0d453b7e01680331dbd27be80990f1223627bc85c4e8b9d1653c27bad0871eea3e5a820c30502f519c640b86a9208119ae03984328b0319c42c0866a9f27) (q (ReplayFast.packedGroup 6 0x570a4efc9df1b4133fe21a84472fb133ee08396da99b720e420e4cb9867a5f42640c09301bd3126393872f0e6615825e6c5dd20110416082829293bf28044ef4b859aea37cc6fa88431ba92b5e246917695973d0ca78495392fa16724a4c95325ed02c60cf80b080bf017c3a88619159625dc30085fb0a0e48e44a4959329dd2b2e02f8a178c325e0a4fed3fd0041261e1558e6891ff41448bd9043092240a22a6c5fb22c512065c38091159d101636b851c86e313e41ed42cf835a4af202fc2cf00be261cac0405f859e0dc40fd9307080a017c4d14405859e261ca7442cf86e20b3c3a58405035a564c716863c880b1d2c167959308090b3e1b8874b03f605549838fe529de490416781b30a9a436c27d42cf86e24bdc09c94ef03f64c1c7f292412486261ca4282cf006e4afcad089370b1a01cc75f848113fa06bc47f49fd930e56844f9c74b080b269438142cf84de0dc497b97a9027253bc0fd93071fca49049218987290a00dc95f95a1265224dc2c6943900e63f9c4f98311035e495420286c71ab234c46808dbd1b8a2af465c81f50e820b3a4f9c98706e252145f08aca930f1d2c1b8826f06665a2c72481292602268c0f181392f52261c37c86e7058e4ca419486391995261e1b8812902aa0ccc980968b027e153427d81e303f607643a590da92af101c80b8493226d23fe72886178c2e320417182dd1a15195667d8db48beb17d47ae4617990233bc16f8d748beb4bec7d98fbc8817048c093819711f63c5a1b8c40b040e3aec30b86010bf62944302826d06e20ed43a590a71cd64f2c31c86ff0dce589c33585f5179a312413183412b0a45a4af745f58e960dc41da840b1d76081c735861727961b9c33585fb0c0a17d432a979f1c72583c3f2ce7d0f23384c1e28ea88cd7076c0f3960e8cab48dc7488a248beb5c941b8440b8c2e17d437f86050c021ba42fd8a5104da0dc41da874b1cd618e42058561210e4fc45128a2900320134bcf97db2daa20d22fac6550c2e18042fd8a5104da0dc43a585f5214e39acb1386390cd61f94be682630f2223f680595e08fcb589c1da84fb02aa4b0479b8987140242a2335ce6b214e17ec30286010e9609bcaf0866b0da61b5449d8bcd074655e47e146558c2e1b9c3008371076a39ac31c8655283a086ca77801127e1195630b83710c72589c85386e704de18042fd8a510c0a09b41da874b0bea195433584fb2c4e39ac1da97d525823cdc4be97d32d2642a2335c561068239f447f8bcd06de02545e846558dce17ec30083b50e963b4c710856109f5185e13688fd0cd6133c3f286550c2e0dc43a585f5277a4b9494888d32796052468a8d0491fb0dc43a588fd02924b9247ec6550dd61f941b8874b11fa0ed473592e52ab25e2c75d84b50032006c2a8935d1d4e59fa47ec7e50caa185c13683710bea09bc0aa8ed3057e29b4be68095012246a4b698b1c8cd719ac0aa47e58bea0dc41da874b109e39ac21e92911d02151466d46558c2e0dc41da874b0bea39ac32a863c8d8b0244a2e4655a522259c3f293571d8a5f3230bd0a706e1102e1a094ef057e0cd21b8c40b0c2e09b456b85f504de46041b886c50c0217ec37d8a5118fa33fc15f86548d8b382c36248eb9cca32ca362c26f06e2185c205918104da2b5c2fa8c7d042e0b04abe8cff0ca90dc62fa8ad704da185c205826f23021d2c1b886010bf6294463e82630d8a3e7c68d86d52d511b1667f86f91f3e346cac294890cab578c7d88fd5268e3d6a1b8c3711dd64f04393869b298616d42f9c2bb0d010dc62fa826f0c2e102c8c0826d15ae18ac63e8cf72d0a23ac68d8fa913e63e9c7648f671f3617cc02385bd06e227f2205c9570c2e180420586e9142e09bc2fd8a51165209b456b874b0bea18e41ea83db099e13c447e8b85066a098c1a086c52afe1e448438655260e5d125c2c6fb2afe0acc98394ef210e28a441a8e5117a25d5c7b78b8511d923f637d83112afe4c1ca779087145220d472895428817285c4ab860104da1d2c20588fd04c6560410d863902aa4c1ca778013002a0f54278894929024f8c96f8e5117c123f62058a1704de255c30085fb14a217b4594861704da2b5c3a585f50c720f541ed84cf09e231247e183dd04c61e4447e90a9210223fc69f8bd10a5a3a8c8df89490d56470a69fd5f110ee20e435a80952db214b420d48ff91fe4202624c639179a098c3c888fc881709b42fa8b2904de0f6c267840a942f09bc4ab86010bf62944594861704da2b5c3a585f50dfe1b9c69f90b12ffa098cac0863902aa4c1ca7783d5099e13c48438a171f6e57e45e6945d063a31227dbc26f081534fe4ab86f90dfe09bc30085fb14a22ca430b826d15ae17d4131863907aa0f6c26784f10f2223f420590a921022f3469f95e291ff292447f82e1064628ca5e6cbcd1ef357f4b638b4e88173e7c76f840a92af2ca430b826d15ae1d2c2fa929104c63edc4ab866b02aa4c1ca7784cf1a2a0cd436a92552b7616d43408013144e178c9664d1586221d2c137832b05660b04775916724aa1b4caec8d1492af255c705d5492781255e1ed84cf0a3e3edc1888b2904da2b5c1378957216229b4bfe81f7261a51742b480912115255e30b83db09e2133c7db86fd0dd60c44131874b04da2b5c2fa821706560afc159930729de255a624cc491a46) (ReplayFast.packedGroup 6 0x1b768e786dc935300d472c4843867e4c5a2a6c3410a9906de0db851d086253a410a82f92c8a1f0cbd88398836f14740db83cf084210ac2d7837f09e213d444284cf0436591414c82f9089a17b4139834505fe5ec48ab85df1002294428085c50b3a24ec73195cb003e01e423d8f17159a0f44854884313521484b668af720062d124d4cb352875210e883903716690e664428272836f22145c2900b04e6210c28e84350bba06dc27884f5099e0f5430382f91352455c10a97b125b608bc36a89ad0732100497a839b1cc526a617c8273283a086c7f293ab002a097496d89a908f6394430b8ec6970b210c5c2500b9086147421a8b85053209cc30382f9283a4c1c7f2825d25b64bbc92f8e510c2e5a0a5c2c501278106de0fd91fb170a06dc474914a9d8f2c8464f83231edd398e14483089bab183430787b2970b4c048fd8972908709cc1a2825109e213d4267851d08060ed42f6851f084a1edc2d883d5071617fc2a786f30dce151452895cf12fa0044020801b0b3a086c23d82991baa096450e914d170a435c71087a11d8e398c4214ec7a17a418c90b914490873f14763856910f22154421809126662ab2421d00b1702210c5cf4b85a76e2e128a6d2e721ae3ed45e88e211cc750fc35580310b4a53f479f4dd585320ed496996af2c6e52248a68dd511fe17d47f88ee91cc600a444f4dd59baa4ede7da90d72672024459a514d982a4b9c47f8ff11dd24534a1f53ab87a22b92825d3a7209520069d186d307e6572a1ccc27307aa0e6412e95a92c7a10d2142c28525c20b6c4a78800a74f0e6c8454b43862a2d0a565cacb0bbe58428b2d1651f194d760488b2496770c94afc831916754b9e57e8c1d185e296461881ef10fd0f461e896f8a14b4294192832117e9429657c831f16b127eead88bf6851f03f41474659a3d643d2147d4cb0cb20a3a28ec51d02aa56cc1ed451d89e213d48528eb72a0a1474ad985b127aa5584969451d9d6e54144ea85ed058e3f9498385b12bee381c23e93d52ac224ec2ee86dd0a3a1efc97380b30aa23f0c72889fb15994b9e4d18e4925cd3de67bc96c8a67b2bac57c8afb122e28b297dc09314a54bce2ef9585276d305660a8a52a5cf54ac0599439052d4b96a859094982b30545f78c212d821fea6eacd751bea2b4c6ea90810ff5435e881910d21fa43ac86b8f90a5a70f548a88272a14b560485251ffa8a23312852c15523fe4b94278950513aa17b4a7790a50d4622142d8821b2ebe4f5400a92d319aa4bac72850a5a60e47fc97284f109ea54144ea85ed223a16c410d975f0c1224ec00a92d30bba4bacafd90a4a5cb275498385b10436558400a92df052a0ab2643d5f9190e57fc5da46cb8e9a150436552d396422ef453c8cd3193e5d5c0f787450646093a962c09117714b0e04a8a30a537096c1394bcd979a5d64bed51ffa9d247fa91bcf0504e547fe4d18123024e07ec4ea948504e623ec8ff8dab246e0be40db816b284548de4d183452b66102c1ed51ffab86532c09e8dbea3a31aac75c51cb892254828ded8032219312638f8c48a36307dc53851afa5e62e2c6ba8df30d7237128d4d60d052d462e8de917b2d21460e2989852a2f71ab435791c6a2ef05144744f0f83ee5802784c5af07b53b46a1f9170966b2cd45c582e116a53b2e7898f0909223c3a68ececb1da2124476d4ce799ce058c0b082e11a3945a699597d522cf00ec510516382020a3a8aac1ef01264b2a566d13f228a44d489d848d09fe2b328a8d29b04b919ae0e9866aa29f0e64311844ca293524cb165027a04e35c289bccbf09b232ea896c7bf089e188c1d850dba1b6129c2469034a1ff28c42988a7c9fc325643df43d19fc20f4281bd0db235e125481b50dba07a46d424791c2a1172684229505186820a3a202c1770809412e01289a1278d410e2e1944aa0534b4c9624e579cae460a80bc74d27553b36766817f1dc5402e59693d916a93bf61dc8efca013408481c83c51dcd3f8e02680d699b3136466c4fe1830606147ad4c0b98160092156c2ad2032451415290bc9f6f07cc2b7434f869e159a319c73d0c651ace39f86b29f67497451093a7025912fe51484be9f531d4c505450f8ae2143a7d3d0310d0123b66448c99062e2c6a293c9d70a4e23b27cdc4b508f93dbe64f944719a10ab67b79001055a43527b7c2a1054640f27b3c1db03a606c2566cdcf159a35bc3fd8dec9e6f3cdc7b383c1078e3c8a7b3d17107863cea7aec5cb2e593d5e22383d49343033c4d04f4386262cf2764d1c722ea0f1479f4ec583ee21fa17cc72105f1332e0808cca9d871c842e245018e3e1402754d33d2af12b0627084d31bf52afe1d1869c834311e497595e92b99065e0d0819703d52a5677488ff2aa63fc225fd2fd0a1612fc2454a87950e2a5456087ab157d3a8e46a932c9d23468c1e28f329c4345c48d88491238d384e7108e129ccb24ec38246598cb2524a56bc6d33081110e76184431eae0f14825817f1fc5122e51492f088873c7489383c522a10f4e22183d30916128c56b448b87a6122c8c248ed93ae23b4aec4e219c42125c24c912c9c43453c25191249a0b07ec6824d0b8e3e342a221d1cb0886462c24291d09c2745248aa849d224d149eaec85270a662e5269fd1af238612448b74d15ae6635c2685c7270e5e1582682c1b925ba))) (q (ReplayFast.packedGroup 6 0x52f426087132b261e447fb97a32b5e10c4b81479189f6032400094e90b6252f4073826b049a00dcb5087bf09821c4c15c94f32636203c73e879117c3346c737480f824a052c06496a101ce080cad78f17145610c44ad817b12625592389c20304de053c98396bb28c604e433d91a9058d13062d894e9006e53cc267820304de0364188957f2b760acc0a7930729de5aeca3191212dda275473584c1204517ae33d860728a10e86214963b0f7d0006135800081f33b2c02c90ea8003032401b85eb09e213e407384cf04060004ac98713057e03e40a5880f282903e606c82030192039c2f583b5099e13e4278800104fe1c4c10b82b9057e04941ea9593080602844b183a101f2395c78b8e7d254a3cc47048e191c0a4202389d593006e47949138a2101f61c4a407c7252a5909fe0a5975f079e381c09280a1294e258a000c037076a039c10180d928c625ac703807307aa203c5f08203248600dc4b594631c0e53bc983814f01ce0a6403981390406036412692df2eea553c2c98f63052e5e94293855119ce3de4b628f29210200043bc87f11c8227bc13f4e4185ca433c16590789a7f50ecb604ce7a2a6449c78e91a50b523cc25f0c203248600dc4b5807328c6381ca779307029e039c040826f01b20c44add82b3049a5dd4aa785931ec6062cbd2960d0aa2149c8d795f31a7e5b145958b3519ce4e2a407ce07029e04eca77930724860ed4ad092bf0b121634b268f6328d204140c58e412022185c5f085270aa243823f2d46327e517ae3f2880f24121f9440784f301920afc101814f29de04e409d80372b76085c12689632f4601ccbba85eb075a467a407c0c901ce09ac40795a112475e8c8f3480f84060cd41a086d5101e04f44d49242901f0d041018037144244423f2c26b0192039c10196bb09f600d40a59593101e0afc15c87e51e02490449193171cea397ca1f8e768fcb5aec01a971d2b26203c27d8f770fca49027bbd6bb1e030afc09282b92b2601bc4c58e578e124c6c780480f9442489c0ee87138e4a1cb44288702838316ccbce40c9899e080c137969f01d24ebc954931d018a031c064810d21ae3aec27a84f71cae1c4c1129343300a5204a2f85910b16165c36b979d217239ac8bf8b5f1b1e365c6558c5d1b1636e46c88665284214a422c81c08e27542c86b84f509ee080cb4f8ebb1cae03a406380c5263a4aa49d7826b28be431c735803b283a1c4c2c5885105aa4c5c40783fd18fa3ddc7ba8bfaa18f5194b7d4d3f9a7e431a81fd03f0525435eb4f931d040603a406480c7018a435c9a1945f2d3e4c74a90c58b2839435e86b950b840603a406380c52d3e4c74a5c9580a1af435c10180e9018e0314b4f931d255252e4baf941d29ff1624b265191990e2ef45e18ae526622ed286bc4cf23225a7c98e96fb040603a406380c525524ebc135945f00765074389858b10a240441fe90932502435a8c8c20301d2031c062969f263a4aa4a2f971d283a10f421b858b0a8a1002808c851060d36e66c68db91b8636f4b8d8dc48db743bc2a99010860301e4180928702f6517c2a289310db543ce2d89560a18f30248e995daa11f354cb598db2a0df431c8c8918d20de485c87950238316423a7c0c14b004e3c5c8118ccc9ed33da490b8f80a9fb4a942d085a7231d53c6a8289d5248653bc3518e1b298716c43044bdf97da2bc418b8bdea97b0524b9b84faa92736345fe85f11b4d27d62c489f4a8d3490c983810510a12a561708bec83173fc4b468ee911fe00043b9877d243a225454a91d10596062aa28c93b2e05512e60f96b317dd511e5b396b3169950fe90b8e5293df0c8c18a89eea87734641918b3491f314bc47c5423a47656229fec0231a314ac603c8101060a4ac2600c079060a55acb844bff97b62ff45e58bff0f5630029f8d66716b14eae653930d19b920ae4158b4c81f303e49d553c7a3722bb49adc32117d14c5e9778d1a814f02840538936a3730c7c1928b4ca10732dc9ad4d1185ba0b8c6884cd999b20822642d0831909446ea3191b8a22300dc10d896b0b1a4c5a81fd62b207d404e15594fe8f3b43c488d9111202603cc3ce45118a2259829decbd906362baa9dbcca517860c8c592512b84ba4254b314f779eee44aa72bd3af2526395a59dcb3b190d41061a18fd7020201e482046dba9764b6c11e86db0a2932a66548c9880c3172c03053abad5e16729adc591075546a64ea9561235106f60de80008a7b060429e531780e2075a973d66f16b9336e66d88768217078408589a0a5ab095c96a52d38b860eca8fdc2a511c544de89b8208a127424cb65505f8e06417cbf251cf9fa640ec0bf91428343068475443738b4a0dca8dcd50513aa4f543518fba97932fc45e48bf30f562f62828cc8327b2335a81fd051207d02c605980350161254e70d8952a36329c474c8a7ca2f7176caa28e1aa29b28a4843514b8d3e330a86bcf792c3d40a624790eca04b005c4ba8cc2a0170194814809c9d871c7c7614fada3623292763c1d303c23c840a94e5980ee5ba2566c4df09aa2e3a55fc34315992a068bd91b88817133c8124345868a102a069c0d3150111de0b984768c47188c55f4233867e592a066c0cd04652e16193955486c73eb41d7411386c6044a36bc6d72b6d24c60088930828716340a14b4583de4d6a566c74b2979) (q (ReplayFast.packedGroup 6 0x30439f860b2be251ac43a883d088a0e2c02495f110f2215403380290e5e2444487964915ea2bcc3438955013a1d6c3bf49558e5e023c575802305c225469e08ae69293137c57949038182182c3978785241a20f443d84452be20e2c26c964915e904d60008a2c811f023c2968af2811f1cfc2aa89110002081451681f70ada21d443d9295115609b457d825f25da2b8c193833d017e38f495c94cf0c265c445748995011e0954ac58aed0b7a011c5a5805d15ea1dcc34381350d92220a476c25f15c520ae6d98e991aa5203e2ee983a8ff70b5c328859c8457174c11547e5ad4a24823f1c749139e17fcb5f47078e421c1a0a9d20f01bd040e97592f10206054a3e0c9df1b422804560423b926e08ea03ac14b024e048c0fd823b003201d44b98f80847708f411d88fb1b7d1e4655d809116d51cee2a781b88e6f172c840410b83b6042a399c33b066e33aa396cda71a9636643fd8ab08e4b1d342a586071cc91c4e323924a8c5f153c38445e38e3e609a2cac73f0b290ebe1d783d48b9f30842e58c228b833bfc86883c5218516563a18c308acf1c5ca91450f8a4a333a260c42f085a1c221b4cd5106462d9a0fec1fd06d10ebe1d784e9076512e6b6693f0816f170405b44839e7e471c1df919886c7436c81b4305803e0a1cae5430195f25acc5754203ac862fe2074cbdf01d22d0418a8b5081d30c741918d16818b57e459d93bd190d029e25c8f6280b70d7c02d409f8b7a088a000c09f2b26029c000809f024603a4062872d0e4a04a4a71870481d3029c04f800103524a4a063d3cf19350316000820301d25a7c06280c71291099e39087290e0509864ea95052425029e0008203013e049c091862f12aa524409d898b143d027e0008203013d012e1338f59095247ea000c0012faa000410181572d3e0c0402580a727e5012e00083010406055cb4f932b02aa558c135890312a2020401a9289258209bc79b83052a1201cc8968e892b260ae43608261262e0c1c28f804b21ce35f46978b6b0fc636da182c0010406055cb4f932b02aa0afcab14301840600040ab969f07b6029c703404ba2623c6c85f90df224a012c832427f8e9a1c0a130c6c1262e439c7098da881cf4bbc07340f992fa0ec2073c8ed10560c847a140e5808e3c1a064c61303e65af202cc3211779000626780c901ce0004a7680e50602052cad78f1701f213cc27884ed0406039ca7695630532056c2018951008200d4086807101020364135826112ba5384a4187c1300a32dc94292b102f216442c585972e3a4bf4219851f2b26529c61597e507161cec02c40f984060324073800129da0c04ab1814b04c2520c2ca928523e6000406494ed01ce0c0410195af28ca0c04064800129da039c78b826129c205e4ac187c10b2e0c14101814b250a01c465b98050b2a520c13595630532056cad7840312a2010408680e50bc6020426780d909f6564c13f94a713a610cc1c590870a3e1cec615805980b253f407c836322e2596c79d43638982596c79f848306c6173a260d06922ea485c86140f9a0ba3c3487580f906e9016683792a500b23d347888f411ea2120c2e7430181920004038803712d5062e8dc935a820b1b84376908681cb032400094ed01ce080c072814b12a2529c10180c901ce0004a7680e52ac63adc10180c9000253b407380e51e2e009c0828149076a13cc4a883a9028e12d475d838b02b6558cad7810d099e0c04b8e90a72c4e564c76489890102098410b94832fca10cc39d851f03160d8e71086ab09820d8c61744c18ace237443a883d26910d8e5ce83231b0d062e59588dd16690416064800101ce0ed4130807121061f02072c3b50192000403885e301ce080c072814f28c639ac09f813b027253b40388e892a3a130c0828a0925ca164c96d92eb29764984287874909f50416a7680710f8232dc2c8836281cb0324000809b0b1609843e040b59a0237141708d58800302d4064800109ea13b4073826b01ca041401a84f5202e4fec37386ff2b5e4e145f04105a9e600d4073810481cb02d4072800082b3352c67c82e11b51039627a80c9006a13b4073901727f61d3407295af2a4e54943998737042e1714ac98ea72fc9041673580e5a02e4fec9bc9641225a0eb205ac00109ee13b4101826f016a4fec3a694f0816b080c921826b000213dc27a84ed0192039c13780b5029e4c1ca7787e5027204eca31803712c601cc0728e891cd604140ac972b25b223bc98b914321ba33dc4ab912282b3085c10194ef260e13b406c8159058e11f47288571049a417a0acc2b3031656fc65841059b72352c67c8da905c2413205ac203248609ac00084f709ea0324073814f260e53bc3f29463006e4afc05a85890b1a56b4aa79469020a39ac98b8c7d21b90006064800101ce53a42d8824d006e5a843df94f309820f543c8959309f213c4389820304de05640ee87250e5a1c14b56855113aa541436b415981920004a7480e7049a00dcb5087bf29e613041ea8791057209ac27c84f10e264c6c775959302960ed4267820301b256bc51584030862256c0208c2b2152420440781591da2128c83f91c7039a3cfa0acd16f02b2016479c480f9a7e4ff4b604791840609bc0a794632a0a553a389c5b1040609bcabf924329de446a260c0c901ce0004a7485b1049a00dcb5087bf04d6) (ReplayFast.packedGroup 6 0x1d441a0854d2caa1b8c33986790d6e59e250cc00114a528060ec81dd25090396072905893bf43748a086ab2289265ec0e966892a317744a84995ab46090c3d049918b3a253c06644af89a2116429084af2669262e000974a8bb716b42ed858e8d9f10849dd44c59a1613122edc5db0d9d25e600f8013045e3c12057c001029a052c057496b8b66026a4aec4a91cf5255e0bf808e92ab10b470349518b5e10843044911829a24424a4c697230d24460009686913f011c44f955a921f000413949039c0e017a2fbc89b228d17362d085cd26fe17da476c8ed1e9e3cb41e08f4891db23b41e183c523b123b68c783c72309239e2b080f891071ce42c793930375219e9cb883e904f4e2495c41978e12065c8f8952c8eff07ec6584763889a1efc1e793c28eb71c7c4cb46a799c6582c678469f93ea16d48bc4685a2561c2a316c4bb2c1d18762c8858b2726456a21fd1a104e50f364a7827287272ef453c8c3b199e334c0b38c8e87035e8c3804343b0d209ca19dd4e52866451a180d2fb18110bee97583d285e7497ca5d946c85e30f641c0413582c64d9a04ec50b1431023e579808f15f2081c04e946515dd0276579808f15f2027457d8b2915da0dbc20182f307063c8a04ecaf3011e2be410382f3000228b404e834315de04d4575833b15fa0bc4576836f09c2172c19b83cd26be219c17182e1104e20a45788ae315ca2b9c3fb88a901aa3f5c12e948b02b63bac112871504ea0a0417d8ae885e32bcc047830115f104d609a8af3011e2be41788af3011e2be41c985cb15da0c06486830087271cf4579808f15f21d641a18aef05e618d4454882907264dc4576439386de13841e6434395e6023c9fd8af886772bcc047839285e72bcc0478af90e9a0bcc57d8207013a0c041a18fa1121a490c57e8aed20da2bd4245833b15ee1504be295652976076c96d825d15c65c0432f86650d962b9415a8eea86772bcc1798afb06020d0c04e808f15f21d34103924320da122c57a890d08b24fec5768af315de5bec1b7916a866f018441f430195ce2bcc0478af90e9a081c04e8ebb15ea0cdca77814f02aa4c1c09c84f727c62bf4be2830115ee2bac22c8eb710ae2b94ba4866505be444a19bcaf3011e2be475d8ae70e9a027419b8aeb067e3adc42b8ae5064e2ba4a24827706762bf4ba4866505be42ea19dd85509ee1bf43604337811e2be475d8af515ce0c0457e84f7302d0c060008a2d011e2be43a684d505c220fc403806110aa2bb401093050a822bda179caf3011e2be41788af305e60c045738af3011e2be404e813d01c65e02180caf50d0e0004516808f15f22ca4576826d15d61d0426981f505c204dc1a9880710aa230c25983bf11cd0bce579808f1d762be2178c11b15f9023e04784cf09be134426e8afd15ea2bb4c068695013a1d244bc8e2b14461ce4572925f15ce0cfc1a08aeb15d257e419a82771ca5079634a84f30d85023e0478afb0aca09b4575891310ea218418080230622079457e8a0d087e2b9416e8ae683cb023c57d826d15d6008c3a5809d05c22b9c09e863d01c717ec3009266811f0bcc57e8001145a07dcae2887b115621d43158565011e2bac99e830105c60b841888ae515ce274c09e80e32e5a18c432f85ed05b6552c38f869f2fc9038e5748aeb05c22b9c1718ae506220cdc94a87430c5615540008a2d013a171c2e486a701c6100c0f28ae30c264ae4178888283cb04f416d97b11dd61c7c34f8217057643ccbf240e395d22bac19b87430c5615540008911121e038c3b1973515e1038e3168684811f0bcc57e8001145a07dcae2887b1156483443a92950e86023c12f8ae301c64ae405f97eb299e174c07085c90bf200a40f242f3800228b40fb95c5110220343a182f315d65c3c188887510c221ec21f8ae70c56159499e82dd15ca2bcc455887910aa02743a4867b2ea22bd49ec802107162bdc4c885ed299e21fc571948d15e10bce0008a2d03ee571443a87f710c210fc573833b252a1d0c2aa809d2f6e0c4475b832715ca2ba4a298af704661a0c34a8af5026e097c5718613257202fc44182f30ed510fe99b809d26ee1b543698af315d22bdc39a852111a2603457a411f8c8603c408f41358c2623b2071d20315c5027609a8afd013a2bb407184e309b62be475d8af481c7038c57d861b15e209bc516809d15da182c397843f15f23aec57a940312a110fe0718afb0c3a2b8c30d8af104de28b409a8afd013a2bb4397873f295a4fac43c8875118620f49f0826d077e2bac9e097e281c704d457e809d15da182c397948b115e21f44228001145a038cb8d8e3b15ea0e2ca2294f7099e5ccc57c4135826a0e4e08d8af8826b0004516809d15da1c84397861915f6607435e84f315ea4dcc4b78af0813b1c8404e937115f102761c9813515e2000451680c103ee240c04e80e0826b10fc1c980e302690e4eb0a8afc81c72bc43138ae3017e186c57d860b0e5e0e4c57c81f72d7a038c5769875263e483457a887b09b257c21c9c61b15f61c84305872f26e25a645768af509b6522c2e588a91186246c9e08ae711ce0b7c5758eb715c9038e578862715c602fc30d8afb0c161cbc0fb96bd15da4c7c57a84d92be25fac43c887510f6171c42a9295241a22e40718047005201749e0877315ce20741c993d8813b25240fb890324e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f860ea960e9f4307548904f8783aa573a37bc1d50ded3e060ea93b49e2f075478b4e6183aa39827bbc1d52355018e0ea806292fb07544be45d783aa175a2c7c1d50b1d386e0ea8e1a9bd307546f44cd583aa33520cac1d5032933360ea8ccc996307546584a2b83aa28aa514c1d51451289e0ea8a26944b07545124a2183aa28827b1c1d5248123be0ea88ee943b075450e402783aa009a39cc1d50e7107ae0ea81ea9ea30754819492982c624a27a7c7570a7e4f2a7a4cab117fa02445b14f43879e10ca7a0c2e1165d3ce615e92269e6b0afc1ac4e87894a3a1a799d2eb03aa58ac5144f318cca40f25ddc209176e2f145dd971b177d173e2e78bfc963729cc65a8b1b19124fdc61a4d279a4e3012796cbdb01222cf2693c09116d131765308091160d24f60f795168da32ac46d38d271b46059c62f423d847a461a283c013248908f60ea86790cf61d24000982509f213cc62e8739127a3e1c36a86d10a0e5edc1398a1f047a004c10d4c5d8ce619e4000894f18ba1becbdb827298bb609427c84f7000225bcab886790ce6253c267867b2ebe568410d8c5d0026482cb2c4c5daebe56847359281086e2fec6ca8aaf1b265f9c62e4567ad7a172c2b34c3784be30da794c091295d3c760f781f1153f000454f4f118cee19fc2ce4b9987162e62787c3dd27b93c069878fe09d970b2492f4b73848a4ad2186c1d50e3e1c9c397830d16e526f61da89bc9a0b34149134ead88465df2743c4a320793966000918099b74f1c5db8c9906462c6a2a6ce59215e08fc7f6452b812614c466d856886035d5c180808e87bf14ac1ef41e78d5640f20eac1d52e3a15320f1c0670ba24dea0eec1810009075674381d529e615320ead29329b615342d7803f043653ac2a681e303ce07540ee97d5029e04941e7976300fd11fe20f847e9d2f1a243594e878002536a536c00114d9153602f854c9cfb193ca6b4e7b8b5a457c4a2858e9cef12d4a864e75853e5352737c6ab2aa1397e4d0844e9127011c72f86a91125397e1e389809127224c75c4e41881e390272bc4b51cad396612082451efd395eb83801f2f2d394e1e78e8e9c8309142e88067256a50cc9714e198e860d3a704cfb102fe448a702ceed203a102c25291d48a2705a4289942b23e9014602889629b7f4b6cc0297b925f136e6aae97b925b500362d385d3228e225c92387df00193686177902c801b190c00649ff806e4de23ecc35f13fd0b4616887d8867f544c19f42558c2609522f5c5eb2dd511fe23f924d002600547564d9980ee26841fe4d3f8a921cd2692c8b5255d345e00080b293530004a644931803224c20a1c59702850d061a089a895f71bec57d4a0183b62802488c341122104d629481348d0b035434240b1868202c250ac0011429323e3a68c8e9a170c9c9b14d0180024f4a066c6210199064e01a80ad033e0d040c94cfb83f200047874cf18b263a1a673c9592029044e08b811299c71054874433f867e4f9266fc011274d20062a28800978f0d04aab4ae58b262b922fec5ad2c51132e30d932f09e20e5c98f927909962f1c2fe9548997f0c649e44017802e5cc265bd3571d2d323e369957a887733ec21d4c87807a4852611c3ff1cb20fe25f0d4292fb12bf671792db15fa572a5efd0e70f223e325a0ce2f2dc92bf6009972095f753ac730865115f309649794af7abce215a57ac0010a392bce3a490252e09021e043826b04da1d3c6ca8aaf10ae07fc6c9825f23022bcc71e8c5c8ffb089c18e87fc95e72bcca428b5e95e7215c6c9852f1b19021e1358bfb155e0c442f68331064e4604692825f04da31746ca808702ce364cbad8d9095e360dc1c349a783f6269a577caef0e7e1d046a84aef9b6a1d1c6aa4aeda9a261d2456ca7301222c6a3b6c3bb2ada1db44564aeb8596554c3de877b2a352ba61e395111126546a573c5bd20e92b9634c902a95c73b3c79184091e652b061e8808e945b076c0e981b2814f193c0534a1fa12a5c4c8954763878a3cd23aec75d057e1d8c059959309821d7475b875d0ec64d2c036805f2b2602ccb1e82bf04e658ec12e476382521d720a2c14505a919663b18659222d1d8e3b1910f092243ba3b1d1eb091a43b23aec0350eba50a4096475dab2653a43ae46c9878616a40ef45998e3e1c9c397888286830d042a6c00129b10d06aac8307a9e6017a147c6c904f6337a11ac341039e076c0b69166835b07ec96481b4818f031c65f407580ea06b40aa41d7883e1d8a0d8d2fd0e6a51020d6c1ad03f605b403a812712da04a48fc86c125a24b340eb41ad83f601d4093896d035a01c411a832d292d06b6094812300ea05b40d697b72e6e06c4147890f024e07ec117896c851f05b4147830683631d44968830b0012403a03ac16d068206c40918129024e3c5c47d89a100ea06b46d587490a9a5cdc81f407580ea00040d8816d06823c5c0a580b1065a47b20d8c075000205b40fd832d03624ca4a1c407583f601d40b6854f2e1501d627c816d0682048c0938f1711f626842cc8547035601d427c84f3024e05b41a08f17024623ec4d08a1f02524e44b9b828e80eb052c0fd95a900ea3914a40858b2171166627c84f3024e05b41a08f17024623ec4d08a1f025207ec96e85992e6e0a3ca65859700e9287e0d481ad2e4201dcc02961708025f642c5979c8a9b) (ReplayFast.packedGroup 6 0x1bcc33884910e223a744ea85091452186c1fc4671884a00c41b28e8f0ce2205c45f8e148e2312a42488e272a823a72338c5590aaa1d9442f84691d3a395c75086a907821392209c5570aaa242420984a32dc1150e20483e3105a496a1dbc3b71b4914d67118ea5082639fa1b2c3b906ca0c1e927838e83970f043388364838700041838543010217b475985570aaa2b1c0e581c301665bdc2018e471d4a3a4c251806b2ed614d20e5c0810bda070cbb48e7e83871c642ab81c303961c442aa939b1d7e37f49658ad88a87520c13185ed010200042a18a6300e2177c9a28a09158f00dcbbf4a638e32156c0e181cb0e22155456492cb1bbd150ea418001010217b438c855b0aae070c0e5871114c61b7c21487b70a862b1c9658ddc94c7098ca4146dfa736345a2a1ce2f0dbe00049d185432ded286e0188a0d8b5255321c8c55b0ab201241dd8390867f101c1f042d185a222e211cc239067e33342c88597027a53124e8c9cf06b5272e7fb9186934b286c80a49a1876211247b149719c1a11e2453c9a524a9213e98381b28f5307ec0ab477189f21b023abd48f04e5148e1c18e6a899700044e842f789ea13b427b800105ed11160fa94b685ef36f46c68d591b8a370c55e84db066d044e17b811b099600041398c710226000453184cb18e60bdc5d48523188a5edc10283311d6e0c9c1888b0b1876312c048938d0a4a09dc28f853118de319c36982f307e651c47c24113899631cc3a18ba90a46311417b84cf09e631b4347844518ae5edc10283311d6e2c2c0898c3a888b000453197331102203417b926b1d821112265cba90a4631142658c5f05ee09b462b875718e21dc426780232d660b741888a0d18751dc617b96810d8231b433d84d718760b74ae3475785ee13dc2be464583f64a22291d73705ed132e90382f6888b2c2c03a8c4a85ef19144538645088a31c459482f6888b31d43a086450002298c2228b0b0e96132c633860517524a444d580c118d5132e2228b0b0eae53d2222cc750e821d5c0008a6303f61dc461d87a9099e13646368ba924d2235418f880b108a11146338523280a31bc05c816f1ec5111617b86450002298c26583d918d60e2c06084450c16213a3d4c75700451dc63ab81292e8205523abc75718ce191417b8c75165231c43b88c5705c60b8461d8c451c922c2c29880a517511dc613686448eaf191417b8b2918e219144538c750e7e19140008a6305c60b8461d8c451c922ea458589ab012224a405c80c118de1dc46354645921e0d9e17b826518e631c475b8c75040a0bdc5a58c6d09b21a1c39e8c3b1752044ca428b0a82270004531973310f6483443b928d10ea1fdc43c885503ee25c4048832530ea529497681c7039202f405d8327030e12c4625864502250bde3ab8c6b18be31d41b38c7105ee09b462b800114c61cfc27180c100460b8c1708c3b188a39243d442f798ea317c63884e305ed0d9e3ab8c7506ce315c0008a6318d603043a0939b0f532c2c4d58ba886cf0d9c2768c6d0eae31ac62f8c752e3609b463943678eae31d46358c5f00024ab42be8c5706ce31ccb8d82e118da32dc622475798be31d43ab84cf09c61da4638475798be31d43ab8c710f520bde63989a118ea317c63888850622172c0008a630e7e52b443a87f703ee33f4b9685670e2a0cbc19394851876312c585829f05ed268663985cb0002298c39f94ad1102203443d88ab10f2230c62b80232d665cb431888f705c60c4432f85ed188a30ec3ad82d918965d0c5d447a98eae31c41368c572d6631d462b802317520b8c1709003064630ec6228c4b0f522c2a453c26d18ad1d5e4538c730eae31d40008a6304da315c3a089a11e2a4e6c1958b0b1752312c04889cb2c653c564538c7304da315c30d8ba91e2a00049cd884f01660c047cf4f158646421a4d0cc75114e31cc1368c571876268478a5087a7362c2a78ac2e317520c7c86e49a198ea229c639826d18ae30ec17180010c361d5c948939b109e1bfc0598c67277655da453cc5f1342315c42b833118ea215c5858ba90622172caf58c670be218c445387cd26d926860008a6318be31d41a3833705c60b841038c3b188a04f478a968b248604ac09289a11fae421c0a2895f074e0a0415e82b50d96408a843c12b024a2684b17807b22593c5678a84ed2bda48ac15a81292db256e48734b43868e5b041918b42a1071c2488c8700a0eb41bc139479790da1e5a456c8ad14e6326465a94cd19590bde0b082f6a0df189412e436798ae31cc635836714c541b604781f103de293273dca7919a6327ca668cc483ab075473d40a783aa029a2ccc1d50b31265e0ea8996815f07540574e4583aa391234fc1d50d3d417e0ea974891070754441409d83aa02723bfc1d50efd239e0ea88e68c5b075431644c583aa13122edc1d50bb503e60ea80f884c307541304fa783aa3e9a826c1d5273d40fe0ea92b098030754600503783aa459a082c1d5020940ce0ea916292a707544a9503183aa45ea815c1d5229940960ea923e979b07545e6448b83aa122a25fc1d5097d3ece0ea8fb2999707546654cf183aa33c2811c1d527cd281e0ea8a068c6f075431b501d83aa421a80bc1d527c540560ea970882030754080419983aa06622f2c1d50bc9403e0ea90309fef0754b6f4fbb83aa3eea2b0c1d50ac1)) (q (ReplayFast.packedGroup 6 0x59670a81651cfe0e44412877d0776540a0b2c1650137000c2d9809b00d505960358039000616cc1da8eab071e53cc91491e310423abc20181651d250a8e2d686ed0bfe25f42ce40f59f1203d20ebd39b24b9072eadc82bd0ca23ce41968d0480d701ac1518e2680d7388c03580310aae15541788eaf082a072c75284a50e3254da0e5c06b05e23abc2d4800303ae3a743278e230ab6155c75581cb1d1e0cfc750849f0782150c74997ff2a02142423983971b450cfe1788eaf1d56072c747800303ae3a74711806b082a16a4327836d0ab2155473b84b5020e540432b8e93086e24646e383b50ae215cc7f041cb9c4601ac01883b903950bc6755806b06da388c2ab85550b4a0bc429a8ea5094a060429b922e85e31be400141d79c4601ac001849308d61d9440b88c51d5e1be4035849308d6212c436836d1c46155c2aa85352ede3a92035c06b076a5c7473f41c385825d7a035c2a31c46000c73f8e2700d6070c752818103ae5ecc7118ea50302075c2ad85570ab20bc419f8b7d16f613a4be3433f9c463a940c080030aae156448a959516e22e3474984172f8e3abcbde974f12a10bc60c080030b66156c2ac855516ea2dfc5c7840d082e3a4c75785dd18924c7a0ebc0030b66156c2ab85590aaa075c1bf93fb16fe2e545c783eb073a33820ebc55b0aae15545b08b671c862d920e1ce072e3a000c713855b0aaa070c0eb8b7f1ba2045c0bf8cc9058239c20ebc41f000616cc0eb8397089a5e9c327895883af107c069914f06fe000c2d985570ab215546fb84050c9e25640eb41c38006155c2ac853f038624546f192011d3a122427a8ea08387000c2ad85570ab22df46e784f51bae045c0bf8cc71ce204fc10397ca80d705f41788ea1060e3a947038e150806070c435881d00d61cac74743078a9e381a178ce271c46000c2ab855505e23a94bbb8e9d08fe1be47498eaf1d7e153c9cd840f1b950bc6267851f14250a8eac980028387155c2aa853881eb191c07a846e83570f042d2837882cb20c41f0406b8ab61564bb2400d80e601c40354003801a3acc711800302ca39fc25482a282cb0034711895505e1000e178800d1c46000c4aa8e7e80070bc40068e2303863abc7598557006e06ac74e8469060e000c71381651d2506ae70a802d0b4e06ac1b9837b1022494c19f89ff1d250dce01b840706e506ae0be81ab1c4e21cc69f8e5a86e74de47494307806600dc2ab8469116621240018403116a3a4c957807324ae39c2178ceb303863abc2d38ea505e20c1c73f84112ef621bc40b837b005a3852183cea505e2070c757800d1c46381c20184232f0e3a4a178ceb3001a388c25382a3823e389a0d4c1a91221047e000875c801b3acc0e18eaf001a3a942098e7f023e389c2dc8708823f104c73f8ebd094e0bc474984170aaa14f4437889d11ae391c03e85e910e222ec0c0802f0b4e236408f85851cb62dccab38e70801b3acc0e18eaf060e3a741b98ea10ab600341518e7f08fe5c743958e93076a3a3c1f28eab2f1a20ba151c3071d3a0dcc75080810aae15642aa836d09521c44284979b1bc5003675981c31d5e0c1c74e83731d42169c2ad8e2701fe0d94738824524663a4c23f98012e0e39fc72d84b5082a0a8c0068dbf1c8d0dce1f18e7f082a12741b98eaa87c70c1c74e855b0ab2155423f8e930ba2103c1f2883324a6217c44b971d076a2dcc73883651c4e1284273436581fe3a9a183c3071cfe0d94749848707c63a92243c4171c9d0f8e20f8e0686cb0c1c73f855b07ca20cc4178765103e11a42438ea12e3a3aac1da83cf071e3a3a183c031082a22ca178c0670ab6155c206976d1059072e1838a0c83873acc0e184bf05e239fc2d583b51c46246474981cb084a0f8a0e5c0311d560d94750849d03950d961da803126b23a742d589191d26177475584b71c4e0d942518ea50a12550472b83f92f424a744ea44b7876a00c49ac8e9d0b56246474984a91d560d9601883651d1e395c1f1c4131d490bc625f83b503860bc41e78e231d563a3c1c788211062381c201842107c63a4a178c4bf076a070c75985590aaa388c75082f1080610842158e931d4a0f8c24c977110650bc675081c31c4612fc75982f11d26019c25b84e50d523aaa272c3b50ab6155c2ac855509ca216c42e9253116e0fa42bf85850ccd12de25095b31c4d0bc675081c31c4616bc25f8eb30aae15642aa85dd12a209bc3a58eab14161aa417884b72f8e0fe41cb8df8896f30bc6e6809515bd0bc62d782f080d738fc0358e78891728a424592fd096e142c39c44bf8d9e39fc5048eb30b562b1c2a184a31d4a24247138a09158e3acc2d58543092224645318e9d097e2b6425a9792897f3acc2d58a09158e150c2488e9d1232102453186710ab6155425f89d50dfe1bcc97e94d70d963fd46dd8c0f2ce62b0a25fc63b0c7212fc56cceab07723a3a563c1c31c45298e50486cf0386298c75943738ab2155435483c109ca56341b94a639c4639fc75085ab093a150a504c6711d252426367867103861c4475941cb8ab215540e5482d8aae1554206976e8e33205c0c097908e23388c7498e7f0b5612a42a146cf8ce2070c75985af1c463a4c36794df1d491b3e2ab8555081a0f8c419886f2f3a389c253976e8ce3070c7598e230ce21b3c73f46718bba3aac2098ea5084a) (q (ReplayFast.packedGroup 6 0x2434598840f09aa2dba207c2c316e2102c0048741000228ec0fa8353100e230c5bb891b16be13d442a89e527b1102e2058131169d102e00482e105c62cc458e840f16ea11a45af840b16ee103c5ba8411afda5bec02f440b881e2dd41038001147651ec09e82c316e20024b8d8b6d08162c2416d909501aa1c9c16a904105024b6c2a095cc8817172c0fa834708161f92207c00905862dc426c83472d66102e18889d31ef10b0e207813180121a9420b400996f25cdc2378b7900122d3c0478413240e102c5af4009966211bc2088b77000228ec0fb8b79124a249c1a3840d16e204dc347800916be11fca5893732d664c445b683111ef20e2ca47813116110026598847705ba2c745bc846f081a2dc41a397fb09f21b0416192c125a200245b7830b1ef2260a23bcb7908222ddc237840d16e2000451d8477122d1046136841116da2de4bc2804d92ee17ec3008593009a5c1223fc46f16f2135c2068b7088232d3c5bc875108de10442778b7108ee09bc51d846f169e1d1c0fb856f2d664fac43a887b1ef24a5441e920d05da52bc01489dd2842509c11f900a882311bc3a3826f147607dc5af8263161223c42088b7088ef13445b7447392ea3352237cb7902362dd220bc41708de2dd220bcb7904da105c1028b4b16e21364047841384da2ddc0008a3b2fce104a237c26d16f2099420b446b89b25cca234c2e1121a2cc220bcb7716be000412f8a3b16125c4445292952572105c59f8227011d105e20b832710ad105e5ba800114761cfc27194ad10f622ac1368b770b965304209c25f161110461a3840f881e10345bc440f969e103c17081491661103e3a08001147607d41a9880b10fa3aec5ba96dd295910362799680881713745b7440588fa052492f4381807616d4162838102590fde9a7803d0a9e3ce21f2cc2d2d662fda0a9c1532be10f8e94b8e3087c31d0422243cd8e7e2bb21e0c3cd07860f047a643cda31a0f1c795439daaea5fd426b84e31b910ade0fd96ba85234f2c27d425ba13a426c24a8ffa84770fc4822405980b22fba11bc2b70ca2515a07ac0010df603d4b958237056e1bf437886e50ca210f42da821b002a577c15b85b50436005450280130ca2545402f814904e610fca8693152296523c12d8e311b5908de15b865105260054add41418976407207ad72b056e1bf432885b301ea0a541489843002a007c3409229028210e207ac5b30ca20adc07a89450b665e0c34040f5856e03d407e85b30de21b9411b888302a908de32883270b660f3207ac651056e0a4c2d986f1046e251407a42378ca20c9c2d983cd0dfa194415b82930b661bc43728a230c3a475a0dad14b132105b61ea8e7707b5050637886e5144625bc74240d78ca20dcc0b6833106661bc437e832d30860a54148801f0036050411b81b50332035c11d95492e6a187420040d784b6035c94d42378ca205b4199832d05220a540a082db02da0cb43288333052a007c1488141036a066411b952b0dfa407c2d98432846f095c11b41b582da0cb4adc865106661bf414a80150036269a0b6c651073a19fc0b6829502d256e40fd923d036a153ca9540d78c36035a0b6c16d28720e7433f858b03f64d147eb91fc8773483cb99439d8ca20dcc2f943418dc21bb41c787390bae16b49ea86fb0df207ecb228391073a096cbd4834126010e7637d86f92b2606e21c8c001290d0e3e1c786f90df659121c7c64b0b5a0e06340837386e60e0433c957c8197032c3ab438186e60e3c1c086fd14250e3eb95837287030dcc372858f0d6e186411e437b84b2544a1b9c3732b26268a1b9c67b2b4106ce0ed8f670dfa06ca001c003197103be00180ee867f000c3d642f180061daa167c0030e3508ee37886e50e71082e33b867f12b107560fd8e45047506ae1999644834307ec427419f8e920e020c9c2cf0eb505962058eed1c0a3a1c82341578c72180413785dd1f7625d43748561204a1bec37f826d04c6055cc0281932056407475481651e8a0fdc23b85191d1a073c0598335281255f40cf93bb0f8213ec26396971e6e36320cfc39b12c505962ee83ff002605920c9cfbb0dfe17740c986531d52114c0ed88352f41064e2ee86010dd21bfc2b08c230342114c0ed8835202e00540b2d24d00bd055e4ba8561143a410c23e820b0a32308a07ad0250c7902c644886688137000452a406b9356071c4bf404d8dc20752006c3cf26d1000e001800d009a39fa001c00300d600dc70a802d25b23aac7338e331cb60f14575404d800601ac01b81651ca64da2006cea11d560034026849f006615642aa83c12b1e06aa026ce7f001a01ac00185590aaa41dc2d980391d4a126c04d83b509ce216c92694f323c6494c2018eaf07c23a4a006ce27009a02c400681cf01ea081c73f806b00e6000c0e0934f1216376a07ac06b03a607440008192801b01340358035099e003449b84cf02ad0036035800300da01cc0378fd71ec60024a1e819f20ee003474180f51ca9067e2ab85590aaa145c2bb8df681630594747404d85e2389c0358003000203fca698035009a0cfc0e781d1033e0dcc01280b100d601cc4854373a9ba01aa026c06b01fe00d40b2806d004a0134747433f80d6000419f81d900de064a19fc0030c9e3d8c97842f19d5638541e085a50ab2155401682f12b1e0de2178c4851d39) (ReplayFast.packedGroup 6 0x147c1c4863f06f601fc075c4cf02a901fe15982bf2e3a0ed43c9862b00fe4034882872b22163e4407590f7216a3c2c82d90fb06c2084c07881e281d744242dd85cd211901feaa482b305ae0afc188971d0cea0ed43c9826f260e05547f284f10e5601fc075835f0f5a1eac98687d917f11eae5958d0f1bfe37ec3d58d428fb34c345ae8c5b1a461ff46c147ad8f5a4c345ae8aad01222fe23d6cfc52fe50d7e15982bf0f263ed43d687d90b760d7a3ecd1950d562b9a3d6c62b0f5a4654355919d0b9a42823d6c2b3057e18ac1af86ab23b61734855435f86be468c842903920f63cec033802f08ed1e4e4818793014600dc137875d2f7d1e4e3d6972b04de02cc302879300bd1eb613780b3081618147724793885a229a3b5c321063e023a3b2cfbd1ed23ee2005c29f001506ce0e981b28eaf04a4bfd47538276053a3a8c6930d851c7610787d8813b1c7404e41e18e4e07820a1c6990285175600985d48c3b0cb430e40d78682035a38dc5b32c111c660e78a008d9f076c36742d583b60b52388c01b19bd1b6e2c68ae48677090c19d45f7848217da082ce6102091b66188931681cf0c44073462d8b2e40c204ec7290139078638f862c831705f40c540af8db2398a053c1e1014d00d601a80ae8d9f073c81f42d5839e3002140c28105a91a6e513978e8ce34b1453a46578cae14fa333c34514b202645214657868a026452343df8c2203041ef870d22a9194e04893810c974d84a574647aba64a3c46d463b894e12340c381c5096118e6192938c8c3b36ac13780d72ca9186e09887848be70814b5d45d5803e01c47824585a85a32922bfc0a303f625b22beccf91a960b7465745779dd61a6cae145758aea33d465382df1b1115d66888c848ab70d449ce96b08ab3594c7d945578e92273c39c4343809a0d0a2aac6933049154e327938e82634a543fb813082af17740ab8608830b06140044543808e169420481de8a7b42cc87a4537878a00b42d487bd243a206444683770be21752226c13726210fde3a0873d17ed072e2268e5f01fa4c4a04fc3f70395002e3ef921d0596380c005809e8a3b5c7479b44ef80760552266c3c71125128e1e38eb883c700a42d081e2870303fc32783808863128cb6040b18b461aac73782a9016110ae37d88850ead0d160498095011d0c3620983450b621bfc4428289000255841868a510bb25ec4139430d851216c437f888500021bccab0860904e6386c3458eeb03b60c347f243458c722afa144c28928164f02144c42b0c0a000437f86f9051210c4b0a83448863000437f8605051210ac37c8cd5139e0d160db83da851313bc37f8885085610c4212854b0c0a181c2ff800103fa1bcc37386f92e0a13ec2b082730f6e253c12c8289216231f447e83448513152c30286ff0de617fc30386e70df25c1427d85610c16312409f88850a9e10ac21884250a8a0a2428e84cd19e20d140f68d1b210242a4b5e8f608a3b12d41a28e6b1a3513be37f88850a9e10ac21884250c0e4b040aa8f37068a522498b44e981220cfa144c6ff2d5e0a2457c43459f3e448c89a8409185507f60fe842b068a0f6c37f86f90de607f42ff8607247214f428b834580021be437981fd0bfe1bfc30392390a9e10c42a5853d09d21b9c28f85ed110a0d1426784fb1056158430590dd09de0da460144ef9d3261cc54e4345a4724414b098bdf2c263a8c1b441fd89d207f41a28001230214da1a2c6f9068a1b0429e86ff15e907f637c83450d82441429e86ff09de14741ed94f32b6a07f2277d39b0c8a1f021a2c53d09d21be428f84cf09de4e6ca42854329be56241a283908a87000429e86ff0df213e428e44ef89de000429b44ef8a7a13a437f86f30df213bcba885530df21bcc2779751000252149cd84cf0a7a13a437f86f90a3e147413994df2b120d161a295a489df14f427486ff0df2150c352855509f20e44a6f834509dd15562a184e9000213e48c045438a7a13a437f86f90a86154e000851d2301150e37f86f90a2e14d229fc0092586023a29ec9f700bd14e630289028a6f5bdc7c84535a73613ea28bc001036d142e67d839516b113be806910d21d65a0c9a344ebace24412274c3b529be429a273c2a9054e40f2050c0010141139636d85532051136e1f597ae898f37b40b1897e897f2e845e18a472fd62f1225bd39b011d12964a896ab0899041e083960689472d0c68c44a18dc21bb451382a2893f3c241ec83db0afa127c9fd96aa893f5e24956827309425d3424f44a18e9a1be42ba449faf12127c28e842b2ea9127e3a98fa909d6270c4be85df22a1127637c86ff0a39028601c8eac80db0284038806d20e9126e81d910b1e7a41f4869811d80560b2c078811c891350a43e18f04823b0474243c47f0f2512163b9847fa43a1f7ca9a946e88ef011c134446f89e64baa234c4372502002220bc4f12265104e2c4859114a1055e31d81568823098c4a8440fa4560ecc2e182d688175d7c02f438f8c72259a1a9d435071e1402161c6e30dde1ce2098c161044e2722004c131169e102c00482c316e20d4c5ba84d900450d4e0048131169e103c594840b0e82000451d81f506a6201c42a841308222cc2209c00905862dc45948b5f09b64f641c58522881f102c0988b4f00121d040008a3b03ea0d4c40388c305862dc45bb891b16be)))) (q (q (ReplayFast.packedGroup 6 0x21ec38a860f0c1a184432f8861251a48344558d650c6217b42f880b52fde2cd40488aed02a6071c05d8043000e19d427d86990a8a1b4c1f58515096a1c2a34cc5ef139a5b9c6b7938d249214142338d248ceb19d40e78c9702aa5b9c08692488ceb4cb40be809115da071cb5d92c1021a325cb7388dc8c374ffc1038bd10c3617c431fd4650169186e6ba81590b96000499c8bd127362cd404881ef19de18c445488af10aa1e3407080c11d7635946b68d7d2e7a4f622ebc58b0b2e177480d45cd979e2a5460e45858c221d0ca354579a4be45aa2bbcbb504122f0ca0d8bb689a32b345ce84d1172514fe3aa975082870dfc0a190708a270eac1d685932ef112962778c4287cb13c423e40fd81fa048c09642d98e920dcc7fa417598420b646128175011e4e6c09181fb185a13442528bf707ca244c188887910aa4c042a48c290042490c5ea44a582ea5214047417582ea1d349b882d90a2605f40008a57094a02cc608853f184230946148459180a3f2c4b894b28a7f081c0be80010166295c2528c11184215e42a084f5180a0d0caeb4513a7f605d60008a5703de308416c8c25185a14bc268856910ee4a340ba82051d6e2f14b12988517c905d616c8c25185a13440be8bf707ca05d4bfb43539e025ba216cc2d91d7630b216ccc2106a6023c29785130a7e2fdc46a85771862137cafa82e320d62f545e282d917c915deb9b84f31c562f5416e8bc48a7f144c29f823d186114fe75b8bc50a5e000452b81f70ac621dc946962501522f92289c52f0d061a8434a8bd51862158c26f8879118657d45fb8eb7178a0b7c33286b286a730841a9851f290a2fdc28988d50d421a54aee8bd486a730841a994850a272fdc9e0823d17aa30c417084df00450d4e2b2869506a630c4188833109be0f920bacbf70ed62f147b083110a2605d4aea8bd505c230c4257c67b0ee105d60ed817902ea30a4960930709f258bc6188c2105c212bc5ea838b12bd144e0478513180a1b545fb808f2baa2f5400082e114ae30c490487490cf6579438285572dee537c25295e08a272fdc3a38c0503b605e461485253016235443c887510aa21842898c2518421374257850300420e2c1ee8bd505b21cbc1c684551835144eaf68bd505c230c43a4867b2ea112961a280911821113e29f86570ce1101e20180b31f85034e1ea80cf8b5e25443db844f094a033c1bf844f03a6034c1c88fe512b6321c0e5436784be044a106c8570f161bf4bad825f080e3f94983885700024e6caf580b30f164ab427a971d09ee13b4136820d0eb232c43758fe10a4646042fa836689273ba447f8ff1039a4ec2203d2ad09ea5c74276939b10ae09b410687592b2655f479a803b122248540eb825f0b1226f4af584f709ea4e6c00091810f420d9e000918106ce2d8c5588da7292624f46d4438f824650021a1d7b32776323a150c0bf0c365042129c8b90f8e094a0eac001039e07645e39306837f000406b40a3824607ec3a994b88097048c7f2939b037e07ec09196bb273607ec091924319e606fc0258fc11af20754bfe82a1014602acbd489b1232607ac6b884cf0b0a05bc3f696571afd0a86150830782460552150d39b1abe4e6c5fa81d5194a06fc6c38d710cca133c0fd812324865ff46798fc11af204dc344804b0102000455487931b0a57cc13985f12442094446488c1118e21643c687e9115612cc06f94ab0c625ce441141d5824607ec3a994b90096048c9cd815500025a2cbd48e07099e4c1c7e081bf1b0e07ec9218cf30d12020403981d51206000424e885283ab357c6b88d7912062fd45548d852be609cc2f887b7207645cc6b484932e7204a445741bfa73606b46a881bf0002048c03a81fb02aa5c740a784f31cd65cd474441bf8f26012a0d6c1232ff505ae1b988a6813b06bc1b994e9033d012e091939b00960c4404e8ca502d621a43ff81ad00ea347c0df8d7f0a92580a0dfd26328a609d499b8cf2835b048c0d0939b1b0e012c37e939b1ae202746528665035a012a0b5d39b013a32946b8804b02d6361c33281070dfa06b62a786ff1abe381cbf0416ba736012c1968d1f1ae2048c0d0939b0a3e15246bf88d12c1635e422b980c820f048c0d0409d8666012e9cd812322fa012cb458ca48097048c9cd81b90a9e357c0008aa9009602545fa404b824648f40dc81fb273600041838d71053205ac0b7949d1ece06e42a78d5f035a041c289926d303e027465885970b1a1a6402585d70c1106b60dc854f053217d437c80d706e606b49c983fe835b3d547ac82a11f16238c2038f82832f048c5094193824606b2094c8590f1a12c40e481bf01c1049e2bb82da824752140cb812702460dcc36041278002065c1b991870686064a091c123024e04a40a584f909e60e3c50f952103a911968e491c51fa63cf48cb85a308c916ee0fc81f71559065e0cb840b824e04a40008c431dd64f0406b8192832f048c093812903f60004205814b032d102e2058129273607ec94487c1220a147463e440b8b76052c0fd8123024e04a400081978816310c139959311f606540cb45bb82521216baf83da871f0bfc4b9437ba3be413c88241dd91761e6c0ee435f848a255a109c0f1059612120f1c9a3011d01fe2058217042a098c02f826d0e96240c20193fb2f820e3c4b48e2d128a0afc199832b1376) (q (ReplayFast.packedGroup 6 0x24a4171967d1bda202c3c694af1ba64e0c9d480a284df05d46fa826f1ae61d04150d467016a2e240008ad10a3e1504263426f816a2e24af581f18542028a0a8c4d72959050e6f8887d016a07c45c440b5816a369c000939b009a37c46fa84e3028617ec6b941439bea0d1c011804305c6144c66940b583f6048c9cd8df10bf635cc05a8023035a490c0214003abd637c400183670285000e102800115a207bc6d381750122621469b816102a237d4b9b8d0904be103408980031bcd05460008ad109c609bc1e6414380022b440a180911841050e10298851a6e000456881431ba603041f98df502c20ce41f895eb1be207bc19f9875025e1e1c906928d10f6061caf8810d099e05421f9c1610672000456881ef1f92505c6848de702ea04dc27441438286481c6fa4143840a621469b83f12bd637c4352873f07e637b436984db07d6050c28a8de719c2215422b84d917310fce0008ad1301621dc946971718410d9e0ba8eb719a60c941f980a32bd637c40008ad1012215146f68e1f0f4a48340f7836687e7147c0ba8eb719a60c940008ad1012207bc2208df107e6071c0b080e11a6e4834c24887b2fe237d21f9c00115a205d404883f28883147c75b8cd3064a000456880930a8237b40b1800115a20fce0f7818d0f4a48341b3d41106cd0a860ba8eb719a60c940008ad1012607bc442825f064e044c1508d3687e30c5c18d8d731d6e334a0a1cdf50e7e21e4420800115a21b4c2a283f30c020f741f583f11ba652b422084cf09c613641c58da71bce04fc0a183d68c0337d439f887900022b44a56890b039e37d427184d91b4e2d2c6f345fb84be0e422dfc39707d63382289ceb71ae65cdc6fa874102ea0004568813d04e64f047758e9b05021cbc13a8d37062a5d0c40187f724c637b42af8b890a260bd44bf82250a3e4fbc12e451382b60584aea8d368947048c97b449f8e1a1c5431a4473964a2c842908b2288db048c6434465872e034a205c34101650bde25a8512852f1aa425141afa2e241a4aad8f22834f40647cf9135227e11b489d41a18dfe519a0cec4f5093d038e0dc8ac0813b1b54062404d809a0dccbd197030666048c04e81a0809b038c02683730a9e1bfc186812300ea05aca9589d5052e0b1ca74416b8246268a071c04d27360dcc3a486a51246067ca4286c10d7a5d44188819d034e147c2a781af099e381c0f08e6b298e586484785f108c90136026861901c50136026816a81c75f0430085fb08e5036634685bf0965028e00080d9014602cc1808f9081b34e6ca428d590146370401180b5899e0c1a051c0a31ab202d41368dc2816b028c6ac8c0900022af412f8113290a221420580088147028c0008abc81470d1c60480d901c6370c05a80090602474c0fa8347014636345948dc12bb61d1ca3e84cf1356202c0aa81c70f4e04340c340b5868e02d2071c3471812038c00480b5814636340d6812303f602d2071c74503ea028c6c68ec1012226ac191880b038e1e9c0c3810d0c365f5c6e040a38146370c071861d1ab21d140008abd03ea1b0c103939b0012302418086951d8226ac035880b038e147c3d381872eaa043417b80b5a48602d2361c11b01c51a5630e80e32736474a30ec61d04d62af230ec0e30146370c12f811327360024604885708174fdc1938d3084df02fc1b340e38146370c6e083b500022af40fb80e31b8a159c2e584e32fd6044c12f80b52bb609bc20594bd02a9038e0518dc31b82000455e861d1ab2097c3aa8c090226038cbf3461d9b820d1c2068dbd09ae5acc13780751a620c54604426fa3a63022071c4cf09ae1b0c34a8dbc8147028c0268a16814709b46ac826f157a37143a080a31b82506c27180b529625acc09e888101c62034604974323a6187469840a384da35646e28741273635641378abd18120c048e991e101451d2e9df888a8e17048c7e046a180c626822a6c6a10a9a3eaa350c54d212d1a5e34b8efd1e051a5e1dd83c5219919d615d85b513e2281223fc2cb08fe2132111c29d0596088c90d82e68c7f1c7c34b8290800704dc00141f183e21494a9f444d8a3e4dba051c2630225010e5e880432ade01fe29c807e8087000499c80a3089a2cac30d8b35024603ac02180012672028c2268b2b0c362cd430b97332d6621ec188920d2c8a037c2a780950169010e000933901461134595861b166a048c30b968b02aa4c1c26797332d6621dc43d83111072483445589a3071e0204bd4851f30ea02d402185f10c621074ae488be8c371d140fa80911d820c8c4d5880b2d66071c3d384cf0a57061c0868154889b028c5e8939b040e2cd431f834f9d8220143e6832326d9028e5e88001267235d439e80a32736186c59a811303de02fc9fd861311c202d2051cd750e7a33bc315800117a24ce430b8b2b03ee028c6b280c10c221a6447096bd012202d40ac8b53089a0e42051c00126722cac0fb8d750e7a33bc5e8861701462cd404886a10cea0ed422680b50be214c48ac87230d5e17241a7852b0086001cae483788d430004a7d40a38c560e4409186170c4e035419989a32ee6028a226c1f7089a359434c809116a60ccc2a796448d3352bc431920d0d5e21ecb99444d8d125cbca478d6d07161364226467580024ce430d8b2b03ee35d439e8bd10c2e056499695c52d7a172cb96887510ee) (ReplayFast.packedGroup 6 0xae407e41e3ae3a002a0eec123122106be00087c280bf4d1474f8f1680af16e4005402f82d62c9a005c00103c63ec40ee90eb005e4084ac9957d057e55fc8b88f2322ea3b442c6917320d2002c86187832cca570c164909905da554c911919a80170b2c14f800b109900be0f18fb121d6017c8b88f2320d206bc1288273068e015c861829d059600bc3f982e480af0d1c8b881dd21d60acc02b8223045256ec328801505260b24aa9921b05d108a68b891751c6a11442bc41af9e4641a4875917103c63ec40ee805f035e1ef43dd87b90fe2486401790c30566015c1149175055611441738ecb22d508a60f18fb103ba19d437d9099045245ca111c1dd056643ac809823722e9015e0ee86a5046e3b42017c047005e1dec02b805d0f360a74078847f2a76172c048817483c70774875972b22ea3b44000875d20420aac0f182b3218640840788f2308fe41a20f1c0010eba40840ee972b1da245d48b8803721d6017c95f90131e46579483484510b7a011c8b5822321865994084925f1c6a48da0eec1dd1f62078c08f902083c73c8c0ee8fb1006e43ac89184db005608fc8b9824120d210148b885a1005643ac574916d22ea3b4422884e51f8e45ac0f190c2848307747d8817d006e448c0c1916f26f2458411f91730002448c0ee8fb1006e05f43e19099048202cc20191710b4243ac26d8da1228e40b486188a1062e4b643fa8ed105d508fe0ee8fb1224608fc0be818322de0004b7b423f83ba3ec483494e921d600ac01b912309b608fc202d2d9218603c416584872a7508fe8759171005604348ba8ed1058e168c22884cd1f8e45ac8b681e39f3645720eec4e922e616c4875912309b645c420291751da2168c0ee90212912430c272906883bb45c42028ed122ea13a48b9808121d6448c26d810d1c12077484c823f03c5077602f90f3051245bc25381dd0b01101604084e922e63c8c94f85b121d6448c26d959320423824289953b0232430c07982bb080a45aa289c6e10f2a1dd4778915d06821bb4047897d047e426457d92a089d30204891906909d240840b5835e89d345c42d090eb09b6564c8ba8ed109ca430c3c182b912920822272c643001654ba26dc2a9054e45d4ac9902084074e04a30935080c3080cb36856717ea5ae40308202843f1aac10f44d18416128421544c7800236d45b58abb1aaa36dc30d8c06898b44a4049950f169902d63a480b4895f3c647738f3d06be3b3a220c5e90d150fce34093930c9e131205bc615016d0ede36997ac86e73e440bf90dc86cf13444f3434f80e65e52189c4e5201909be308826e8217042cb7442fb9e2e04940bd42f5a0e6017216cc04904d10a863c586fd10ad09be39e863482cb0bec1e980ff02c908ee00d925d1fcd07c60a6802682b70064740410f8656595206cc10f009a03643ab8cd081b3036469a815b1bd6043c1b98003002e35c456781f506264e7440187f728a62524683415b8e92043c1b980d91a6a2b3c00b8d7103ea000c16c831106664e744a48cd1100e341cba887eb05ba593c6f2410f970e000c00b80d91a6a043c6688d712742201c3f597371a0e0b74b27840d1bc9043e00b8d710006036469a8acf170e4e8440187f710161e9c0b096c30e8a07d433d810f0146307c240897f299a061c28f8dd1021a056c0f897310bda155ca3f8627022507c6374819e82b719ecb8182c70d8e4fb2087c34f183d036606c84af0006005c5678075170e35c43a2810f2772307a087c0d9159e005c001810f038e35c40fa8075170e3344190939d10161e9c27c80db0a55043e6b8800300ea2e1c3a289ab183d036660f8acf01b2044c05f8003002e35c43a289ab00ea2e1a06ccda500062b3c00b8d710e8a07d45078a1104a2307c0ad8cd1063e4e74403880b10aa1fac3d380752e6e2e1c2408d07277226ac16e800700a6071c0e480bb030e043408781550ebe133c279922d1bca52ac06c822082b72b3c00b8d71183e000c3a28075170e01ac1a7851f01460cac0ad85ea82a3089417a4017823661a400b825f147a2e1c001808f02265f9c9038b6309ae10345c14017af6e08143aa811b04be3adc0ad817d0206044c0018017099e13e40a88ab117fa5f9c6d2415b8d2608f20a8c4f9081a0ec4baf8e6a820749743a94017881a044c0be9207002e040c36086790dfa1bec95f975f0879040e05983010aa2149c7e7401782fa000c3a88f6b002e028c0598301279a3f347df8fb1076e184c4d9898514a5005e36987510a8a1f8c05a80170ce619e4081823a8287006c81140b5a8861afc4e185572579000e001811b0285000e0008ad11be202d45c481750122000c6b9874706465c3c405878d295e374c4948ded0da621f40a18749081a056c6f3896f0ce619e40a8858f0e7225d46d392c10aaa0fd436b97fa82b705d46f880031ae61d1c05a8b8906460004568970f101621f40a1840d1bce05443b88da6800702d45c4800303e1050e6fa80b5171200045688175012207bc1378eb71ae60c8c3a0970f101621f43d3878d054237c40a194af1bda374c1b385310146325c0ad8187021a4c1a1b3cdf100022b4405a8b8903de15b2137cdf500022b44669826f1be21cfc1b3825f022602fc05a8b8900022b440ba80910006028c1f8c53121450d9e0ba80b517120c946fa800115a202440f78d7304e6))) (q (ReplayFast.packedGroup 6 0x6240c88c7d0356000467b84c50242543cb4280b306463e920c8d3fb024231f40d5950f03120004894815995de05620c4c12118fa147c0c481ab2a1d06260c8818919ed0646299804283134fec139865482b301acb424121856e048462982631aa600045a6819119ee13140c481592eaa195429880b31f9d06262678001032233dc2628b4d2252144c0908c5319d626fc4e08c7d0e66069c6a882070e9a13b40218d4d0a6604dc130833f017203040c48d491902189c3c487871ea25a1442a928d26fa00846898d4f0daa05e42a0851884c3058c0b08d4f1a26150419589ac8313071c05d80bd000e09a4088845d03125ad430141a7899e35544df89c1000244a439f853102a6428c0e380bb017a001c0d3963883232d3400091290a2604846298d5519d626fc4e0819104c6354c0ac82791a92519c32a82d3099e57c40a9826110ee21ec946920d01c2071c05d800708ee010c088831485a70004894812118a6098c6a981590a260644a338655169a355416995f110ee21ec946920d02aa03840868043038e0c56297818885a7048462982631aa60564a33932d0ca909e66a98d5519d61a2400091290d3203046a880e1040e3c7c3c487850086133c2768855107a35349d98137004212c41ee8d4f08ae5592130cb4d0a261a244df89c12be2054c43c887710f61fac946920d01c2071c0e480bb017a001c169826904f203c46898189274a5b8a0c8d0e317d105660c881590ca906460908c53000244a43a6854b0a82010c67b84c517d2353c1038b4d0c5600042f880b307be352431381911d7609846a684591fb105660008d5522525a140ac851f169a4d4443b887b251a4834924800122521c8c4df89c100864cb470c8291822a044405d80bd04d104861488001225202fc6aa8b4d2d0a05640908aef0caa428c139c52f008504860008d55225209cc6a9968502b2144c29c97670242353c18a93fb19ed0c566a49413240904861398d530a725d9c6a4800118fa5a147a788df19ee0d0c059832b2502048418b429184e6354c29c8c7d06663b92139c2510c560e445f48001225202fc28986131aaa1cf44708cf727f6195499697e6849b0b841269685062231f40008323062a2cbc672816b04e65912126c2e11332266c3a08001225207d41a893d11016071c05d80bd10fa1e9c3c680df000e09a412686551226137c021424da7362cbc0218111030d043e63e800122523554126853904c65a14632829120ae1e34387810f1a5d0a466aa800101020a443c8424d80023554126808105221e44b424291a73605ac083844d0ca909366aa8c7d000209349cd96850caa03ac18883152c8a05ac6978273842a1b54194854f27a503ae09180eb2d6509366aa96471b6e000489481f513d627b45b596851d820c8c4d593b91016071c05d80bd000e1e9c0c381a784d204440214159a1c602447a04087834e056404385390df617fc00086e1110a09cc57985ff0df61be4376829118921b842b0853927f62214b3a929b04e60964327843e834f056404381a707a9070600f8be0834f17fc1bf835b0dda1b842ff8539000210ac1bf842f0df21becac981c10b264fec21084cf068217b44fa8299049a158475b8553260e069c33e8f6101d242a43088cfb2d6d093629c894f073107067888c4282b3021c1ec86f92eaa17fc37d83410dda14e42f6899702b207045b4855516ce2dac5b18b6109be1844b5b81ed06b233ea0e0d71d1cd5056637d86f902b239ac1c281c107a1056637d85ff0dc21bb44cb86f92eaa221412685fd0ac2149c18581590caa14bc8db424d8df25d5437d83410a720fcc12697c91e210fce1f98cdb0f8244f22aac5390a570004215408786821be429c80a3001214acbaa83d9010e175c30440879c0e14e42f68e6b1b16021c6ca8d930c223c7429793648a570d040048e070dc21be4376865f0a72133c73593d51fee163c341852b1b2e021c1488f1d1a8e052467b95388a57381c1ea4527ad3a1f02289c1ef03ea2d32274d4bd0085139649c85df29290ade9cd8123056d136e9fd8e06899b29fc9e2817489334c1c4284487a7f65cea06cc00101b10d6e2d8897506b6310a23fc405029a11fc0e086c088ff10140a681fb03a611fc243846d301a49749a785b307b215541d9867306a5121e162847f880a05343604405880a5fec23f803d080a06b427c86c10cf6288223fc40509f24caa202c03f07ee5c7c9b4819e87ef5c7427c86c1303a16cc1fb803d02460e241ec932b0f7e0b141c0855524ba60341d943f7aff65c721b9c6431f090c5e6898d2f05c23392185c7c109f64412175c3c500150ba676484a920110b9e1b9900c859316a42d291c485270c4404e91e684d71dac9db4241a7ae303a11fc74507ee2fe211bc8fb12f607aa04fc03d013d08d600080570016078c0db8229110a1d6c8c389f304ce16dca448e070c5e08d48c5908125824bba11ad75f079e052c0a6812504e63c84bd88e4500a106de11485af2b264d4c30295b50a0200042d79187024622140db918b25824204a4492ee8453564c11482352b6a5e8cb81423584523c64a798f9f00525d8c2d79353228245142d189df2b6a44fc09193091f8e44bc1e7913d258212644858dee8453450c8a085a121ba16dcac99489228a277c8f790bd09ca418a00bc26b002d088e11a830a81fb) (q (ReplayFast.packedGroup 6 0x48da2ddc0010b75217e0008ee090bb00047a444078002101a42dc0012681156600085588ccf000433346578002195a338c0010ce1142e000850a889f000422744bf800212fa0f4c00103d112260008488893b000424e4859800241b2240c0010901214e0008e7a872700041c9484f80023172180c00106011b4600086d0909b000458d443f800210fa396c0010e591e460008790909700048d8484980023eb2420c001182920c600090fe905f0004543482d80023eca415c001223d209600094289047000456148218002440240fc00121c520760008ede902f000498c481380022922100c00104011ffe0008c0c8ffb00047e247f5800253723f9c0012f291fc6000963c872b00041ca47eb800254aa3f4c0012e691f9600094f88fc7000472640ad800202b23f0c00114b91f7600089068fb3000448247c7800223d23e1c00111e51eee0008a788f73000453747ad800229c23d5c00114e51e860008a7c8f3700045234795800229323c9c00114b11e2e0008a988efb000454d477b80022a5a3bac00114951dc60008a908ebf0004549475d800229923acc001145d1d5e0008a448ea7000452d47338002297a393c00114cd1c3e0008ac88e1b000455046d780022b7a363c00115611b0e0008a9c8d7f000454246b98002293a356c00115691aa60008aae8d430004530469f80022ada34cc00115a91a5e0008ab28d2b0004544468d80022b4a33ec001154519d600089928cd3000456e465580022aaa320c001158918d60008a768c3b000453f461980022a2a30ac001157518160008ace8c03000453545fd800229d22fdc001146117ae0008a828bd3000451b45df800229022ebc0011469170e0008a328b5f00045214583800228fa2c0c001147115e60008ae08aab00045464553800229a229bc0011549149e0008aa88a27000455644c780022b6a262c00114f511de0008aa688db190c7af8e72874f0e9c4b1444d8be2028a07ec03b01f910be3708afb054510ae03f801c87e716841b6966b1436204c44783f31e0e3c6ca888ef287e70db4b358155082a16840ef804720ca564c3ee906687bf0d1404c8a3e877f1a5c86290c1077e3bea1ecced7048a3d321ccc4cf28450e1605c81c92a3d09860fb8513273635420f2c5392a9102d62978112803b007408d80b5009a007205acdb3016a0e140018b69022e0074bdb831100062da429780011572097c6028d2718c6063c05f879f0262612469641a78eaa079205ac01d016a354a00ec0031b6e069c5b4801d1aa609846d984df266605d2130c1a716d200746a9826127f6365200ec1a716d2000c00e8857062230140008ab903de3adc65a825f18c602fc05495eb1a5a3654098879f10c900766d9801d070b3adc65a401d800636dc0d38b690ac621dc946801d015234b20d3cdb700064e6c6d984df034e52146d980231aa5069ea4281a681af36ac19680d70e110dfebd1819f2c3a5c121b9c4bb25a50d6e25c96e6867f170480489e91d910ca616082bf05663cfc77389e91dfd0c86b79910a862f048c98043158a725f0216ad6652f3108e6102823885a70c4c05142b9b05a12442549034852f14dcaad41ab832206240d54279a7261a7a016cf911fa209cc1b68ecf2bc23db401685bd008e54643b9877d243a2254a3791d125ae0b2c7ea86a51f0a16d415d947884e702c40aa95931f62078c02b81b71fa63e7c0588fcd1faa169c7c886ad05523b3c1398669116e223c7e882971ed909ce32186411f0a3f2c15c846c81633ec413c85b704e63f540f183cf1f7e3b3c7e880571f3e3e44058948906e509e613980571f62027c0f183cf1f7e13c47cf8f851f220a6ca1e8fcb0fc23db2139cfb11eb609cc3958fbf007e3b3c7e88f911de21dcc90e92d91eda160c7c242739f6209cc767971d079e3efc7ea8fd10b463ed47e3427380563b3a05ac001016a32d41698db306424f3c2978002816b09e46ca804d16d209cc6d98347211e4f3c267851f0cf602d2026c001009909e66d9800104f20b4e0268b6884c309846d9827984e61ae2130c26104e70c8c0ba4261ac8e000455c809323c24f4463180c11b3a523c3db82070806425497292db02f21574350424d81265162087c191021e243a0dac281204505164b182b3028906ae475939b19b65a3c0598149040e4e6c08181591dd611f49e0872f0002043c0d581b504c2097405c81db04e60b8c1268d9e84e72a745a690e31a96144c07087872f8a4a34a3a8d4e84c302cc77582d504ae3f5a126c2e3157636dc3c894cc836b035484a82d51fad06ae9cd8001021e523c4564189821e02cc2b28aef031205240c880011dd609d4b4781a719b6131c0d59095044a06d4b5982e3140506d654e965f1aa62d34871938d24de529428f85311a26353c9d28d46835722b41718a9d1aa6438c34c8d48834f02cc09e84a2832302cc1418149027a104c9e082810e5e455cbd892db03225bfc028419181664f04393871f28f6085c0da41898166314c63281892d66137c0894189827a128c6298b0706462e9a087c10f016505661d885c32781048629c9766821f14e470540b3824202cc15b950e816706240009129024205640c8812102fa00042a58cf7098a043cb4280b306463e7a087c1910242000489486fd2d0a0244126810e83230624090819106224f3ca3386548323) (ReplayFast.packedGroup 6 0x114c10a81650b2639941d8874f0032006c4878f052b965b544fc4165809e038c0c282890a72093c0db84a509a20be415183a102ca0c5c79b8da910ba1902151c4210f7d093e02786070bfe14acb8241b789f6013c07181850c0e100c29c851706a6166421792c7110a1fa2071c04f003a021c071804f051217fc303801d049e0a8c5288885061605540db83da86170a8c02b830b02aa010cac1971d07a50a8e29c851709f5093e33d9704810f1b84043419182c6149470b40e3809e007402b853906220cbc195833313a207540c8817501c636046c486551b0a35ec6908b5b0a4a13644db40e380ae14e40698351101621f412780e30a722e7c4958b90849f0d44405887d00ae14e40718b9a83ab0e542124191809e0c4400e832f066627440c8805703aa093c151870d16a2359c292938c8547015c2f686112c0a4d92127c5ed1b0e2d646b485270e7a1844060942483ab013c188801d065e0ccc4e881910bda1d149ce880911560754b9c801d06660c442f68b7f0e1e024412741d5ad6619d430d83668323015c29c85ed011e216411f81912dae4e74308880b182e616460c41918bda2fd45f88bed17f2136443f40e381c6131cc05866881c702444d580c11bba24a46ef40d38e821d1c700405786ee013c0c880570da6034c252801d052a0fac64b87052aca05cca8640d38da614e4043850105f25c0c11985170da6021c29c890f2582242c2108ec701a5021e30384030cee0a8c04340d385f209744d68b4080af013c30380572afa055202bc191009e14e437d80d3065e243c07183d506da104402b93071215038e0c8804f0a721bec37a85ff0c0e5c14069832f121e4ea41db83330da60ed41bb840312fa0f3cabe859d07661fcca3d804104a2002c01683290062077c07185a51cda010a069c377009e14e4252801d07d64fe40698c972aca0f3c0ea96a2832306444428191009e1bec2ff8607065e5c1427d84a48323127429c890f04a2013c37d86d3076e17fc30386f52e0a121c210842907d60074512802d001639ac018819101c5127602783770a72243c24383eb093a26b496d449d8a720074027890f0c0e0ddc2018a1f010e0be4bd84487876e242c400868503b2076c0b98a1f00a20072212ccfb10d6142a1d7c01717dd0dde2a2804e85e74a54a1742958a721bb437a87490a2d060668b8294803b16c400e8c43002606042ee955f2e52109452882f28303560462180112ebe53a42528539090e0ddca8283af03010ddebaf94e906ed121ea74975f009e0dde14484348683490c85842a7a6ae309a073c5a50ed9038e016800b1e1a4424853905d0b4a556c3de8543103243f41bb84032abd00761a0971d003a129427b801d01c6560400e820d040e4e6c1a084a50a7217b47f293072fda3e847358c7d01ce569439640e38a72121a00ec49d009e100c1a094e92e3a1bec0058c2b2b020a9c00e80e31cb90a9e54782a70536400224ec04f08060d04baf958100160cfc00e8373a942443485b82a52019007625284cf0a7217b400e87ab19663b14656434186e61274201975f29d2564c37d83d51856038e29c86e106821be437682a3085e038c963900f04be2cea2ccc5ad010d12762d684a50a7216647fb4373aebe12941ea85b129d2310c008801306e614e48c385170dfe1ba437a8fbb12a64f54b3d86db19fd122e144892c830b14e40e980d525da243a0abc5cb295103469919732809f381c24581570df6199c29c86f3009e074c97680d0809f122c0ab85390b5a18240c286672a0a176c40786f30e3e0f543df862d06e6013c00892d882af122c0c284f902ad0a56227802c81a3034448741578a72122c24e8af5030a381c33386f313aa16c4a6181570f82243c496832f1886004400a82950e3e0f54316976106e51f0612f80d18a7243cc2d889d5030a10fc06880d506e60f52379c53913963fdc7dd8af48ccf14e42ec94c2891714e43e081851c0e14e42d890f3298627549ea85dd030255fcac994892636199c379848b024647dc44281db087d199e29c94c30bba54144ea90f30b623f0c7328c2b0e9e3de48f6843e830314e4a6185dd13aa43cc2d8802d0016199c4118181290a28b421f41819cb20024804818124fd208e37f89a31cb20024804817f2c4d199e2048fc31d221bfc4d18e588c833e4c88a8fdc8817199c0048c13012219020c2c8230816061436083db1e6e00b48c58d97180e025430a48238a721f063f584cb13aa541468b9485121e16c4a74899112c5102e0c2836d046a05520c2c89108164eec44883410df61be40c2802d112a396444783012c2613744114185805a5a5c89e8185236d18de31b87c0912b2244c0e85392a0a203c20583412d0200b49dd96fd0756224e7358e589123381c1ed488f9a2e55dc29c802d080e199c4078a808a07140c23b488d8132208a445c8dd1107071c85147918d3e31846d78d2b02ce300a2bec57d28451b463688bfc8a5714e433986e1054614aa286c791180d10ee0bd850d08750ae615c800a8e6b381c745873508464e8a439d03903cf079c806419983321fd2438d2812a02234a437ce391b323c5a436c611291521ae0fa858287bf2f0c71e8ba0800300041ef40d78002035a434c00120e9070600081c0899b000426644d1800213421a7c001069d21960008fe28817000420548638002))))) (q (q (q (ReplayFast.packedGroup 6 0x13c11e826d05320134841851f03aa133c08083112e4615a443c8855081a205c00489bb16a62d5c26784f32e6e2d540108b2c881b133c02681d50e92013c11e826d0532420c28f97230bd215a443d920d10f221540809411295e03845828b510c4e1bdc2068683070a2d52136c4cf02020c4427c804d06fe1154136847116325acc59244718e92013c11e804d2106147c080831108e201fc9d5447188ca02949c687ac88cb1e84652874500d509b622a837f09f20134267804f020208f41368327033e147c12f8465187e2c943d08c9327ee3372232c101062208f43a4846d03e611942b487b90ea621d430f82270fee113c9e489bb098911b62fd8b272fce2bfa232c091271a187c64a445586fe13e4267804d009e04041888bc32c42023c0f98101062208f43a4826d064e05d45d9819f0e86058428f938b089e26ec5e08bbd1c3a10345df437fad4e13e403f823d2f46013c0cf8101065601343a487392ea21a4c10b8215057e3f941bf846525b65bfc22a44658202085c11e97a30e921ce4348832f087d11561fb851f02020cac197804f06224b6c22a917f086e39aca63437f847a1fc41bf4191812206421adc35b27190c5611e819e820308f40808922847b19ec33c821b007608f435b8154847b0c5411e4435a5da4ae40e79454885f01fc48743158ce619e44a28314802f09b400b442983f64e6cb5d442583a61562210c76b13f51046087968e854b0a94236424d83de09321f7c5ab239508fe315823e87a702ac2bf43cd809a14d21dcc725009d0e96278928a84c307d413043a38a72530a1d0c4db009d06760ce804e873f2bdc0274035824600d21ccc3050c5d0e5629c90f28727048c91e4387860a166a1bbc3052ea50d9e182927a86a714e430443298a7218f206bc30501ad029e0e880a686170c14198874f24f50c169cd804e85f35cfc31d414182821ce2151c98b24850a561da8522850b0a14a4a4289809e45fa098c31d026109ce27183cc846f3cb43af4235a5c21fea114c5d90c5907062018656836f048cbdf417783f60bfc11b4165afbe002c1e292728203046c02740e384e64fcc00540af80163b2471084910ec501be5b380910d3d015e0f981ef0135013e037804f051202bc37496450a7202bc3948057009e038c36a860700de243c49d933f0c4608543698289070e2bf40e08f04815f01bc02785ff00ae181c624853901c6243c0808149051205943a486f502ee5cbc14a964502aa4cbcb24812b0b3a0e7c057811f036e08d41148e12846b013c07180570bfe181c0378149189214e4487810102ca1d2437a81772e5e0a5414496452c920e7c0aa812b265e1674057811f036e07542f69081215203a47b084df10fd06de29c85ed008610c44208f8d21ce07a20bbc1b702ca01bc02785ff00ae181c624853901c6243c0808177046a1674a4485e2846b059402b804f0bfe181c6248177289a06dcbce87210a72038c487828900de188c1d48215023e412421a95a92fb207ae00f8f0482ef06dc0b280ff009e181cbce86f50e42015c2ff806f01c6052429c890f0512085408f87831e0a05dc23881eb0032051cbec41eb809e14e4071890f00de085437a8289015e2bf20bbc59d25fa267476183a902ee4b6c48541b782ca1bd4390806f009e17fc02b8607189214e4071890f020205241638215036e07ac565865b1d860ea44a141eb80de013c2ff80570c0e312429c80e3121e040437a82c702921c8410a8749036e3c14367971d05120a642018e51106a000c02192cf2c8a1e741cc84890b9e48c42e581e8836f01bc29c80e3121e0c14bd8416580de013c2ff80570c0e312429c80e3121e040414485610e0a06dc29c804f01c6243c313816500de0c442ff80570c0e312408081490512100c2f681eb05665c74005833f01663b6439641eb8a72013c071890f0c0e01bc2ff805718920404ba841b78a72013c071890f0bfe181c02b828900de3124080957d0e090596abf8164830b0db411a416580ae13c40aa41018dda1b846618f1081c73adc037c057009e17fc3038c49003a05941d1893b0b3a129425a853900de243c31384a10cba1edc210828901c603f472840e3809e015c0378539121e00740b283a5094a181c1d1893b0c4e155c79387b70842038c0a493a9099e15f430b90a680df01bc37d888480df013c02b801d0bfe038c3038165074624ec1d2874f11ce129425a8289088e559422594850b3a12f4624848b0e0a19741aa810103d605ec009806f2e41059602b801d291e1294279804f00ae14e448780e30c0e50742f940e3803a100c29c83970b321192067c3b930e9015e0b2957f01c6059437d81b70546033c02783b506220a2402b84030a723f940c282f906aa24b488e8cb12066394412f824f07250be602780e302ca0a8c30381b71fca0d4c0c297ab05121bec27c80cf076a133c37486f5062217fc2018539121e189c93b91d7143a3944021824f1edd033e29c83cf019d0a8e02781650df606dc30385ff2e0a13ea127c24f207a403414f8fff1fde0dd476e424f849e435414e853d20c20dd4789424f854a0aac29e8ef906ea41520dbc16501c612940c2c32f065614e43f4416581c6013c1448539030a093c0db84a509a20be40b281550e221efc1f7962e82cb038c02781850a72093c0db84a509a20a2417c86070bfe) (q (ReplayFast.packedGroup 6 0x4a04a4d91dd0df2067e0f1802d15c65bbc1e286ab16d6024c30a41358ed200d4b7d939b041a564c051802d121e39643db8e6b05ee02ba082c1350ed213dc082819f10ae043a0cfc76909ee04d40828ebb056a0cbc059863f05ad041615f81050b2216240cf81350ed2052c27b96fb10ae499c16280af0085041610b82bf0ed200d427b812b2df63aec10c8e6b07561d3473282bd041613940824219adf639ac42b819f0ed200d40a5812502565bec75d82072736281c1d881db00320864a1882fa843352ec4698f792c4d067e0928ebb08f6543415f86ca826b049475d813508f6543497885970b1a0d4c64741358ed200d4b7d957701460b1432c4121841a243a06fc15d273600240cf8d5b0432358c3438a9f01464ffc26a8d4717d6024406f8263024231546ab80bf071a1f1206fc15d2736002454f8beb0122067c6ad80a327fe351c78e82191ac627144e38d610b960a2c497865f01be03843c2878d10c222bc318849f0bda04d46478d5c81bf35840cf8d5b02ba028c9ff8d470432358c54f89c7138a4e6c0048f1d17d60244145892f0b96135434381c70392037c3c487870f1a215494688af096218c424a848d2641037e54f80bb017a071c10c8d6302ba028c6b0819f1ab64ffc6a389c7138a4e6c0048f1d17d60244145892f0cc6198432f891b04a6172c26a868701be015416e88af291618c424f860d0c1e37542f687b10fde323c00782e51aba117429497cf00410b7604887a70252125424692488517172c26a86871192231c3c681291156037c070845d08b6522c318805300aa02ec3b3860d0c1e17bc3d742538122199408b8325125e23243d3878d24f9067e0ae84ed033d086608d815c833f1da40aec07f01c7038c0ae84f91ac60a2c6b08a9f1abe094c0048beb033e02440a940e39abe038c0aa81230431038e6af8a9f1ac21d0c0fb828b0ade21ec9068877251a2a7c0aa810d0246038c004428bad9e133c145815c85230244016419f97d6357c6b08743153e05741da89c5138e067c6b182530012024405198130a5e033c148888a84a705746af8a9f0e1607ec0918d5b08ea490c235868719da21e409b88550962115c2af8d5d0042028a0cfd20702bb2a7c6a3819f153e357c6a38d6309c657c443d88ab03ee01fc6b082532d7a21b462a860b1aae2fac065838b02ba00b41fb8d1709963c9c6ad415d81220adc004406980d226e405f815c85a7011c149421984320022129c251121d05760b0815d04a50a4e2e980650052017413487730eee491c3d985f7051e08aa145d7fb08fe0f6a10cc52f0145038e9248bea80eb08643d6807f194e01d458c8c9f01c6329429780c105260a2a071d3ff1932327c03a8b19043201fc65387ad033e08242e580e32eba3292145c7432145086664e8219023610bc145807516310a2e03f8397291d0906298809311063eba10ccc9d043232641458c9900ea01fca4782dd01c7038c120429381222ed2145c20900fe329c3d68c33017e184cb8888af0f1a01d458c81ef2d7a0384652809304834fec64d421984823272012d1770c4e035412e87b72f561fa4220807d0516009410c859d051a5252120c075163210bc9ff807f194e0a4ca4740e3880601d40718b1880eb4e6c03a40e39932326c3d68093193e02e61b780e280eb0c1c6528075193213e4104873f099e21242b7887910aa13c46508687193e048c0fd814f248604bc63d84b10042115c2af8ca280eb329412080b903f6048c9218c7b029e04fc650868f05a621242b7887910aa04bc25983bb00ea0ed41c1800a84830ed409181fb099e52fc6544075994a0b4c1da812303f621240aa814f099e04fcbd4856f0852041c43a80750a3e151cb3b40b980fe1eb423880c1193a02fc6198627017221246528ca708a60e2c1e5824088e332943d6807f194e034426784e3075e08221cbcca702fa0b7464c829382fa0e2c58c8849194a013c3d68bb50122115464e839719420fdc104823d0e920a4c841851f271911563258e3a87ef136434393110392033a16ecb190716329465387430f5a2124035820909c6172c2b7972d10f220a41e48bb505ba14bc64f42dd994a1d0c3d688490ade21ec9068877251a49242548c9e85a71eb439f8241833e082211dd57705a507960a6882c833f08f4360806b09ee0dfa035c23d0e9201ac0f286bc80d708f41d784f7009e067c1fb851f0e921af43488949076a090413684f3099e0134080831108aa01ac16e823b1fbe566a035c4f7076a0d2c0808311099e090422a93311a1a1d140358bd288ab5acc06c44199a2e00b21d7c23d0d810906136834b048235c408b84f31af201340ea8299099e013c0808311047a1d248418bf52e6e147c0488cf3031e1e8c3d28855241a4f649ed9411071635a4a478c58848301fc1a5804d03aa09b4267804f02020c4411e8749075e000c29781170ad221dc43d928d28ea063c6c08093241a492412043af809e08f40cf84cf2e6621dc946834b009a0754136804f02020c4411e87490a3e4e341d7811728ea063c5f9881d048326ec120440d847a1d244dd80a286970134047804d03aa09b414c84cf009e0404188823d0e92420c19a851f081a2d9c5ac84f32e6e2e1c5c78b370d1e04dc16e834b100e202c42a883b0962008422b8b9527ba26ec1ee800906de000420c440d8e92) (ReplayFast.packedGroup 6 0xe408383772506162c95f40398a9e041c05580148023041c050801d00360c1401c85b500220f6a01cc07301421fac0b683e2803b392c06b92da80374254217401580e602b2008c005086601cc00885930b2e100432687f52c99004600283d5047a10bc4a78681002203d419986e50de21fd42078140802310bc002843307aa253c0088e7d014e39dc25a80150036209408483b302e246b42684011800a10cc2178989003a004400d8f04803b00142198989085e01cc27898152f860972006c19d001a1da4027400d8742013c01c8857010e10bc128801d001639ac1828101001a043c2ee910921f23c340fe905d080e039a00ec087009e00e442b801d023b523c2174087809e00e442b842f0e9a021c3db84470bba047434d83b9074504762ae8470810f013c3a68101003a4d5c114800d809e1d3442b85b107460034a32854b010e074c2688e6480730684027400d809e4fec1ca40058072381c002800d2ebe16cc0e1842d00720c5c0d781ca800b047c0ff907f207a381c21691c30846469c201975f221a0a6479f8213023a43541598735228a46d40c184ff000a1e5c29d421383fe40f479f802b221a5d7c14c907f1c0e10b41b1872b0e6a120c17a821321a907fe7038423085a00e4a79811f2ebe16dc14c821b2f325c7439583b5043e0a8413e81ff238909f632185a3054a129c439900d04fa3fca152d107242e41e2150d0cf094e400210fc49b03fe0a8480090b721963bfc10f8ef085433ad42d386430cde19b445a86ab21fa43e482e85d10e3907fe8df903921a241ec0ff9108845740ec8d991c51e7a1144885421b8982381a0e5c423085a53cc26094350e0e19dc2e281ca841700ac08c896124b107fe16582a483d74d743d041bb889a000a085c251085d02ce0ce81fd02020c34059401f80fa19dc33f801f0a8a0b1408595a91d6e3f9421f410b80fa0b1415d86770cfe007c37186ef07da082c788856112fa540410a810a836b137c363407d8dfa1bbc00f854500fa08f49c985b50256086c223959680fb007c20f8e6b0a9e109c0f586e30dde1bf437c83d5047a4e4c2da86810376194432796751b7e18dc0da8f7b227a2f6c047831b176d007e37786fd03660d9c68b81b3047a07fc9c986ef0dfa0d9c28486e30df2007c03e83fc816f2214217407d9c0e04ac05b8f571cd6396401640318012028c08b8caa803f007c03e95470a0e569c8498031005907fe37786fd03660d9c68b86770cfe1bbc37e81b306ce142437186f9058a08ac0ff9092845700b415d80318062473c04740319c0e002c01884150b52028c6dc8ffd0ba6451c0329235112e491c11585c105de589a0ffc76112fa4bd20d9c1eb0aa2048c1ac81eb05421544aae86ef0dfa06cc33b867f03fe10fa1acc1eb0aa2557437e86e322921bbc94c81a506b211c2150c23d27261bf471c927503d60e4c2a841eb847a15042a581eb27260ffc00994e683d7152c2a086e30dde19fc33b81eb1e2225f461141eb8542152c2a085e12aba10bc0f592e507f507ae00981ea80ff01fc23644db80fe213226ac07f0da1034e03f80d2804b01fc01244d180fe21a2266c07f099902de03f80b6898f01fc799402f80fe00ba001c07f0005036603f80d8897f01fc431417580fe05d225ec07f0ab5129603f8574894301fc2ca406d80fe01b224fc07f097d0e4603f8390819701fc065449d80fe214a248c07f177510fe03f843e891b01fca4f448b80fe3e9a243c07f19b1108603f842088f701fc807447580fe3d82238c07f0fd1117603f965c88b701fc314445380fe2c9a220c07f0f15102603f8c9487ef01fc5a443f580fe35121e5c07f18810eee03f8dde876301fc5cd43ad80fe19a21d5c07f0ca90e5e03f861c871b01fc2ef438180fe2d6a1bfc07f19e90dbe03f8d8886bf01fc66e435380fe3612194c07f18f10bee03f857885cb01fc2aa42d780fe154a15ec07f189d0ad603f8d40851701fc588426380fe2ce2129c07f1c01087603f8b90843301fc5cf41e580fe33020ebc07f172d038e03f80e3000220820e5c93b1b5906d608085b5036a0aec98d41b5a58e1a0207fce5f01fe072a0cfc12303c905ee0a6803d105904d61bf83ae8257040413c412186220402082c0091cb22fec35483230e9502b60db80ac81f70c4419181010b5d012e0258b58800302540008099279e17a204fd65104b901de18381d480cf01dc432403f81f6437412285a1007e417410780470b7a04149148403083e5c7487e83b506c2019c2e8809f201a4b8c3c087771301027e04f8381216e1c4c88141058b7a083c2d0910d048a16dc01f8e070712100c87e83611c821744806924b01fa190c85b40fb81f64374ac9900d03720d7a07dc5ed0e1101ee10e8292806b1da4a33812b033e150401a802d27363964103814b179a00d4b7d8165273604140eb8ebb024204d41d8855d01f601ec0bd419f806a00b408281d702363aec9cd912d03b615040cf81351cb1067e01681e32df64a04a4d84090df2067c8d141359d76560cb7d811b020a081c05181211f0227d4057412b820a075c75d83ad024300d401696fb2736224a082cebb040e4e6c09581250ed213dc0a581050ae204d443785e10b22165c2f283290d4606d42888f171e4204820dac5910bc2422c1fa81b4826b01fc3b48105006a13dcb7d939b026a))) (q (ReplayFast.packedGroup 6 0x30f2061c7b9098a1d4cc0580c3026221d20acc0eb064e01fc1ab804f02b2020404880990ce218d43dc8133137615140a1875308f65c341ee943682b303ac193807f0622056431a87b902861d4c0618131044e1f2c123415980ba046403f8311271a14bc0ac887b241a52bc662415980ba01fc1888119271a14c4027852f081a082436980eb06ae147c380832702fa5ccc26784e304be136c0a0865308aa0f741c595650e360f5a0a0cc8d27ee30e208cc07f00ba03ac12f8119079504761f58c9713761514ab281730b7e543208cc397017e05f426681f328221e141938131081103ce297800280ff01fc075948508a501fe075811d01d652140758311064e2c5c03f8119164501fe0758327162e050403f844f27d203ca03fc6d301d601fc1ab804f07d626ec2a281330a2a1c6c219414384be03aa0a0c0eb00ba07dc08e412984be1d4a03fc0eb00fe0476a4285fa80ff04740948b1f00ba114c30881f70e860304470800901d60d5c027807f026708f44dd407f81d60174099825f00fd04ce104805d09be2c82094d48501d50476075948501d60c9c188845316462c5c08cc16701e7097c57f40eb8622017403a874728fa202c43e878d01d60cd49e780f3023211ccc0584c51e52331a08cc05d00ea4f3c28f947d101621149d183dd023214bc3dd8091093904662fd845327022c7a079c31100ba01d407593cf0a3e51f4405887d066a03cc9d281808213017410484df014503ce02e80750e8e11ccc05852f199d03ae188805d01d601d2077c6451405017602e80ef01e6048c08497fd240e0132084c1fb248503ce5e180ef00ea1e840fa835f0e8a03cc188835110161e9c02e804f164a07ac23289ab0a3e071c0c3810d02aa09b404397fc81e701740778bc306be013c08097fd1dd64f043ad9435037e147c2328b2481df04243d09485164a07bc5e181eb068e0d7ca0893e90f0a324c4d780dda52a1b5421a4069a7821c7c39782790eb5019645c804700ca00a403440d983be002a02ec35f0f4204cc61f8613017e017403a874503ea51dc458844504862f0a02ec0d902aa09b478680d9040a053c097813306be30fc30987a1223a320c7f293071ec6335c34782d1008e02fc0aa84cf201a00ac104814100ba1de408e87992a76046474a80f301de1fb406e812882834f7c48d413384be1e841af8075107e202c3c6880710aa03640aa84cf201a3c345e1814104120cdc65984f119ae334434388cb092a0b7425884ad0266082a0a0c0d904da055208dc25f00e9036608d83b51e1a0d7c4c6898f0f42048c06c8b2504121cf40a08075107e202c40188090f1a4a543fb88ab028630fc30980bf124251dc45c9057299e26ac2e485c7008e024c14941438f420d7c0a08075107e201c42a80d90412048c08d81431992523cb9780250716259482841438f420d7c39e8b25018226ac5e1414182462c9408ec25f06be1e8461f8bc327ee02a4649411b81b2082408d811d220a048c5e181dd03d63e4208ec4cf2516280a08dc7a102462c940f7810d06be01d43a2883f10161e9c5e1826b03d64d344d540d988fe0dc4091835f0f4232cc06c8075107e201c42a811b099e13cc92e959b02b20e2c828411b89d632ca06cccb3034e335c136910509a60362084c25f187d041e1a3842e820b00243b58323177102ce39b8474814f23343ff40879dd64f0407a92bc80fb413412f848c8033123400c40358e022b5c7284031a7f61da4703874d26e24e6c04380a70062041475d93cb006a150468b80b300fa4a02082c6df27360c0401640b391a64a042b980b310e232c42cb97a0816717d4671800a80634e6c68b82070e9a15ec2a080872736046c75d9371006a0e0c05180b301f200c46558f311b2d03e6174800a8167002437e92010166589c804817f005902ce05180311b22363c22c9034814f0e7c1d0874d040e3aec9e59371006a1bfc37380b31cd64c1c7f04087801a519c9fd874d040e4dc401a80a7010e1ca437586d5058e5fb47f28cca810f029c9fd874d26e23adc75d8207010e4e6c13f832b020a04744be814301f1041668b8a25005a0a5472c40a79d6e1d349b88ebb02364fec9cd8d1728ce147c04386770cfe06cc37197b32502029c23480df1cd63c740878104814f25f46738a24810f1d34bdd4039a89e106a009c0391b0e16ec289836f002615140438b5d27f23afc6b583dd018216149c084cf108e1e3c0708081032d021e00980391b0e144c1b780a706de00e46c3851302f22fe45f380872719039e08b88f8814f242c64b83dd1ad6080c043c52f1ae9004e01c8d870a260dbc0ae808700ea004c5ae85310c722fe2009c03902ba361c009852d1ae9004e75f83dd02de152401c815d06de361c2dd92b710ee20e41b780130102384420d4087810e267c5ae4087807205746ba851301260dbc01c8d870b7614b495b887b241a21dc41c874309fa27645fc80e10e46093444589850be202ec05e802b022218344ed841a80e7144c1b78311271a2fe201cd39b16ba00e46b18d750a26150404993091aaa0d0c68b95d680734e6c5ae851303de0dbc7218d6b01822fe404880e10f0a20f49c083dd2d11006e10c809105f50066378905e8027048c40a4011a90a004c00f80108027007400d803900e615241fc83fb0b22162c009801907125932039c01d0036) (q (ReplayFast.packedGroup 6 0x1d24136823d02661aec055832717822efc4688bb2815700e41048101062201740f9801f0a5e4adc440880d28fa01d203dc52f0156198c03d40ab8b8e183cac8407b8a5e198435591592b221834925403980f600e402e84df03e614bc0be800f1762003c201805d009e029412f807523224f04b5986d50e3e1cbc188812b0e050296007893f12821e6c02e801f256e21d43fb929500fe127c5d083df076a171c2e4861325725c644da82d3117101ee02e84df00f601d4bda807b00ea017435281f3003e14bc95b8881101a003c027947d062201a48584007911602ec05e8007022209a41da80b880f705f402e852f00f500e601c805d09be14bc05280ab2f6a01d2055c05d0a5e00e40be807a814b05f4170807500f7007c007879b089e097c1ef40398072100c02e84df03e614bc12f800f127e25043cd805d003e4adc43a87f7252a01fc24f8ba107be0ed42e385c9017e4ae4b8c825500f626d201cc03900b901fe00f800f176e172c24f403989be01d417097b4805f024c1f8401f82ea003e01c8075001e017400f845301e6029200fc00f003e00e403a807f00ba05f40808209016e10ac2718023005e12941e9814909f5007e01c8075001e0e5c03f805d03ca02ac22980f703f6048c352801f110220349349243094902de0fd812300ea1c2c9218487094a008a055c531014900e603f8884803f1cfc0fb856d2be2147c2678192801f01fc0808209001e01740638039099e02dc0a980c700ba00e4267807f001e02dc06780bd003e17c42f781df0072133c007807f00ba02ac05bc2452d6603aa055c039005a00140054039818e007c03f81010412003c2f885ef00ba00e4bf380ab02a6033c05e975f01b102ae122975f1e3244948a090ad20c900e603f810112ca00e403f80ab2e5e02da01cc05d00fe040401c82088157017403f81010412137c05580c70e862c8466280c1135603aa055c05d018e07dc00f807f0202082400785f103f60e440558cab018632f407784cf09e25ccc65d81bb10f2116470e868710aa180c64584b118fe50e46d5812f051a095c4d240ef801e17c4055801f1956030c65e80c700fe040402e81930f52147c09f813d26a206ec65d913713fa31fa055c01f00fe0404104805d0a9e035c0558c89020a133c0774105a00603aa055c07f0a9e0e3c0b481230e7602ac97f8391009e00440c98f4302ed031e00785f100fe17f408280c70bf5041603f8101041201740a08743020903ae4428074803f01fc080820900ba1d0c271801f01d617ec082cfb7110220344428ec100e903ae00785f1003e17f403f80c78732153c09195a10371007e02e807f0202082427185cb001e17c4027972d2e66197c43c87090eb62214461851f00ea029447b93c1162a0e6463f400f818e01fc007851f003e133c0c9805d0202082426f804f286a1eec4b28b21263e02448ff40c780fe003c28f804f0e12197ca1a870700ba0404063888500ea008c9e08a6c818f0404104851f03ee57c4bf396b710f2220438b88c3101a1acc063825f290a08cc57f85251879031e080820900ea0b8476093c1062e2c5200fc00f0a3e01fc02e804f02021c24104865f003e1eac0fb80c72be25f9cb5b8879186a1c5c461825f03121aca063c20900ba00e626f94b4803f040410485cb09c618c4457887d2b8a244c0f692ed00e9003e03f8101001e017400f81f70e864d44a0f820901d630d412f81890955003e02e801f26a207dc3a1941f001e01fc01c81010412046461b8075018e3e7408282e102d60c5c63f81fb0545046602e801f26a201fc0fb8743283e61cc30881191872097c03a80a5163e153c18b411980ba007c0fb874326a2507c01c915900fe013c8e091bb016e3cf4a4787b7079e109c005802d215a41f201cc07f007203de08082088073017400f9159009e1abc885401f80fe017408082090282017403f81010412013cade860b0c22184c31a875304be035442591c10f7e007c8ed400f80fe003c040816b0381003e02e800f00fe0404104814100ba003cade95c10c22184c43b86350ea620e401c40eb89c6055a061c0111d7d003e3a181f726a261cc8ac8095242221e443a88771102507c38b87150c22183c30690a30fee21843e68839038e072405d80bd000e106c20e8361078a169407b80eb0a0a0fa44ed8837244a030c3d7827b051e003c32440eb86c203ac1f489db24a6489440887af08c60de207bc211049503ae233881106f2118422f92e8801f16941e2836101d6030c125821105de003c08483e91066494c451881107de257407b41098a0a119c45a83ee81d720dc45e83e907de1412061c7c9045a092a03fc05d02321d0c03f817d01d60d5c188804f064e030c09481090f7205840ac85fd07d604cc64b83b7137615140a1956502e61c6c21d8081305e1eea0acc0eb064e04243dc811900fe05f402e88310c8d050e02e804f026608240a0c4df0f75042609480c3023201fc188805d009e4e34298852f081a050426792c1021105060a1805d00fe0c4408c938d0a5e5f9c0894109992e0422094c0eb064e017408c874300fe0c440a083110f7213140b086cd301621d43fb94070251030e0758327023201fc188805d02b2097c061416d84da0eba0a0d38d0a5e143a061c0c3028218d2061c743018602449c680c1295e14943c28c910262) (ReplayFast.packedGroup 6 0x4362026c031009a0854786825f04ae094426780330d4a03dc3f8809f1a361b6411789d30daa1b7489c82871286302c1d484fa813f450482c8f8d288e02440de404d84ae073c98380792972564c01893072e3a285478680330d4a5b540a389310512078c85391bd06ea4172019d71d014a035c0268f37009a39ac01980f280bf17a4b59858280670294217809f04b2017c07d8033009a00342389009214e0bb417e8303027e17042c780f1254e3b2426487df116a03e473a40f3813e017c07d804d001a45fc9ab80f3027e003c1608153867e002a04fc0c70099017e05280fb085e00cc026800d2afa564c2c495e500be027c84f405faafa162c02f4143ab3639a414f83be814b03ec019804d0eaa0d5405281431e6a564c01d86c12f4614fc735866b0329050e07d8355080a00ca052c0fb06aa00cc2028033047a029209fd0090b820a7485340c7801a3bdc0b280c7048600b2052c03301f61d5435e86910a7e5e8c3608355009a097c09f800f014a07847ef866b09861c64a8a8199214e00340a0903d1dde0a7c7a982431ff105061559498827f00cc07d835512010296052959a81f700ccbdb80fa825700348174105801a424a07dc04d01ae5c74b13800d01f604148e24129801a0f6207dd62705d603ec082c245005903ee0068f3c81bb0034769966b048a0f047a340d78066013401b80d70d8256845788f3681af00dc06b842e81570ab405540d7800a00cc02680ad09e601c450f8e6a813f425404f4033809a03740198073ae3a589a019c04d01ae03ec0828fe5260e10bc006811900e60bb4196832b04620bf411787f12ebe00cc205802c806710dc01983eb239a6082019d3550dfa00ca039c04d01ae03ec08293071fca046409483330fe201ca094c4290669046621790950d160974268872f0e524f0408c811b2ebe0cd47358f77143d046e394872f05820acc10b859d2e3a197417b8e6a82330cac187975f184e39aa082c42f001a048c488814d2e3a564c15f803b001e0cd496a9095213e429c76482a7053e1702019c00b20123b242e082e900664aca07dc51d0099037607b80d701f60dbc0188d870e86144c0098311085e420406e8b5d25ce003c048888b22ae38a4851810d020a03049838d6b25de5834143822f0dba0e9c02840fb8622035c191831f001e03dc84080fb01ae10bc71482150daa00c408c8155260e13ec977960d22721b74143825912860ea434e41198062035c07b8b9d043201345c584dd2e6621d441e842f1c525c7410a86d5001a047c3c1836b25de0c241c596d51c76051c5c041058daa00c40ec81d1027204ec97791392da2250a07bc307094604fc1e640f385660bf4a994073805a102c188800d25b600c421c87fd0a3e4f3c0398b5c81bb1dac1928b5c81af097c01880d7290a037436b85af040a1d0c9768311065e0c9c007877d02c2039c34640dd8062521407980d701ee1ff45ce81ef27ee50446a18785064e037207bc04d0062521407980d72fce137400681f70e86507c2b6851f1a1634e40f493e881e7035c63b8b13110a0c4405ac0b52719035e1298329290a0bec05f801b043261d43c2813101520fd2026c03101ae013406b800d026a08f407b80f304be2e144f140f381ae03dc006823d026a5d7c95383150a3e461c34887492ea20ebc267810106222524079842f298e4a1c12b89bb1e2e15f423c8ff111fe03bc77440f781ee003418a851f047a57941d784cf026a5d7c080831112921d240798105085e531c19a825d1376076c7f281b10afa2654063410581ee003411e81352ebe4a9c8c386830e925d441d784cf02020c4418a97a3129203cc215825f170a54cc082810d00760d9442180170cd604440378237109e3964bf389bb0d5a160492886968223347471b81df0eca3e3a082c25f01ee04d4baf823d001a2e148c38691075e03cc00b921f027211bc7f885f511fe3ba40e68237109e089c12d40f7847a579409a975f001a0c543a481011352047c01b87f1104a26ec25f8de90572005a079c40310561062077c42f04a216f440d40d79b6a18540fb842b0e8603bc6d4971d01ad03be9a8941f18ca097c30a81f708561d0c9a8941f1aaa062446a40d79b6a147c290852f1b622dac369838701ae5d1c24b800a81d70acc16090d481b30acc00740c7801a3cf400591c5039a41f205cd62f001d02ae163800e814b261c771406787aa1124033407f9ca25aec1da824e80eb08ac8e4405d8faa50ba01cc5450062013c9d6811c803f0b7c74b400f8062007c0078bbc803f003c03a8ba10f3601fc02e801f06223cbc08d401f801e01d45d0811b00ba01fc00f800f0f364d44440880d0072023c1a3883f01ee1a9409181fb068101fe02e85210a5a00e4007808f17722f04061830b27f201342bb90b10292124203ac039001e017403f852100ea023c1858bc080eb017403f852d0072007c00780750156029426f84dd04122edc0d6808e814b02fc0fc861312260344bf49719019e21d401485a1252a0cec95c407f8216094401c805d003e003c05c820909be570443a9295011e1e6c03f81f725720294112943901862ecc3b78bc0817300e400780b782020cc404740ab801e1e6a01cc0390412017400f8743001e02dc05597b706221e6c1208bb8816f00e4104805d03e6007c29792b710ea2184007804f0202)))) (q (q (ReplayFast.packedGroup 6 0x3c0568117056209d477540498d0e10bc00e83b5075a149c3ee87d9273a201c40188550fee615c0128f0d008b216c9e0872f10be3bac13a813d05025ec40a8877a804b09a402d804509650086217801d076a133c024804b010a0254046800900be0754240893316b20ec449a939d09f213c4403880b00362e3c42a878d108a1a1cc2b802116fe49c416c8e3a80434ea40128b9500422cda02fc42f09ea0072025c4f50b050126267856500be33ec2b2842f003a0ed42678085011a012cb598381123a247cb99874309f213c443c801b16aa2154343985700924fac0688b510c4e0e12024c269008a0124988404bad662d4a00dc4cf00361ff4b598b5d0a26004c1ad4029a282005478c802d005200741da8251113e418a000c06d0096147c31086250e5e00340189325000216d410b8267062202cc9e793c1015902ce00793c1219100063128621264a00c4036804b0a3e09644a78001001e02ccbfe8a6d015a0c7c79740b38e420034b118235066a5f92056c00f2ffa29b4252863928b900064a7803103aa1894310932500da012c28f82590e42005400e800d050a3c44bf28311056655f4195963702aa115c26784f1005a000405680df1376409c2b4887910ea21dc42a8861251a1a9c3018d7716aa5c5c29b40ada79e1ff4170885b01222cda036c259002a018e0069418809700347168259001a564c2da894f0ca21c1c33b8498802b00dc02584890e521c843fa801d00de00543db80051f0d012e00a87b704be01bc0028037003a02cc03981a50336018c278964d015a01b402540b3802a01bc01b8005003a003421987eb1a02132c47d906f2c99005601b8014814b01bc12880051e1a027e006800b2216417414b910880e700141ea404b8fd6340426595731e090076011806f004600740258f0d220a0f0c1e3971d21e1012e0398023013e0accbaf804b09de0b5204fc25f00e6008c00e809f01430afc0aa409f80661a94007975f05c60ef47698fa314da0c1c3624073803a008c79b801d004601cc4b5971d01b901ce011803321ce00341bd82450c8201be08f8154804701bc12f801d004606a401b87e51fca01c408c406f813e01ccb8e801d05d6003cb8e800d24e601ba04fc01d006601ccb8e802305823b2435590a680e75c740118073001e0afc160801d05660034bef815280e75c7400697df00df00c4b8e801d1cd6014c12c802304be00cc352800d214e0b8c06f843d26161bda02ac283028a0334a4a4053ae3a012e063801c8047012c082801d00965c74ab4801d00965c7401980230b96425412f801d00661a9400695312b3e00dc9ab84a52f62056c0564023ae3a012c00e9569001a471200ec25f00aa00c421585f100a601cc0118081048a007472c94c70a3e065a00ec0330d4a0134b18880b10fa0204006809f087201bc00e832080df00cc018806f2d66137c42e409f806200cc28f854f03aa01bc443885c804701cc018842b0be2014c01986a5009a027c011851f0a9e15140ea96b910161e9c46a81d51b5e0da49c38b66813f528c016839d0c8a345a011c00d00465c7421940238062028403980330d4a013404f869f036a008a04fc031006610ac39e8261107e4fd44058d9b0f1a027a050c073006200cc352804d212a1edc9d4801d01421a7c35689290b0102862158031003a0754b5c880b0f1a00cc39e809f1b5e0da45b3816328b614a491d409f8be2245cc3a8867005a02f405086c9001501ce018842b0be2057403990950f6e007440f834f005901ce0188d5100661a94996807280a7014c26780330d4a0134215873d00aa17c401894a300e6008c6cd869f0182098441f83e127ea153c0374073806210ac00686c31a9235442c280c107ba033c04088e5103d014e84a84cf00661a9402680730046014a039c7b7212a012c18884cf00661a94026842b0d8601cc2b280550be20074a519447275206446a740738062354202ac0330d4a0134006910a80a700cc352825f009a012c1888225006200cc215873d0d4a35441a688050f9a091c15b806e809b09440d5404b84a200cc352804d0096097c0d5404b80e60134038816b04be133c01986a5013e003c02585cb0166274c029832305220eaa025c033099e013412f807102d6027c007804b08ea274c0298323001a00cc02983ab01223fa41bf8689099e1a94018971d03aa0d4c7dc82730d62071c02184a92311014e1c082e104c5012e0268033099e097c038816b013e003c352800d00960c8c1a482e100625c741b5805313de170c59b822f2d7a5cb4308865f008613ec5998147096a58bc47f4053842a085c0068eeb08264f0496c871f2fc9012e0268071025200cc267825f02d6027c128800d00625c740ea836b0716012c02982910a4d014e352800d2d7a571438b860d0c1e21e443d86b1105222ac32f83c90c621d6c953835d048a4f047b8820f008e088491680430cc2161a025c03103aa003448e85e90096015402996bd2b8a5cb438a860d0c1e21e443a887b0cbe20a443088ab0e124a9c1e486310a3e09142f88e190012071c05d854502122d5a04fc2a905c60c9421085e90062172cb9690a4809b097c12884cf1e1a0134007975f00e205ac05291b90062027a052cf0d02560292038c03700e1013610a804d01ae01c603880ac81af3c34052971d025502968a083c52e3a) (q (ReplayFast.packedGroup 6 0x4e21780010de20b0413c4011805210ba004c003085e00140008fe504ba089427a81d5002a13c427c83b50056003cbaf80130022006c01080230bea11f474d800928ba4e54bfe4011801e0c7c2738019002100ae0019307085e0014000800d00560c44055875b006a10c436e8979050e5a6c2e2403580560c4405583e5001a00d41228074806b000c18880ab07ca10bc00a85f506da02c2015c003085e001400a801b0059008e0068f0d1f323e547b280230b4e3e5a012cf0d201a00ac82e889f2211008e217825101de227c01581e680270c940094019ac7e2d72008c1d516b22d747078b54800702a40014009801e0504baf903d053e40147f78fff039a3b72001ceb709f200444fa82050032000c3a784f1290a0034267888506221bf43728087209a5684baf95930b6a097c9838fe5091623bc7ab843d034623344eb80a3006a0022008c4f1000613e40129715110a08e475b800f040a0064a42800d076a133cbaf92a70046047c0a590372afa004409385890b1a105c01c8113008a5f9c16f869480730c4400683d50892112c940843708d208cc4eb8035a71a20ba011c00d1d6e5d7c953800f040a0ed488e8fe52a66008c68b84030072093c6588492804b3adc1029485004a097c02d40259d6e5d7c01282050e9e44747f2814f2a6604ec01a825d0e523e1a01ac205029e04e488e800d1d6e5d7c9538885001e13e43a780190aca13c4a4283b5098e008c68b92bf080616242c6845d00fe105c37b402380460042001c74f09e252140068049040a13e475b80030096221412f81032ebe016c01a86eb1f0d016e21290368097221475b874f001a1bf4372808700f9012602497150032133c27c8eb7110a000c00783110a5e045c02d804b0652566415e405b85f65664220404b83e6024405f818f0f3e4a3409888772de20fd2024d715003213c4a4284cf07ee0e3410e828b09f2000c10c8eb10d6a075c01c8008808f175cbf38b02803313d490380190096058418e825f290a3adc007804718ee1f8c02487fd1be604c408b8270808f13c412f874f040a3adc442805b015208e4007801900960c74a42800d076a017c20189bb00da199408b903d0296049c08f800f001a424416f975f008e024430c4047801a3dcc7f68edb2546011c0ef930280db000c089860502ce37aa02fc00f1a2e223402f806d0cca000c08993f70c0901b6007800d21223dcc7f68edb05be5d7c2f892a30f6a3faa02fcc690146089c3328f7e80b7003c00680f50dca1bf4ac9939313ea3bac8268fe52ebe568422d8f5711de10f4466823b1b9a0b7c681404b8152006412f84f1056a1dec6a18c4d012207bc39e8613017e23846998eb7110a34d40078665022e012c07a95931dd6403416f8ce8809734d43a78d3b001a26ec81e8d3d2b06047c22c8fda8033521400c80a9168d0066a4283b10b06097c587942f0fae1fe4113874f001a012c2f88009003209b40998cbf17290066a4283b109e22e3c12f8b0f009617c40048583285e1f6c309833d0e9e00345ce873d0d0e3adc44282cf0d9a2e542a289bb023a021c00c404b8762160ca179295114a1f5c3e682270c26012c3198b9c809704041888248809307bc27c86d6808b000c08997e70d19009612f89e2804700340a0903d053e3d4c7fc8243200d004600690531e1a4224b7a8730800b00140118390800b52140088025001a001406f80451c0e4a02022c015085d00962678347085e01141a38025085e09440068049005a3c34885824521ba027c199975e80930d1c21780a5004b10bc00e8031024606b40fd92432ffa0ccc0124045ad660c44012c01502d5001600680110a9e10cc00284388027075400d842f003a133c01080130096009429384f909e21d141a886d70d32201c40588030d0e21543d387f700920be4022953c8093149c1a8880b0f4e1b5ca2d818f02be045402440258096006c0ea8013004210bc00e84cf00b613e42788d871af21cf4343805f00da021401293bf0fa502166b480e1168a18443c481c502c605844708855096235fc68f80df08ae1514a5d406d83aa10bc28f84b90a66037c9d486d31ad20384b938785071620f417f93b307ba4dd428d803b260d017e26781c7039203046b480250f9e1f4c42a87a709620634247818680b7012c00d81d500260084217801d099e53343a28351100e202c40288550f4e1f3401284f909e237846ec868727a2071c0e4897f2ff2061a025c01b03aa004c217801d075a0d4c27c84bd01a620143e6802525560eea009c021085e007426793330a5e004c1d584f906de1cfc441982e802714bc2679333085e00743a1938d294a60bc76a8477038e07140b0887910ea21dc27c84f100261dc442a883d0f9a012c01286870e1a12c49d984571e1d008626780030042009402d96b30cfa47a46b2405b8c0a35c4a668dd0804b10bc84a8225048d008626787d30fa221f4404939d1a2a19f200dc42f003a133c010809109ea006c24096b30cf9006e217801d0042024427a81d509f2006c278809701320224267804b004a01243db856326660f7443a80df10c24ea4281404b8a6e4ccc34c40258d0e07540488097011210bc00e83b50092158c999852f10f221ec1d587c70f861c3442a87e7115609bcc2b80251e323c34355804b042e0acc16080eb00aa3bd416585ea8097) (ReplayFast.packedGroup 6 0x133c00d8011011e00940138859005a002c1a282c9185605fc01f8041095e3fcc0e6903880833c5c03c80b8807f0e2c0ba839b00823c34a0685cc802b01d421f801504cd00967758061012d0046278802f094605ac0db813b00e601bc046400f80625c74049809500a2042c26780f710b2023c02984fb297a010cbf9852f001e01c402a80250022110c01f865f0586012425d8ecc804b009401f400f81260254027810b00da017c03a843f00f6021c0338721002a003cbf24097a7823bac06c875a812b014426784112cd9024e27b816c807f39ac25a80ae803f59ac47682a92ce200aa004cf0d228200247c6803f21c9007600e801e808f0944023402f84a200ba014c029003d00f614c803c80070a64001402b853200aa011c29900450136026801e801f046c0074069853201a2035c29900d50246087800e811b175400f40898532031202cc29900b1021e837801e810b0a64a99408384a208e203fc299206d01f614c903280f7425400f4075803e5ec4007406faae6007a036c01f22ae003a033c68b003d018615d800e80bf085c007405584b2007a012c2c1001d006e10a800e802b19dc00740099e1a4504872950721b2039400a40079f1a450487283f321b1000602f8001000e000cbaf8009085e481c7f28341216207ec77593c12b3a503a004c003001e133c0158001099e00c418884f11fca512c08b808f01861dfc79286fd0625001e02f800102ea133c217803106220ed419981350656085c15f82c105662164047823f00aa13c4013944b004a5fccb59856f0a5e2fe45ec894d1296006c43a861f000e0024071807b0a8a3d2a012c42f04a20ed4012405f81421212020c3b500820e6c14481de80b7004cb0d404b8026012a029c01300c205d2028c0010025012eb098060809305d440997f32d663d745fc403b8076000403782908043097c010404584be007a01dc03b01220114b95802c808b2214009403b8122004c3a78033003a013c0be8b8500761d6c38192ed0bce074416d80450a9a3dd48b286ab1efa5f72022c11f104a4cec055403b82fa0244009804f170a007400f80bf03de50443c281310e9e0cf4019832f06aa00ec68b87f3137628ac09782f102c634a41398d3c8077004c01986a50c82000c2f9403981361e549988a18805f008421740278f2a026c40997b51431008610283911d6e00840019168804302a475b80230e9e08141c883a5240e2214132804f004254ccbaf814f260e04e40138373001d009e37e905f0dca5434ad0848d0a3210f47ab80a680430814000916902a9007e018842f0072007c0179207174e069c5d584d72e6e2e8c0ba8021026e1a3c988838b040a1014735401f8072007c0134039820e3164442810718b20c9c01c4027804e31da01cc039007600c4a428eb7110a023c0078311175a05d40b0874301ce044a01dceb7040a00ec01ec13d024e053a01dc031007200bc01d872718ee5214587809103de3adc0078c47055e044a01dc01f004d00be352802e807300ec62880310072313201dc6a5174a00be9038032804f009c21740078a5e1d0c20180932306001c01740278652009ca42888516260c4405a8bae8073007c21740098a5e137c0fb833902c2187c99380830116002200fc01f006b3adc007402ba20a000c806401f804e00ac1c880a9011e0a2c5818035161a11ac26c88791186044c332892f003e2c1c580800124c900d614583a502922c1c1f38b008057009c44280a90622044c26f95872b32071c5d282bd0122033a013c601004e044c00782d709be00ac39981f905c600d43ac85671d321a8429080c30eb900d626f95aa80571d5c00780a90fc20c64acc94850eb1009e75b842e80474474001926480431d5c0fb81ef096e2eb200dcbc917dd00562d081de8007003c091814d03ba000c00a803b2ebe5074ac0959301fa40dc90a85890b3e162c77581db268a006c0a18021033e014c12f8bcb17d24044428888917b5008606a842f041a050c2158eeb0806133c21e84370a3e0fac05492ed062213543c88111046e008413b90d50cca00cc28684f317fd00862158bcb165e4e3435f401baca2112421b40158246077401683010006048c0ee802d1cb25bec01d9593242a02ba001c1dd09ea013c0018e07283a162400d88d30246053481b81db0076497427a9399002a0f5200dc00109ea000c091808f09f213c40a6810d0402028c60792ed01521284297831128e62f72001d75f0036048c92e814d0076507400194fe803713d402781dd003600842dc843c8043006c09186fd004200f41be83cf02f6107c07f4021824613d402781dd029a10dc0339036803710bc0a692ec802b0f3c096964d089207c2008c011002a0ed479b8e6b2c4e429c01880fd09f6170425a829b015e0066162800e802b004444283b500623cdc27490a6802700742174011876a5c72006c4e10c09002606d82f101da2782002c8272e65000e06a8627004e412a000c019001203f400284f50006006c12283110042000404e82228003002407e8003085e001400d831109ea091401088cf000225e40a59593002a13e400691572c5e04940288f1711d20f3ca94910b23b6102a004c003000a13d427c9307001216d400980110032091401086d525de2264a3c402183aa10bc267971501d242a443f84748033000c21780150059))) (q (ReplayFast.packedGroup 5 0x442eb4013806200040029485000e000c01986a5003a00240078205110a02a4041803d00263f9403e8015002e1d7c064877a802f00141668006802b186406486be802700040029485099e00cc00e80070b02160c023801187ce170a007c001000a00cc00e8009000e0b7c10280a9007a186435f80c90b850026004800b80420002004c00100160024956400b800200240028033000e00ec005842b040a521405483b109c600f488282df04c5002e0008005007600cc352801d000e0814442800f290a02a4041803d00222d9c59e8b2f03ee002c9f44011807600cc00e971109c622941798b46801f00040048205000a00ec019801d000e4414bf382df290a02a401e8b36801300c40008005290a00cc352801d017e001c01d8205110a02a4041803d001210ac1d8826304e6002e16f808100c50026000803b290a133c019801d2fce2d9c5a3805d2e2100160188001000a026c0ba804500160004022802f000200243aa8751000a1ae410281a7080a3dac1de400980020114002809b02ea0024005c793290a023c02b9635005e1ae2004c001099e05d4002809b0e86013c0038101062a02dcc2483110a3e015c3ba856b02c221dc94692bb002d0016000802100022214000800506aa001ca428155265601fa002c00106aa002402280bf02ea184c19e8007099e000c00581f72e66034400280cf2d6e21d410885d3029e4a5409782f1290a0c9c047834502c2251c032400b800202fc0ba8613067a30bc601948b290a0c9c452808f17c6015c178812f029d00261d780012f6e0004003800306aa3af40d38fe5047a000400b80030eaa57947a882b8800f00d4000c031009e003c085800b00120004960830702aa3af4ac9811f240e1d6c9e0878325de0224003802917ad0026027800f0216002c0098155060e04340478ebd2b26047c3608011003e01340c580088023003c0aa95930d82004cb098311001e002c75e8f3700b5003e0078051099e013c0058015000201a45eb802b0032023c008803702d5006602884cf0016045c02c944a802b003c028800b0006133c21481d500a652f45eb400f801e13e402884cf00160d2c03581210071003e02884f90016000c267966d00b608f4273400b8062003c00581550032061400583da801f002c009817500ee003c025851d0121003e1d7800b801e13d4027802f00da01440ba84f9047e0ed4267800100be006c008808f004a009c00a807100aa002c1b683cf1c0e02c49b580cb0806022c02084af07a2473c17382f50a3e5fcc2e687770c2251ac712889b0ba216842fc400b801e0f54007802f00da13d4027800100be005403884f900a2) (q (ReplayFast.packedGroup 2 0x7400480070006081400888850152020c220803d1fca0b9403e8016802300040038005001a0024019800f85be008c172400d8002004c9568001000a00cc352801d0012001ca42800f040a22140548083007a004400a800d0ebe021400b400d800200240028033290a004c007910509c60032008c5810b06) (ReplayFast.packedGroup 1 0x2c004800d000200c41d6400180020014006842b0066002400384e30006003c882400380020014019800d0d4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38221 : (runProg 6 (evenMask 217) (s38221,get4 s38221 0) p38221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R Z7100 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4628,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R Z5377 u86 86),Z1923,Z1923⟩,⟨(R u126 Z2790 126),Z5869,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z247,Z3764,(R Z7387 u83 83),Z247⟩,⟨Z1262,Z4824,Z1262,Z1262⟩,⟨Z2135,(R Z5514 u106 106),Z2135,Z2135⟩,⟨(R Z3015 u106 106),(R (R Z6544 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R Z7665 u92 92),(R u65 Z446 65)⟩,⟨Z1481,Z5089,Z1481,Z1481⟩,⟨Z2312,(R Z5618 u106 106),Z2312,Z2312⟩,⟨(R u126 Z3224 126),(R Z6812 u68 68),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z689,Z4384,(R Z7760 u116 116),Z689⟩,⟨(R Z1759 u106 106),Z5170,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2511 49),Z5744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,Z6961,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R (R Z7130 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4696,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R (R Z5400 u86 86) u106 106),Z1956,Z1956⟩,⟨(R u127 Z2847 127),(R (R Z6074 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z277,Z3817,Z7460,Z277⟩,⟨Z1294,Z4851,Z1294,Z1294⟩,⟨Z2152,Z5536,Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R (R Z6635 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4148,Z7689,(R Z485 u12 12)⟩,⟨Z1512,(R Z5108 u106 106),Z1512,Z1512⟩,⟨Z2349,Z5660,Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R Z6839 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4440,(R (R Z7799 u40 40) u104 104),Z710⟩,⟨Z1801,(R Z5313 u86 86),Z1801,Z1801⟩,⟨(R u49 Z2542 49),(R Z5768 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7159,Z88⟩,⟨Z1085,Z4765,Z1085,Z1085⟩,⟨(R Z1999 u40 40),Z5428,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),Z6312,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,Z7588,(R u15 Z309 15)⟩,⟨(R u82 Z1332 82),Z4871,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2231,Z5556,Z2231,Z2231⟩,⟨(R (R Z3121 u92 92) u116 116),Z6712,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4259 u86 86),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2377 126),Z5702,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3271 63),(R Z6872 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4515,(R (R Z7828 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1832,(R Z5335 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2632 113),(R Z5798 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7006 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3733,(R (R Z7342 u83 83) u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4803,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2090,Z5469,Z2090,Z2090⟩,⟨Z2968,(R Z6456 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3930,(R Z7639 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,Z4901,Z1401,Z1401⟩,⟨Z2256,Z5584,Z2256,Z2256⟩,⟨(R u126 Z3208 126),(R Z6737 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4305 u86 86),(R (R Z7741 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5149,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5722,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4564 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R (R Z5356 u86 86) u106 106),Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z5833,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,Z7030,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7106,(R u1 Z7 1)⟩,⟨(R u79 Z792 79),Z4644,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1931,(R (R Z5383 u86 86) u106 106),Z1931,Z1931⟩,⟨(R Z2802 u86 86),(R Z5986 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z255,Z3773,(R Z7424 u92 92),Z255⟩,⟨Z1268,(R Z4831 u106 106),Z1268,Z1268⟩,⟨Z2140,Z5522,Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4036,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1495,Z5093,Z1495,Z1495⟩,⟨Z2326,(R Z5635 u106 106),Z2326,Z2326⟩,⟨(R u126 Z3228 126),(R (R Z6819 u68 68) u92 92),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z693,Z4400,Z7764,Z693⟩,⟨(R Z1763 u106 106),(R Z5175 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2525 113),Z5750,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z6968 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R Z7134 u116 116),(R u1 Z36 1)⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z1960,(R Z5409 u86 86),Z1960,Z1960⟩,⟨Z2855,(R (R Z6144 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z288,Z3828,(R (R Z7472 u40 40) u104 104),Z288⟩,⟨Z1301,Z4855,Z1301,Z1301⟩,⟨Z2156,Z5540,Z2156,Z2156⟩,⟨Z3085,(R (R (R Z6642 u40 40) u104 104) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z497 76),Z4156,(R Z7694 u116 116),(R u76 Z497 76)⟩,⟨Z1532,Z5113,Z1532,Z1532⟩,⟨Z2355,Z5667,Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z6844 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,Z4460,Z7804,Z714⟩,⟨Z1811,(R (R Z5320 u86 86) u106 106),Z1811,Z1811⟩,⟨(R u49 Z2547 49),(R Z5772 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z6990,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7166,(R u1 Z92 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4786 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2016,Z5443,Z2016,Z2016⟩,⟨Z2935,(R (R Z6324 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z334 79),Z3863,Z7596,(R u79 Z334 79)⟩,⟨Z1341,Z4879,Z1341,Z1341⟩,⟨Z2238,Z5562,Z2238,Z2238⟩,⟨(R u63 Z3137 63),(R Z6720 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4268 u86 86),Z7723,(R u79 Z557 79)⟩,⟨Z1618,Z5135,Z1618,Z1618⟩,⟨(R u126 Z2384 126),Z5709,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6877 u68 68),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4520,(R (R Z7832 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R Z1839 u40 40),(R Z5341 u86 86),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2658,Z5805,Z2658,Z2658⟩,⟨Z3525,Z7015,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3741,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),Z4810,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,Z5477,Z2104,Z2104⟩,⟨(R Z2987 u62 62),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z3988 u86 86),(R Z7644 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5076 u86 86),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2273,Z5594,Z2273,Z2273⟩,⟨(R u126 Z3212 126),(R Z6742 u68 68),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,Z7747,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u40 40),Z5728,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,(R Z6922 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z4580,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z5363 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z5841 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z7034 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7114 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4659 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R Z5387 u86 86),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6000 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3797,(R Z7433 u92 92),Z261⟩,⟨(R Z1283 u81 81),Z4838,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2144,Z5527,Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z466,(R Z4127 u86 86),(R (R Z7675 u92 92) u116 116),Z466⟩,⟨Z1500,Z5099,Z1500,Z1500⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z697,Z4408,Z7768,Z697⟩,⟨Z1787,Z5180,Z1787,Z1787⟩,⟨(R u113 Z2530 113),Z5756,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3410,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7145 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1064,Z4754,Z1064,Z1064⟩,⟨Z1970,(R Z5415 u86 86),Z1970,Z1970⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6266 u40 40) u83 83) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),Z3832,(R Z7567 u92 92),(R Z296 u86 86)⟩,⟨(R Z1313 u18 18),(R Z4861 u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2212,Z5545,Z2212,Z2212⟩,⟨Z3092,(R (R Z6648 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4172,Z7700,(R u15 Z524 15)⟩,⟨(R u126 Z1542 126),Z5118,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2363,(R Z5673 u106 106),Z2363,Z2363⟩,⟨(R u127 Z3258 127),(R Z6851 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,Z4484,(R (R (R Z7820 u40 40) u104 104) u116 116),Z718⟩,⟨Z1815,(R Z5327 u86 86),Z1815,Z1815⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5781,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3465,(R (R Z6994 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3716,(R Z7171 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,(R Z4790 u86 86),Z1129,Z1129⟩,⟨(R Z2027 u104 104),Z5452,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6404 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z343 79)⟩,⟨Z1366,(R Z4886 u106 106),Z1366,Z1366⟩,⟨Z2243,(R Z5568 u106 106),Z2243,Z2243⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6725 u68 68),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4276 u86 86),(R Z7727 u116 116),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1630 u24 24),Z5140,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2396 u106 106),Z5713,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3295 127),(R Z6883 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4532,Z7839,(R u79 Z743 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5345 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),(R Z5819 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3747,(R Z7361 u83 83),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),Z4815,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2121,(R Z5490 u106 106),Z2121,Z2121⟩,⟨(R Z2991 u62 62),(R (R Z6507 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R (R Z7649 u92 92) u116 116),(R u1 Z414 1)⟩,⟨Z1456,(R Z5080 u86 86),Z1456,Z1456⟩,⟨(R u76 Z2277 76),Z5603,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3216 126),(R Z6747 u68 68),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4341 u106 106),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u79 Z656 79)⟩,⟨Z1730,Z5159,Z1730,Z1730⟩,⟨Z2492,(R Z5734 u106 106),Z2492,Z2492⟩,⟨Z3341,(R (R Z6929 u83 83) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z761 15),Z4592,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R Z5367 u86 86),Z1905,Z1905⟩,⟨Z2769,(R Z5847 u106 106),Z2769,Z2769⟩,⟨Z3585,(R Z7058 u83 83),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R Z7121 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4676,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1946 u40 40),(R Z5393 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6018 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z267,Z3811,(R (R Z7446 u40 40) u104 104),Z267⟩,⟨Z1288,Z4846,Z1288,Z1288⟩,⟨Z2148,Z5532,Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z6612,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4140,(R (R Z7685 u92 92) u116 116),(R Z480 u12 12)⟩,⟨Z1505,Z5104,Z1505,Z1505⟩,⟨Z2344,(R Z5656 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3244 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z705,Z4429,(R (R Z7781 u40 40) u104 104),Z705⟩,⟨Z1797,Z5185,Z1797,Z1797⟩,⟨(R u113 Z2535 113),(R Z5761 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z6981 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4758,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),Z5423,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6280 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z3847,(R (R Z7575 u92 92) u116 116),Z300⟩,⟨(R u82 Z1322 82),Z4865,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2219,(R Z5552 u106 106),Z2219,Z2219⟩,⟨Z3109,Z6660,Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4180,Z7710,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2372 u62 62),(R Z5691 u106 106),(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u127 Z3263 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z722,Z4500,(R (R (R Z7824 u40 40) u104 104) u116 116),Z722⟩,⟨Z1821,(R Z5331 u86 86),Z1821,Z1821⟩,⟨Z2594,(R Z5789 u106 106),Z2594,Z2594⟩,⟨Z3501,(R Z6998 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3722,(R (R Z7332 u83 83) u92 92),(R Z163 u12 12)⟩,⟨(R u88 Z1159 88),(R Z4797 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z5460,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6420,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z3883,(R Z7633 u92 92),Z353⟩,⟨(R Z1390 u92 92),Z4894,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2248,Z5574,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R Z6729 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4292 u86 86),Z7732,(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1655 u92 92),Z5144,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5718 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),Z6893,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4545,(R Z7847 u116 116),(R u79 Z747 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5352 u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),Z5824,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3539,Z7025,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3760,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u65 Z237 65)⟩,⟨Z1247,(R Z4819 u106 106),Z1247,Z1247⟩,⟨(R Z2130 u106 106),Z5506,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u126 Z3002 126),Z6539,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4012,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z434 65)⟩,⟨Z1471,(R Z5084 u86 86),Z1471,Z1471⟩,⟨(R u76 Z2288 76),(R Z5610 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3220 126),(R (R Z6806 u68 68) u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4356,Z7755,(R u79 Z660 79)⟩,⟨Z1736,Z5163,Z1736,Z1736⟩,⟨Z2503,Z5739,Z2503,Z2503⟩,⟨Z3355,(R (R Z6939 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z768 15),Z4608,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R Z5371 u86 86),Z1918,Z1918⟩,⟨(R Z2778 u62 62),Z5855,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7101,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4632,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1924,(R Z5378 u86 86),Z1924,Z1924⟩,⟨Z2791,(R Z5972 u68 68),Z2791,Z2791⟩⟩,⟨⟨Z249,Z3765,(R Z7411 u92 92),Z249⟩,⟨Z1264,Z4827,Z1264,Z1264⟩,⟨Z2137,Z5517,Z2137,Z2137⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z447 65)⟩,⟨Z1482,Z5090,Z1482,Z1482⟩,⟨Z2317,Z5621,Z2317,Z2317⟩,⟨(R u126 Z3225 126),(R (R Z6815 u68 68) u116 116),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z690,Z4388,Z7761,Z690⟩,⟨(R Z1760 u106 106),(R Z5172 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2515 49),Z5745,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z6963,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7131,(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4700,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R (R Z5401 u86 86) u106 106),Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R (R Z6075 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z282,Z3823,(R (R Z7468 u40 40) u104 104),Z282⟩,⟨Z1295,(R Z4852 u106 106),Z1295,Z1295⟩,⟨Z2153,Z5537,Z2153,Z2153⟩,⟨Z3068,(R (R Z6638 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z486 76),Z4152,(R (R Z7690 u40 40) u104 104),(R u76 Z486 76)⟩,⟨Z1514,Z5110,Z1514,Z1514⟩,⟨Z2350,Z5661,Z2350,Z2350⟩,⟨(R u127 Z3251 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R Z4444 u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),Z711⟩,⟨Z1808,(R Z5314 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z5769 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z6987,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7160 u116 116),(R u1 Z89 1)⟩,⟨Z1086,Z4766,Z1086,Z1086⟩,⟨(R Z2001 u40 40),Z5429,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6316,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R (R Z7590 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1333,Z4872,Z1333,Z1333⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6713 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4260 u86 86),(R (R Z7716 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5131 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2378,Z5703,Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z6873 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4516,(R (R Z7829 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1833,(R Z5336 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2634 113),(R Z5799 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R (R Z7009 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R (R (R Z7346 u40 40) u83 83) u104 104),Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4806 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2093,Z5470,Z2093,Z2093⟩,⟨Z2979,(R Z6464 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3950,(R (R Z7640 u92 92) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,(R Z5073 u86 86),Z1407,Z1407⟩,⟨Z2259,Z5587,Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z6738 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4308 u86 86),Z7742,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5723,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z752 79),Z4568,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R Z5359 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R Z5838 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R Z7031 u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7108 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z4652 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,(R Z5384 u86 86),Z1932,Z1932⟩,⟨Z2806,(R Z5988 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z258,Z3774,(R Z7426 u92 92),Z258⟩,⟨Z1273,Z4834,Z1273,Z1273⟩,⟨Z2141,Z5523,Z2141,Z2141⟩,⟨(R u63 Z3031 63),Z6564,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z455,Z4040,(R (R (R Z7671 u40 40) u92 92) u104 104),Z455⟩,⟨Z1496,(R Z5095 u106 106),Z1496,Z1496⟩,⟨Z2327,(R Z5636 u106 106),Z2327,Z2327⟩,⟨(R u126 Z3229 126),(R (R Z6820 u68 68) u92 92),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z694,Z4404,Z7765,Z694⟩,⟨Z1765,(R Z5176 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2526 113),Z5753,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z6969,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7135,(R u1 Z37 1)⟩,⟨Z1048,Z4724,Z1048,Z1048⟩,⟨Z1967,(R Z5410 u86 86),Z1967,Z1967⟩,⟨Z2859,(R (R Z6248 u83 83) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z291,Z3829,(R (R Z7473 u40 40) u104 104),Z291⟩,⟨Z1304,Z4856,Z1304,Z1304⟩,⟨Z2159,Z5542,Z2159,Z2159⟩,⟨Z3086,(R (R (R Z6643 u40 40) u104 104) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z499 76),Z4160,Z7695,(R u76 Z499 76)⟩,⟨(R u126 Z1533 126),Z5115,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2357,Z5668,Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R Z6846 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4472,Z7813,Z715⟩,⟨Z1812,(R Z5321 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2549 49),Z5775,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z6991,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7167 u116 116),(R u1 Z104 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4787 u86 86),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2022,(R Z5447 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6328,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R (R Z7598 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1343,(R Z4883 u106 106),Z1343,Z1343⟩,⟨Z2240,Z5564,Z2240,Z2240⟩,⟨(R u63 Z3139 63),(R Z6721 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4269 u86 86),(R Z7724 u116 116),(R u76 Z595 76)⟩,⟨(R Z1627 u24 24),Z5136,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u126 Z2388 126),(R Z5710 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6880 u68 68),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4524,Z7833,(R u15 Z739 15)⟩,⟨(R Z1843 u40 40),(R Z5342 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z5807,Z2664,Z2664⟩,⟨Z3527,(R (R Z7016 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3742,(R Z7356 u83 83),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4811,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2105,(R Z5481 u106 106),Z2105,Z2105⟩,⟨(R Z2988 u62 62),(R Z6472 u92 92),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z406,Z3992,(R (R (R Z7645 u40 40) u92 92) u104 104),Z406⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5077 u86 86),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2274,Z5598,Z2274,Z2274⟩,⟨(R u126 Z3213 126),(R Z6744 u68 68),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4332,(R (R Z7748 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,Z5730,Z2477,Z2477⟩,⟨Z3327,(R Z6923 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z4581,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R Z5364 u86 86),Z1899,Z1899⟩,⟨Z2750,(R Z5843 u106 106),Z2750,Z2750⟩,⟨Z3575,(R Z7035 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7115 u92 92) u116 116),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,(R Z5388 u86 86),Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z262,Z3799,(R (R Z7437 u40 40) u104 104),Z262⟩,⟨(R Z1285 u81 81),Z4839,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2145,Z5528,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z476,(R Z4128 u86 86),(R Z7677 u92 92),Z476⟩,⟨Z1501,Z5100,Z1501,Z1501⟩,⟨Z2339,Z5653,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z4412,(R (R Z7776 u40 40) u104 104),Z702⟩,⟨Z1788,Z5181,Z1788,Z1788⟩,⟨(R u113 Z2531 113),Z5757,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z6977 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,Z7150,(R u1 Z44 1)⟩,⟨Z1065,Z4755,Z1065,Z1065⟩,⟨(R Z1971 u104 104),Z5420,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6267 u40 40) u83 83) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z297 u86 86),Z3837,(R Z7568 u92 92),(R Z297 u86 86)⟩,⟨(R u82 Z1319 82),Z4862,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2214,Z5547,Z2214,Z2214⟩,⟨Z3094,(R (R Z6651 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z525 15),Z4173,(R Z7702 u116 116),(R u15 Z525 15)⟩,⟨(R u126 Z1545 126),Z5119,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2366,Z5676,Z2366,Z2366⟩,⟨(R u127 Z3259 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R Z4488 u106 106),(R (R Z7821 u40 40) u104 104),Z719⟩,⟨Z1817,(R Z5328 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z5783,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,Z6995,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z148,Z3718,(R (R Z7295 u83 83) u92 92),Z148⟩,⟨(R Z1153 u24 24),(R (R Z4792 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),Z5454,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R (R Z7616 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1367,(R Z4887 u106 106),Z1367,Z1367⟩,⟨Z2244,(R Z5569 u106 106),Z2244,Z2244⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6726 u68 68),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4280 u86 86),Z7728,(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1631 u24 24),(R Z5141 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨(R u127 Z3296 127),Z6888,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4536,(R Z7841 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5348 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2707 49),(R Z5820 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3533,(R (R Z7020 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3756,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4816,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2122,(R Z5491 u106 106),Z2122,Z2122⟩,⟨(R u126 Z2992 126),(R (R Z6508 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4005,(R Z7650 u92 92),(R u1 Z415 1)⟩,⟨Z1467,(R (R Z5081 u86 86) u106 106),Z1467,Z1467⟩,⟨(R u76 Z2278 76),Z5604,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3217 126),(R (R Z6768 u68 68) u83 83),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4344 u106 106),(R (R Z7752 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1733,Z5160,Z1733,Z1733⟩,⟨Z2493,(R Z5735 u106 106),Z2493,Z2493⟩,⟨Z3351,(R Z6931 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R Z4596 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z5368 u86 86),Z1906,Z1906⟩,⟨Z2772,(R Z5848 u106 106),Z2772,Z2772⟩,⟨Z3586,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7127,(R u65 Z25 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4680,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1948 u40 40),(R Z5394 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6026 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z270,Z3813,Z7447,Z270⟩,⟨Z1289,Z4847,Z1289,Z1289⟩,⟨Z2149,Z5533,Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z6628,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4144,(R (R Z7686 u92 92) u116 116),(R Z482 u12 12)⟩,⟨Z1506,Z5105,Z1506,Z1506⟩,⟨Z2345,Z5657,Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z6834 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,Z4431,(R Z7788 u116 116),Z706⟩,⟨Z1798,Z5187,Z1798,Z1798⟩,⟨(R u113 Z2537 113),Z5764,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6982,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3677,(R (R Z7156 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4759,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1975,(R Z5424 u106 106),Z1975,Z1975⟩,⟨(R u88 Z2900 88),(R Z6292 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7577 u92 92),(R u15 Z302 15)⟩,⟨(R u82 Z1323 82),Z4866,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2223,Z5553,Z2223,Z2223⟩,⟨(R Z3118 u116 116),Z6672,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4184,(R (R Z7712 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5127,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2373 u62 62),Z5694,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3264,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z723,Z4504,(R (R Z7825 u40 40) u104 104),Z723⟩,⟨Z1822,(R Z5332 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z5792,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,Z6999,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3725,(R (R Z7334 u83 83) u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1165 88),Z4799,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2086,Z5462,Z2086,Z2086⟩,⟨(R u113 Z2958 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z3884,(R Z7635 u92 92),Z354⟩,⟨(R (R Z1392 u83 83) u92 92),Z4895,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2250,Z5579,Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R Z6730 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R Z4296 u86 86),Z7733,Z618⟩,⟨Z1659,Z5145,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5719,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R Z6894 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),Z4548,Z7848,(R u79 Z748 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5353 u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),Z5828,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7026,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3761,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨(R Z2131 u106 106),Z5510,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3004 126),Z6540,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4016,(R (R Z7657 u92 92) u116 116),(R u65 Z437 65)⟩,⟨Z1473,(R Z5085 u86 86),Z1473,Z1473⟩,⟨(R Z2289 u106 106),Z5613,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3221 126),(R Z6808 u68 68),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z669,Z4360,(R Z7756 u116 116),Z669⟩,⟨Z1737,Z5166,Z1737,Z1737⟩,⟨(R Z2504 u104 104),Z5740,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,Z6941,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4612,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1919,(R Z5373 u86 86),Z1919,Z1919⟩,⟨(R u126 Z2781 126),Z5858,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3594,Z7072,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7104 u116 116),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4636,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,(R Z5379 u86 86),Z1929,Z1929⟩,⟨(R u126 Z2793 126),(R (R Z5982 u68 68) u92 92),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z250,Z3767,(R (R Z7416 u40 40) u104 104),Z250⟩,⟨Z1265,Z4828,Z1265,Z1265⟩,⟨Z2138,Z5518,Z2138,Z2138⟩,⟨(R u63 Z3023 63),Z6548,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4033,(R (R (R Z7668 u40 40) u92 92) u104 104),(R u65 Z449 65)⟩,⟨Z1490,Z5091,Z1490,Z1490⟩,⟨Z2318,Z5623,Z2318,Z2318⟩,⟨(R u126 Z3226 126),(R Z6817 u68 68),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z691,Z4392,Z7762,Z691⟩,⟨Z1761,(R Z5173 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2518 49),Z5747,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R (R Z6964 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3651,Z7132,(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨Z1958,(R Z5405 u86 86),Z1958,Z1958⟩,⟨(R u127 Z2850 127),(R (R Z6076 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,Z3826,(R (R Z7470 u40 40) u104 104),Z284⟩,⟨Z1298,Z4853,Z1298,Z1298⟩,⟨Z2154,Z5538,Z2154,Z2154⟩,⟨Z3071,(R (R Z6639 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z488 76),Z4153,Z7692,(R u76 Z488 76)⟩,⟨Z1517,Z5111,Z1517,Z1517⟩,⟨Z2352,Z5663,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z6842 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4452,(R (R Z7801 u40 40) u104 104),Z712⟩,⟨Z1809,(R Z5315 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R Z5770 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,Z7162,(R u1 Z90 1)⟩,⟨Z1096,(R Z4784 u86 86),Z1096,Z1096⟩,⟨(R Z2002 u40 40),(R Z5436 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),Z6320,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R Z7594 u116 116),(R u79 Z328 79)⟩,⟨(R u82 Z1334 82),Z4874,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2236,(R Z5559 u106 106),Z2236,Z2236⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6716 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4264 u86 86),(R (R Z7717 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5133,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u126 Z2382 126),Z5705,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3273 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4517,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u15 Z731 15)⟩,⟨Z1834,(R Z5337 u86 86),Z1834,Z1834⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5800 u106 106),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3738,(R Z7348 u83 83),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),Z4808,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2096,Z5471,Z2096,Z2096⟩,⟨Z2981,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3954,(R Z7641 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5074 u86 86),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2263,Z5588,Z2263,Z2263⟩,⟨(R u126 Z3210 126),(R Z6739 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4316,Z7744,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5152,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z5725 u106 106),Z2454,Z2454⟩,⟨Z3324,(R (R Z6920 u83 83) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),Z4572,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5360 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R Z5839 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,Z7032,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R Z4656 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,(R Z5385 u86 86),Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R Z5992 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z259,Z3793,(R (R (R Z7427 u40 40) u92 92) u104 104),Z259⟩,⟨Z1274,Z4835,Z1274,Z1274⟩,⟨Z2142,Z5524,Z2142,Z2142⟩,⟨(R u63 Z3035 63),Z6568,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,Z4044,(R (R (R Z7672 u40 40) u92 92) u104 104),Z459⟩,⟨Z1497,Z5096,Z1497,Z1497⟩,⟨Z2328,Z5647,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,Z4405,(R Z7766 u116 116),Z695⟩,⟨Z1770,Z5178,Z1770,Z1770⟩,⟨(R u113 Z2527 113),(R Z5754 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6971 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7136,(R u1 Z39 1)⟩,⟨Z1049,(R Z4752 u86 86),Z1049,Z1049⟩,⟨Z1968,(R Z5412 u86 86),Z1968,Z1968⟩,⟨Z2860,(R Z6256 u83 83),Z2860,Z2860⟩⟩,⟨⟨(R Z294 u86 86),Z3830,Z7481,(R Z294 u86 86)⟩,⟨Z1307,Z4857,Z1307,Z1307⟩,⟨Z2210,Z5543,Z2210,Z2210⟩,⟨Z3087,(R (R (R Z6644 u40 40) u104 104) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R Z510 u106 106),(R Z4164 u106 106),Z7696,(R Z510 u106 106)⟩,⟨(R u126 Z1536 126),Z5116,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2359,Z5669,Z2359,Z2359⟩,⟨(R u127 Z3256 127),(R Z6847 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,Z4476,Z7817,Z716⟩,⟨Z1813,(R Z5323 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2572 113),Z5777,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,Z6992,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,Z7169,(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),(R Z4788 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2024 u104 104),Z5450,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6336,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R Z7602 u116 116),(R u79 Z340 79)⟩,⟨Z1355,(R Z4884 u106 106),Z1355,Z1355⟩,⟨Z2241,(R Z5566 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6722 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4271 u86 86),Z7725,(R u76 Z604 76)⟩,⟨(R Z1628 u24 24),Z5138,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u126 Z2390 126),Z5711,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6881 u68 68) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4525 u106 106),Z7836,(R u15 Z741 15)⟩,⟨(R Z1844 u40 40),(R Z5343 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2670 u20 20),Z5812,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3528,(R (R Z7017 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3745,(R (R Z7359 u83 83) u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4813,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2108,(R Z5488 u106 106),Z2108,Z2108⟩,⟨Z2989,(R Z6492 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z3996,(R Z7646 u92 92),(R u1 Z408 1)⟩,⟨Z1447,(R Z5078 u86 86),Z1447,Z1447⟩,⟨(R u76 Z2275 76),Z5599,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3214 126),(R (R Z6745 u68 68) u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4336,(R (R Z7749 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1712,Z5157,Z1712,Z1712⟩,⟨(R Z2478 u40 40),(R Z5732 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z758,Z4583,Z758,Z758⟩,⟨Z1900,(R Z5365 u86 86),Z1900,Z1900⟩,⟨Z2753,(R Z5844 u106 106),Z2753,Z2753⟩,⟨Z3578,Z7036,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7117 u92 92),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z904 82) 84),(R Z4664 u106 106),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1943,(R (R Z5390 u86 86) u106 106),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z263,Z3800,Z7439,Z263⟩,⟨(R Z1286 u81 81),Z4840,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2146,Z5529,Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z477,Z4132,(R Z7683 u92 92),Z477⟩,⟨Z1502,Z5102,Z1502,Z1502⟩,⟨Z2342,Z5654,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6829 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z703,Z4416,(R (R (R Z7779 u40 40) u104 104) u116 116),Z703⟩,⟨Z1789,Z5183,Z1789,Z1789⟩,⟨(R u113 Z2532 113),Z5758,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R (R Z6979 u92 92) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R (R Z7152 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1069,Z4756,Z1069,Z1069⟩,⟨(R Z1972 u104 104),Z5421,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6268 u40 40) u83 83) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z3842,(R Z7569 u92 92),(R Z298 u86 86)⟩,⟨Z1320,Z4863,Z1320,Z1320⟩,⟨Z2217,Z5548,Z2217,Z2217⟩,⟨Z3096,(R (R Z6652 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z529 15),Z4175,(R (R Z7705 u40 40) u104 104),(R u15 Z529 15)⟩,⟨(R Z1547 u86 86),(R Z5120 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2369 u62 62),(R Z5689 u106 106),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3260 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,Z4492,(R (R Z7822 u40 40) u104 104),Z720⟩,⟨Z1818,(R Z5329 u86 86),Z1818,Z1818⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5784,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3498,Z6996,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z154,Z3719,(R (R Z7320 u83 83) u92 92),Z154⟩,⟨(R Z1154 u24 24),(R Z4795 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,Z5455,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R (R Z7617 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4890,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2245,(R Z5570 u106 106),Z2245,Z2245⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6727 u68 68),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4284 u86 86),Z7729,(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u88 Z1646 88),Z5142,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5715,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),Z6890,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4540,Z7845,(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5349 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R Z5821 u106 106),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R (R Z7021 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,(R Z7369 u83 83),(R u65 Z232 65)⟩,⟨Z1235,Z4817,Z1235,Z1235⟩,⟨Z2125,(R Z5492 u106 106),Z2125,Z2125⟩,⟨Z2995,(R Z6522 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z4007,(R Z7651 u92 92),(R u1 Z426 1)⟩,⟨Z1468,(R Z5082 u86 86),Z1468,Z1468⟩,⟨(R u76 Z2286 76),Z5605,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3218 126),(R (R Z6778 u68 68) u83 83),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R (R Z7753 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1734,Z5161,Z1734,Z1734⟩,⟨(R Z2501 u104 104),(R Z5736 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,(R Z6934 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),Z4600,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5369 u86 86),Z1911,Z1911⟩,⟨(R Z2774 u62 62),(R Z5850 u106 106),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3587,(R Z7062 u83 83),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7128,(R u65 Z27 65)⟩,⟨Z934,Z4684,Z934,Z934⟩,⟨(R Z1950 u40 40),(R Z5395 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2841 127),(R Z6028 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z272,Z3814,Z7452,Z272⟩,⟨Z1291,Z4849,Z1291,Z1291⟩,⟨Z2150,Z5534,Z2150,Z2150⟩,⟨(R u127 Z3061 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4145,(R Z7687 u92 92),(R Z483 u12 12)⟩,⟨Z1508,Z5106,Z1508,Z1508⟩,⟨Z2347,Z5658,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6835 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,Z4432,Z7796,Z707⟩,⟨Z1799,Z5188,Z1799,Z1799⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5765,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3420,Z6984,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R (R Z7157 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4761 u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1976 u104 104),Z5426,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6304 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R (R Z7581 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1324,(R Z4869 u106 106),Z1324,Z1324⟩,⟨Z2224,Z5554,Z2224,Z2224⟩,⟨(R (R Z3119 u92 92) u116 116),Z6688,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4256 u86 86),(R (R Z7713 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5128,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2374 u62 62),Z5698,(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨(R u63 Z3269 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4508,(R (R Z7826 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1826,(R (R Z5333 u86 86) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R Z5796 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7000,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3726,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1181 u83 83),Z4801,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2087,Z5464,Z2087,Z2087⟩,⟨Z2961,Z6448,Z2961,Z2961⟩⟩,⟨⟨Z364,Z3885,(R (R (R Z7636 u40 40) u92 92) u104 104),Z364⟩,⟨Z1395,Z4898,Z1395,Z1395⟩,⟨Z2253,Z5581,Z2253,Z2253⟩,⟨(R u127 Z3165 127),(R Z6735 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4300 u86 86),(R (R Z7734 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5720,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),Z4556,(R Z7850 u116 116),(R u79 Z749 79)⟩,⟨Z1871,(R Z5354 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z5829,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R Z7028 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3762,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u65 Z239 65)⟩,⟨Z1259,Z4822,Z1259,Z1259⟩,⟨(R Z2133 u106 106),Z5511,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3006,(R (R Z6542 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z440 65),Z4020,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u65 Z440 65)⟩,⟨Z1478,(R Z5086 u86 86),Z1478,Z1478⟩,⟨Z2295,Z5614,Z2295,Z2295⟩,⟨(R u126 Z3222 126),(R Z6809 u68 68),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z671,Z4364,Z7758,Z671⟩,⟨Z1750,Z5167,Z1750,Z1750⟩,⟨(R Z2505 u104 104),Z5741,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,(R Z6943 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z786 79),Z4616,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,(R (R Z5375 u86 86) u106 106),Z1920,Z1920⟩,⟨Z2782,Z5863,Z2782,Z2782⟩,⟨Z3595,(R (R Z7075 u40 40) u104 104),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7105,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4640,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1930,(R Z5380 u86 86),Z1930,Z1930⟩,⟨(R u126 Z2796 126),(R (R Z5984 u68 68) u92 92),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨Z251,Z3769,(R Z7423 u92 92),Z251⟩,⟨Z1267,Z4829,Z1267,Z1267⟩,⟨Z2139,Z5521,Z2139,Z2139⟩,⟨(R u63 Z3024 63),Z6552,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4035,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z450 65)⟩,⟨Z1494,Z5092,Z1494,Z1494⟩,⟨Z2319,(R Z5634 u106 106),Z2319,Z2319⟩,⟨(R u126 Z3227 126),(R (R Z6818 u68 68) u92 92),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z692,(R Z4396 u106 106),(R Z7763 u116 116),Z692⟩,⟨(R Z1762 u106 106),(R Z5174 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),Z5748,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,Z6967,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z7133,Z35⟩,⟨Z1025,Z4712,Z1025,Z1025⟩,⟨Z1959,(R Z5406 u86 86),Z1959,Z1959⟩,⟨(R u127 Z2852 127),(R (R Z6143 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z286,Z3827,(R (R (R Z7471 u40 40) u104 104) u116 116),Z286⟩,⟨Z1300,Z4854,Z1300,Z1300⟩,⟨Z2155,Z5539,Z2155,Z2155⟩,⟨Z3080,(R (R Z6640 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z496 76),Z4155,Z7693,(R u76 Z496 76)⟩,⟨(R u126 Z1530 126),Z5112,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2353,(R Z5665 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3253 127),(R Z6843 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,Z4456,(R (R Z7802 u40 40) u104 104),Z713⟩,⟨Z1810,(R Z5317 u86 86),Z1810,Z1810⟩,⟨(R u49 Z2546 49),(R Z5771 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z6989 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,Z7163,(R u1 Z91 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4785 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2015,Z5439,Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,Z7595,(R u79 Z331 79)⟩,⟨(R Z1337 u92 92),Z4878,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2237,Z5561,Z2237,Z2237⟩,⟨Z3124,(R (R Z6719 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4267 u86 86),Z7722,(R u79 Z556 79)⟩,⟨Z1606,Z5134,Z1606,Z1606⟩,⟨Z2383,Z5708,Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R Z6876 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4519,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u15 Z732 15)⟩,⟨Z1838,(R Z5338 u86 86),Z1838,Z1838⟩,⟨Z2652,Z5803,Z2652,Z2652⟩,⟨Z3524,Z7014,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,(R Z7352 u83 83),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),Z4809,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2102,(R Z5474 u106 106),Z2102,Z2102⟩,⟨(R Z2986 u62 62),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u88 Z382 88),Z3980,(R Z7642 u92 92),(R u88 Z382 88)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5075 u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2264 u12 12),Z5593,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3211 126),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4320,Z7746,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5153,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u40 40),Z5727,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,(R Z6921 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z4576,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z5361 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z5840 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z7033,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7112 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4657 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z5386 u86 86),Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R Z5996 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z260,Z3794,(R Z7432 u92 92),Z260⟩,⟨(R Z1282 u81 81),Z4836,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2143,(R Z5525 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z6575 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,(R Z4125 u86 86),(R Z7674 u92 92),Z465⟩,⟨Z1499,Z5098,Z1499,Z1499⟩,⟨Z2329,Z5648,Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z696,Z4407,(R Z7767 u116 116),Z696⟩,⟨Z1786,Z5179,Z1786,Z1786⟩,⟨(R u113 Z2528 113),Z5755,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z6972 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7142 u116 116),(R u1 Z40 1)⟩,⟨Z1063,Z4753,Z1063,Z1063⟩,⟨Z1969,(R Z5413 u86 86),Z1969,Z1969⟩,⟨(R Z2880 u40 40),(R Z6264 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z295,Z3831,Z7488,Z295⟩,⟨Z1311,Z4859,Z1311,Z1311⟩,⟨Z2211,(R Z5544 u106 106),Z2211,Z2211⟩,⟨Z3091,(R (R Z6647 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z512,Z4168,(R (R Z7698 u40 40) u104 104),Z512⟩,⟨(R u126 Z1539 126),Z5117,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2361,Z5670,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,Z4480,(R (R Z7819 u40 40) u104 104),Z717⟩,⟨Z1814,(R Z5325 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2573 113),Z5779,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z6993,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R Z7170 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4789 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),Z5451,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6348,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R (R Z7614 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1364,(R Z4885 u106 106),Z1364,Z1364⟩,⟨Z2242,(R Z5567 u106 106),Z2242,Z2242⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z4272 u86 86),Z7726,(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1629,Z5139,Z1629,Z1629⟩,⟨(R u126 Z2394 126),Z5712,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6882 u68 68) u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4528 u106 106),Z7838,(R u79 Z742 79)⟩,⟨Z1846,(R Z5344 u86 86),Z1846,Z1846⟩,⟨(R Z2671 u20 20),(R Z5818 u106 106),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3530,(R (R Z7018 u40 40) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3746,(R Z7360 u83 83),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4814,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2109,(R Z5489 u106 106),Z2109,Z2109⟩,⟨(R Z2990 u62 62),(R (R Z6506 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z411 1),Z4000,(R Z7648 u92 92),(R u1 Z411 1)⟩,⟨Z1452,(R Z5079 u86 86),Z1452,Z1452⟩,⟨Z2276,(R Z5601 u106 106),Z2276,Z2276⟩,⟨(R u126 Z3215 126),(R Z6746 u68 68),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R (R Z7750 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1723,(R Z5158 u106 106),Z1723,Z1723⟩,⟨(R Z2479 u40 40),(R Z5733 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3335,(R Z6928 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),Z4584,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R (R Z5366 u86 86) u106 106),Z1901,Z1901⟩,⟨Z2766,(R Z5845 u106 106),Z2766,Z2766⟩,⟨Z3581,(R Z7055 u83 83),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7120,(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z4668 u106 106),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1944,(R Z5392 u86 86),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z264,Z3810,Z7443,Z264⟩,⟨(R Z1287 u81 81),Z4845,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2147,Z5530,Z2147,Z2147⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,Z4136,(R Z7684 u92 92),Z478⟩,⟨Z1503,Z5103,Z1503,Z1503⟩,⟨Z2343,Z5655,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z6830 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,Z4428,(R (R Z7780 u40 40) u104 104),Z704⟩,⟨Z1796,Z5184,Z1796,Z1796⟩,⟨(R u113 Z2534 113),Z5759,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z6980 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3670,(R (R Z7154 u40 40) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4757,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),Z5422,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6272 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u86 86),Z3843,(R (R (R Z7571 u40 40) u92 92) u104 104),(R Z299 u86 86)⟩,⟨Z1321,Z4864,Z1321,Z1321⟩,⟨Z2218,Z5549,Z2218,Z2218⟩,⟨Z3100,Z6656,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),Z4176,Z7706,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2370,(R Z5690 u106 106),Z2370,Z2370⟩,⟨(R u127 Z3261 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z721,Z4496,(R (R Z7823 u40 40) u104 104),Z721⟩,⟨Z1820,(R Z5330 u86 86),Z1820,Z1820⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5786,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3500,Z6997,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3721,(R (R (R Z7325 u40 40) u83 83) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1158 88),(R Z4796 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R Z5457 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z3882,Z7622,Z349⟩,⟨(R (R Z1389 u83 83) u92 92),Z4892,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2247,Z5573,Z2247,Z2247⟩,⟨(R u127 Z3162 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z4288 u86 86) u106 106),(R Z7731 u116 116),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u88 Z1647 88),Z5143,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5717,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z6891,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4544,(R Z7846 u116 116),(R u79 Z746 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5350 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2719 49),Z5823,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,Z7023,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R (R (R Z7370 u40 40) u83 83) u104 104),(R u65 Z233 65)⟩,⟨Z1236,Z4818,Z1236,Z1236⟩,⟨Z2128,Z5504,Z2128,Z2128⟩,⟨(R u126 Z2998 126),Z6530,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z429,Z4008,(R Z7652 u92 92),Z429⟩,⟨Z1470,(R Z5083 u86 86),Z1470,Z1470⟩,⟨(R u76 Z2287 76),Z5608,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3219 126),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,Z7754,(R u79 Z659 79)⟩,⟨Z1735,Z5162,Z1735,Z1735⟩,⟨(R Z2502 u104 104),Z5738,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3353,Z6936,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z767 15),Z4604,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z5370 u86 86),Z1912,Z1912⟩,⟨Z2776,Z5853,Z2776,Z2776⟩,⟨Z3589,(R Z7067 u83 83),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7129,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4688,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,(R (R Z5399 u86 86) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z6032,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3816,(R (R Z7454 u40 40) u104 104),Z275⟩,⟨Z1292,Z4850,Z1292,Z1292⟩,⟨Z2151,(R Z5535 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3062 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,Z4147,Z7688,Z484⟩,⟨Z1511,Z5107,Z1511,Z1511⟩,⟨Z2348,Z5659,Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4436,(R (R Z7797 u40 40) u104 104),Z708⟩,⟨Z1800,Z5190,Z1800,Z1800⟩,⟨Z2541,Z5766,Z2541,Z2541⟩,⟨Z3451,(R (R Z6985 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3682,Z7158,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,Z4764,Z1084,Z1084⟩,⟨Z1977,Z5427,Z1977,Z1977⟩,⟨Z2912,Z6311,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7583,(R u15 Z308 15)⟩,⟨(R u82 Z1331 82),Z4870,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2229,Z5555,Z2229,Z2229⟩,⟨(R Z3120 u92 92),Z6700,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4257 u86 86),(R (R Z7714 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5129,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2376,Z5700,Z2376,Z2376⟩,⟨(R u63 Z3270 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4513,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z727 15)⟩,⟨Z1828,(R Z5334 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R Z5797 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R (R Z7002 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3729,(R (R Z7341 u83 83) u92 92),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4802,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2089,(R Z5466 u106 106),Z2089,Z2089⟩,⟨Z2965,(R Z6450 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3902,(R Z7638 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,Z4899,Z1398,Z1398⟩,⟨Z2254,Z5582,Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4304 u86 86),Z7736,(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5721,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z6898 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z4560,(R Z7852 u116 116),(R u79 Z750 79)⟩,⟨Z1873,(R Z5355 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2733 113),Z5832,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z7029,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z244,Z3763,(R (R (R Z7382 u40 40) u83 83) u104 104),Z244⟩,⟨Z1260,Z4823,Z1260,Z1260⟩,⟨(R Z2134 u106 106),Z5512,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3009 126),(R (R Z6543 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u106 106),(R Z7663 u92 92),(R u65 Z441 65)⟩,⟨Z1479,Z5088,Z1479,Z1479⟩,⟨Z2300,Z5615,Z2300,Z2300⟩,⟨(R u126 Z3223 126),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z688,Z4372,Z7759,Z688⟩,⟨Z1751,Z5168,Z1751,Z1751⟩,⟨(R u49 Z2510 49),Z5743,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),(R Z4624 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1922,(R Z5376 u86 86),Z1922,Z1922⟩,⟨(R u126 Z2787 126),Z5864,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3596,Z7097,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38221 ok38221)
