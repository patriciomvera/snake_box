import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s18794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265050841116) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 1062957271447494724) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610195) (lf 9003056050843736145988) (lf 64327403610195) (lf 64327403610195)) (lf 3326217)) (node (node (lf 2885787659) (lf 12885426220) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834773) (lf 8707709954294892953608) (lf 33538661834773) (lf 33538661834773)) (lf 51133398278219) (lf 3178841)) (node (node (lf 1220629) (lf 1080980466318344244) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 7305739396888977145876) (lf 35738221977645) (lf 35738221977645)) (lf 1892455) (lf 9150341744470226436112)) (node (node (lf 270359) (lf 8855401038958056620110) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 8707709972986590625834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 112434676557187077582389332) (lf 360472))) (node (node (node (lf 1089541) (lf 92362466754600) (lf 1089541) (lf 1089541)) (node (lf 7315234859) (lf 118753631895640) (lf 7315234859) (lf 7315234859)) (lf 64327135043605) (lf 3309863)) (node (node (lf 9887652997286160605188) (lf 1080980466318344236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 828762948696850582) (lf 8707908112678497615880) (lf 828762948696850582) (lf 828762948696850582)) (lf 12839366271999406669852) (lf 3260771)) (node (node (lf 12282159251) (lf 138550948364346) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730652) (lf 7748515297854340235284) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136904835899561) (lf 95667175669776)) (node (node (lf 4362346525) (lf 8855446081551400173658) (lf 4362346525) (lf 4362346525)) (node (lf 129756332327052) (lf 9002857885863061717048) (lf 129756332327052) (lf 129756332327052)) (lf 13872496543863466033208) (lf 426008))) (node (node (node (lf 1613957) (lf 131952670539816) (lf 1613957) (lf 1613957)) (node (lf 4362461229) (lf 8559919828922833928200) (lf 4362461229) (lf 4362461229)) (lf 119311441748119) (lf 3375425)) (node (node (lf 1187857) (lf 105564793733166) (lf 1187857) (lf 1187857)) (node (lf 66524279119897) (lf 8707628891700623392780) (lf 66524279119897) (lf 66524279119897)) (lf 827427) (lf 3424633)) (node (node (lf 6107144219) (lf 9150666030031676768320) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1098959680724238356) (lf 680003) (lf 680003)) (lf 110016824881924623630630956) (lf 9150404794865009737744)) (node (node (lf 1867944) (lf 891789698409218060) (lf 1867944) (lf 1867944)) (node (lf 1513262256791076880) (lf 7674728343549600366652) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 14020088513050675347516) (lf 15033171992))) (node (node (node (lf 7305658333200028598407) (lf 116553870114860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583637521) (lf 747672311108517896) (lf 7583637521) (lf 7583637521)) (lf 66526426865689) (lf 3293511)) (node (node (lf 936836693155217544) (lf 1116992771199516724) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399583387) (lf 8707745985290935238668) (lf 103916399583387) (lf 103916399583387)) (lf 7315726437) (lf 819734300642705424)) (node (node (lf 85835946946058649289785356) (lf 136353804124246) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 8560199068592405823526) (lf 127008023109831) (lf 127008023109831)) (lf 132507057856721) (lf 9150539902853831098384)) (node (node (lf 1384489) (lf 1098959680724262932) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 9002983988851651575868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2040049) (lf 85765396987932)))) (node (node (node (node (lf 548869) (lf 7822284264148849655836) (lf 548869) (lf 548869)) (node (lf 32438747504683) (lf 1062958370959122502) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 972892974407680082) (lf 51132995624981) (lf 51132995624981)) (lf 3326221)) (node (node (lf 10403029131) (lf 1116998268757737516) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 9002893888271801679880) (lf 64325524332597) (lf 64325524332597)) (lf 120410617757850) (lf 3178845)) (node (node (lf 46732801187861) (lf 8855301946572114755638) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311917) (lf 7969822183543728963604) (lf 68723839311917) (lf 68723839311917)) (lf 15638257863) (lf 864770297587662864)) (node (node (lf 778263) (lf 9298167932724164952142) (lf 778263) (lf 778263)) (node (lf 15906463941) (lf 9002983978956046925866) (lf 15906463941) (lf 15906463941)) (lf 9298276040563618513108) (lf 136347495268376))) (node (node (node (lf 1409392645) (lf 954855485616783400) (lf 1409392645) (lf 1409392645)) (node (lf 7315365933) (lf 127550328922204) (lf 7315365933) (lf 7315365933)) (lf 134704470319301) (lf 3211569)) (node (node (lf 86321394720901) (lf 1117015860944044076) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617260679318) (lf 6936642381429482881036) (lf 100617260679318) (lf 100617260679318)) (lf 778327) (lf 3309929)) (node (node (lf 14429905047) (lf 119859653066816) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 9002902902068126203924) (lf 516155) (lf 516155)) (lf 1117020816129425576) (lf 9150368766067990708240)) (node (node (lf 6509830169) (lf 630578720997998600) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 7969903268128231079992) (lf 114912858300615) (lf 114912858300615)) (lf 136905641238745) (lf 864791188308672536))) (node (node (node (lf 2617319431) (lf 819750793317302316) (lf 2617319431) (lf 2617319431)) (node (lf 7583686697) (lf 6936642379230459625480) (lf 7583686697) (lf 7583686697)) (lf 118761685926038) (lf 3522881)) (node (node (lf 5435957257) (lf 123156980039726) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297257) (lf 7969822179145682452492) (lf 136901614297257) (lf 136901614297257)) (lf 942147) (lf 3187075)) (node (node (lf 14698127515) (lf 123159127523406) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 6936741474914936373286) (lf 1728707) (lf 1728707)) (lf 13429788193594314358828) (lf 7822284257551779889168)) (node (node (lf 1368103) (lf 76972190040076) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 8707746011679214305340) (lf 15101206735) (lf 15101206735)) (lf 16980549869) (lf 963883575726948376))) (node (node (node (lf 9740061023700435124228) (lf 864791188308672556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11216124835160998084624) (lf 6789167505832317108232) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 12691900407449987498008) (lf 3244363)) (node (node (lf 5570453523) (lf 12885426228) (lf 5570453523) (lf 5570453523)) (node (lf 103366643761306) (lf 8707908114877520871436) (lf 103366643761306) (lf 103366643761306)) (lf 7315693637) (lf 1080943082922508304)) (node (node (lf 85837127663781805736230924) (lf 138553095848026) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 8560262118987189125158) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1990771) (lf 9150666003643397701648)) (node (node (lf 31338833174537) (lf 972870984376451114) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211795902611) (lf 9003074060844199149628) (lf 118211795902611) (lf 118211795902611)) (lf 1974465) (lf 1008892084880769052)))) (node (node (node (node (lf 1106053) (lf 113260167282716) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 111057050501194) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 9003056058540317540434) (lf 51133264076869) (lf 51133264076869)) (lf 3490073)) (node (node (lf 11476885643) (lf 14362001452) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 8560235080896750436360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 68725987057755) (lf 3318163)) (node (node (lf 85771907383428) (lf 8855401025763917086774) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570810909) (lf 9002839851673342902292) (lf 68723570810909) (lf 68723570810909)) (lf 66528037642281) (lf 1008885487811002384)) (node (node (lf 1319055) (lf 8265123246295321624660) (lf 1319055) (lf 1319055)) (node (lf 14027366541) (lf 7231970451485188653106) (lf 14027366541) (lf 14027366541)) (lf 1135043461982748884) (lf 837765192095219736))) (node (node (node (lf 10000343173) (lf 1134999473395957800) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1099005860212703327) (lf 3154468903) (lf 3154468903)) (lf 1098997070630109380) (lf 3375413)) (node (node (lf 702640716170477700) (lf 1135043453861691436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136309) (lf 6272640659568023879692) (lf 66524279136309) (lf 66524279136309)) (lf 106389051217826615441096736) (lf 3260781)) (node (node (lf 48932092846101) (lf 138551351017536) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 9002947938064399990804) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7315742795) (lf 9664102416)) (node (node (lf 15100813469) (lf 972852292678778888) (lf 15100813469) (lf 15100813469)) (node (lf 114363102445710) (lf 7969939296925250109496) (lf 114363102445710) (lf 114363102445710)) (lf 136904835801273) (lf 12885426200))) (node (node (node (lf 10134560903) (lf 1008901980485435436) (lf 10134560903) (lf 10134560903)) (node (lf 4362444841) (lf 6272640657369000624136) (lf 4362444841) (lf 4362444841)) (lf 53332287348821) (lf 3227973)) (node (node (lf 114908697043081) (lf 8855419035764380090414) (lf 114908697043081) (lf 114908697043081)) (node (lf 136351858475176) (lf 9002839847275296391180) (lf 136351858475176) (lf 136351858475176)) (lf 1925349) (lf 3416479)) (node (node (lf 14698111115) (lf 117661971955796) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 7969822193439333613606) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1135039063399416036) (lf 113259361976336)) (node (node (lf 100617059377319) (lf 882786897200971796) (lf 100617059377319) (lf 100617059377319)) (node (lf 16175079633) (lf 7969930291925018607676) (lf 16175079633) (lf 16175079633)) (lf 1007735) (lf 1008923970718318616))) (node (node (node (lf 92918464454791) (lf 1080963973643681836) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816619585683) (lf 8560090965708674318344) (lf 102816619585683) (lf 102816619585683)) (lf 136904298930389) (lf 3244369)) (node (node (lf 12013707411) (lf 14227767348) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026797) (lf 9002758786880050085908) (lf 35738222026797) (lf 35738222026797)) (lf 15638241477) (lf 85771570872336)) (node (node (lf 103914654638221) (lf 136355548954736) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175256455500754599946) (lf 9003056034351061729318) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16443662547) (lf 1080949679992307736)) (node (node (lf 7046766601) (lf 1098979471933562936) (lf 7046766601) (lf 7046766601)) (node (lf 120410953375891) (lf 945863680062013508) (lf 120410953375891) (lf 120410953375891)) (lf 3219847) (lf 8855220867485170778140)))) (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (node (lf 128654538793098) (lf 115455097012306) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327403610133) (lf 9003056061838852423768) (lf 64327403610133) (lf 64327403610133)) (lf 3408159)) (node (node (lf 9887580933094851559428) (lf 16643981356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 8707836055084459556872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332555767837) (lf 3514795)) (node (node (lf 116558702747780) (lf 105565599039546) (lf 116558702747780) (lf 116558702747780)) (node (lf 139100906021021) (lf 846758099980615700) (lf 139100906021021) (lf 139100906021021)) (lf 13282196226605860044840) (lf 783705503489703952)) (node (node (lf 87971266216078) (lf 8265123247394833252438) (lf 87971266216078) (lf 87971266216078)) (node (lf 114362766885004) (lf 7969840217733447778360) (lf 114362766885004) (lf 114362766885004)) (lf 66528306077785) (lf 1116988373152940056))) (node (node (node (lf 1155205) (lf 11274715176) (lf 1155205) (lf 1155205)) (node (lf 11745443982) (lf 6272523563778688778248) (lf 11745443982) (lf 11745443982)) (lf 1098997070629994644) (lf 3506487)) (node (node (lf 13892722831) (lf 100067235512366) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542169) (lf 6789167508031340363788) (lf 35737953542169) (lf 35737953542169)) (lf 15101272273) (lf 3277173)) (node (node (lf 84628054252196339615170568) (lf 9150539929242110165056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115490054304) (lf 972858889547218964) (lf 106115490054304) (lf 106115490054304)) (lf 15772246187) (lf 1134986279256490000)) (node (node (lf 352291) (lf 1098953083654496264) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 8707836081472738623544) (lf 53331750412305) (lf 53331750412305)) (lf 2072701) (lf 13825064984))) (node (node (node (lf 13355835527) (lf 100059182432300) (lf 13355835527) (lf 13355835527)) (node (lf 7583834157) (lf 7231871349203642138632) (lf 7583834157) (lf 7583834157)) (lf 53332287348761) (lf 3162439)) (node (node (lf 7674566190327676371080) (lf 864791188308672564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 94905178124558541550665754) (lf 7674692288364302270476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990887) (lf 702640708586242064)) (node (node (lf 33537050976269) (lf 136353669906516) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 846767995585265702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584194665) (lf 136349106503696)) (node (node (lf 127005875314855) (lf 81370236551188) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 945859282015502396) (lf 1728595) (lf 1728595)) (lf 2072825) (lf 1080987063388209176))) (node (node (node (lf 92368171745412) (lf 12482723884) (lf 92368171745412) (lf 92368171745412)) (node (lf 133053122240658) (lf 8707691939896383438856) (lf 133053122240658) (lf 133053122240658)) (lf 136354006221012) (lf 3162451)) (node (node (lf 12013756563) (lf 16643981364) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 8560054943508725055508) (lf 33539064504349) (lf 33539064504349)) (lf 1941733) (lf 6420223621556246741008)) (node (node (lf 846764701413228692) (lf 8265096221399022469198) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14698537163) (lf 9002839863767970807850) (lf 14698537163) (lf 14698537163)) (lf 68727597867093) (lf 95660598984728)) (node (node (lf 101716168335497) (lf 945863680263340100) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 9002983993249698086980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3178761) (lf 1080949679992504348))))) (node (node (node (node (node (lf 90117) (lf 9150422815860589019164) (lf 90117) (lf 90117)) (node (lf 15637749897) (lf 1098986069003329604) (lf 15637749897) (lf 15637749897)) (node (lf 48933972369429) (lf 8560262142076933308496) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 5033271307) (lf 954868679756480556) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299827) (lf 7748515291257270468616) (lf 64325524299827) (lf 64325524299827)) (lf 67626206978123) (lf 3211609)) (node (node (lf 29139004497941) (lf 1008926169741606964) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738221977629) (lf 7453313349478921994260) (lf 35738221977629) (lf 35738221977629)) (lf 7047274567) (lf 783705503087034384)) (node (node (lf 778273) (lf 9150548944137946316878) (lf 778273) (lf 778273)) (node (lf 14027415749) (lf 9002857878166480322602) (lf 14027415749) (lf 14027415749)) (lf 112434676543674628493180980) (lf 116553870049304))) (node (node (node (lf 872488965) (lf 819747494782402600) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 1044953867785855064) (lf 59927477723179) (lf 59927477723179)) (lf 119311307530437) (lf 3326247)) (node (node (lf 86321394720907) (lf 1117009263874179116) (lf 86321394720907) (lf 86321394720907)) (node (lf 101167352135846) (lf 9003056017858387312648) (lf 101167352135846) (lf 101167352135846)) (lf 12839492372788973043740) (lf 3178857)) (node (node (lf 14429642899) (lf 8043744288718243676218) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 7969876226739257507860) (lf 138551150198940) (lf 138551150198940)) (lf 136905372803241) (lf 8043564121643404345360)) (node (node (lf 6509830173) (lf 9150666044325327929434) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 7969876246530466807864) (lf 1695823) (lf 1695823)) (lf 13872496543862660726840) (lf 116553870114840))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (node (lf 3154485265) (lf 8707493781512778776584) (lf 3154485265) (lf 3154485265)) (lf 119311441649815) (lf 3408193)) (node (node (lf 1140957193) (lf 8265006131814288850990) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023577) (lf 6936804511016068513804) (lf 66524816023577) (lf 66524816023577)) (lf 876647) (lf 3449251)) (node (node (lf 10537361555) (lf 116562057658446) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 8707908119275567382548) (lf 1614019) (lf 1614019)) (lf 13429734148749317144620) (lf 102264245534736)) (node (node (lf 15302197380) (lf 909804096918732812) (lf 15302197380) (lf 15302197380)) (node (lf 1513271052884099088) (lf 7969876248729490063420) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 14020088513050675216444) (lf 16107044888))) (node (node (node (lf 1122313) (lf 123151745187884) (lf 1122313) (lf 1122313)) (node (lf 7583834129) (lf 8560036922513145774088) (lf 7583834129) (lf 7583834129)) (lf 66526963769369) (lf 3342663)) (node (node (lf 1204243) (lf 12482723892) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 7969930265536739541004) (lf 846779546229620890) (lf 846779546229620890)) (lf 7852597349) (lf 864770297587499024)) (node (node (lf 85837127537679366701088780) (lf 123159932829786) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575865442498) (lf 8707800042780114944038) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175177937) (lf 9298113855443775946768)) (node (node (lf 3825541159) (lf 846767993639108646) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020456222074355730) (lf 1098981670956793916) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2040033) (lf 864776894657429532)))) (node (node (node (node (lf 90119) (lf 8855301932278463594524) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 1098987168514957382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 9002984000946279481426) (lf 64327135158341) (lf 64327135158341)) (lf 3391763)) (node (node (lf 11476770955) (lf 1135012667535654956) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 7969930263337716285448) (lf 64325255864341) (lf 64325255864341)) (lf 14698561690) (lf 3195229)) (node (node (lf 83418980840616371454885892) (lf 9150449851752004452406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311901) (lf 828743701471100948) (lf 68723839311901) (lf 68723839311901)) (lf 15638257831) (lf 9664036880)) (node (node (lf 86441664369572614215221262) (lf 9150666037728258162766) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 8707908131370195288106) (lf 13624713357) (lf 13624713357)) (lf 1135043461982863588) (lf 138546786959384))) (node (node (node (lf 4630618117) (lf 1008898681950535720) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 129749620613212) (lf 7315234829) (lf 7315234829)) (lf 117112149942421) (lf 3244337)) (node (node (lf 9731940485) (lf 1135030259721961516) (lf 9731940485) (lf 9731940485)) (node (lf 1515577) (lf 7969660049559096819724) (lf 1515577) (lf 1515577)) (lf 778319) (lf 3178861)) (node (node (lf 963870385950048390) (lf 123158187999296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 9002920916466635718676) (lf 516151) (lf 516151)) (lf 1117024664621465768) (lf 9297942718657935556624)) (node (node (lf 6510092321) (lf 666607518017028104) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 7969930289725995352120) (lf 113813078204559) (lf 113813078204559)) (lf 136905641107641) (lf 1080963973643681816))) (node (node (node (lf 4764803079) (lf 864786790262095916) (lf 4764803079) (lf 4764803079)) (node (lf 4362461201) (lf 8559955857719852957704) (lf 4362461201) (lf 4362461201)) (lf 118761685827734) (lf 3547567)) (node (node (lf 79724190736521) (lf 131953073193006) (lf 79724190736521) (lf 79724190736521)) (node (lf 136902151184553) (lf 828739303424589836) (lf 136902151184553) (lf 136902151184553)) (lf 942115) (lf 3219847)) (node (node (lf 12550627475) (lf 131955220676686) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8560054953404329705510) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 8265006115321614434320)) (node (node (lf 88859811084653856798556166) (lf 1044912086343999500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948559) (lf 9002893916859104002108) (lf 16174948559) (lf 16174948559)) (lf 16980549821) (lf 1080977167783411736))) (node (node (node (lf 9740061028098481635332) (lf 12214255660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 6936741458422261956616) (lf 1466419) (lf 1466419)) (lf 123709622509781) (lf 3260747)) (node (node (lf 82814444134824463330082835) (lf 954868679756480564) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816283967642) (lf 6789149498030877360148) (lf 102816283967642) (lf 102816283967642)) (lf 7852564549) (lf 1116971880478343184)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 9002983976757023670310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679251) (lf 9298239956233342550032)) (node (node (lf 57727112241161) (lf 93464864456746) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 8560226106682844512324) (lf 133605361361107) (lf 133605361361107)) (lf 1843393) (lf 1116978477548273692)))) (node (node (node (node (lf 1138821) (lf 119857237147676) (lf 1138821) (lf 1138821)) (node (lf 129204361715851) (lf 1062960569982378058) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672078421) (lf 1044953867785830488) (lf 64327672078421) (lf 64327672078421)) (lf 3391773)) (node (node (lf 13624500363) (lf 14630469676) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9002956938666584981512) (lf 1499191) (lf 1499191)) (lf 53332555816989) (lf 3408225)) (node (node (lf 116558702747794) (lf 8855419040162426601526) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570745373) (lf 7231970434992514236436) (lf 68723570745373) (lf 68723570745373)) (lf 108807751488355205487820840) (lf 1080943082922672144)) (node (node (lf 1269911) (lf 9150593983432754987092) (lf 1269911) (lf 1269911)) (node (lf 15906513037) (lf 846774592655032370) (lf 15906513037) (lf 15906513037)) (lf 8121147447) (lf 864786790262095896))) (node (node (node (lf 1122437) (lf 7084333443002902364200) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 1099008059235991647) (lf 96218744414351) (lf 96218744414351)) (lf 972894631594852500) (lf 3424565)) (node (node (lf 9731956875) (lf 11677368366) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 6936723446222775697420) (lf 35737953558553) (lf 35737953558553)) (lf 12986944728738600517664) (lf 3309933)) (node (node (lf 31338296188937) (lf 7896134310629814681664) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115557171361) (lf 7969939277134040809492) (lf 106115557171361) (lf 106115557171361)) (lf 7315742763) (lf 954842291477315600)) (node (node (lf 12953329809) (lf 74773166784520) (lf 12953329809) (lf 12953329809)) (node (lf 113813011087502) (lf 945857082992246840) (lf 113813011087502) (lf 113813011087502)) (lf 1121530463204868280) (lf 954868679756480536))) (node (node (node (lf 11208302727) (lf 1080959575597105196) (lf 11208302727) (lf 11208302727)) (node (lf 3020234769) (lf 6567788562548890320904) (lf 3020234769) (lf 3020234769)) (lf 66526426882133) (lf 3260741)) (node (node (lf 114909770817677) (lf 8855446057362144362542) (lf 114909770817677) (lf 114909770817677)) (node (lf 136352328261800) (lf 7231970430594467725324) (lf 136352328261800) (lf 136352328261800)) (lf 1990885) (lf 3539325)) (node (node (lf 14698373275) (lf 119860995244116) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 8560118003799113007142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974385) (lf 116557896908816)) (node (node (lf 96218610196615) (lf 909808494965243924) (lf 96218610196615) (lf 96218610196615)) (node (lf 15101206673) (lf 8560226102284798001212) (lf 15101206673) (lf 15101206673)) (lf 1007711) (lf 1117010363385823256))) (node (node (node (lf 92918464454789) (lf 1116992771199516716) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213631667) (lf 6936804508817045258248) (lf 133603213631667) (lf 133603213631667)) (lf 1117015867454570708) (lf 3260753)) (node (node (lf 14161191059) (lf 14630469684) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 6789167512429386874900) (lf 35738222026781) (lf 35738222026781)) (lf 1908965) (lf 7822122127965194256400)) (node (node (lf 103914386137229) (lf 138554572243056) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 6936804527508742930474) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16443662515) (lf 92361929850904)) (node (node (lf 12416524455) (lf 936852082962071612) (lf 12416524455) (lf 12416524455)) (node (lf 8043744303020015894674) (lf 8560235113882099269700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3252619) (lf 837755296490618908)))) (node (node (node (node (lf 1204359) (lf 8855392004271011168284) (lf 1204359) (lf 1204359)) (node (lf 128655344099466) (lf 1044950569250971730) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672045637) (lf 9003074076237361938520) (lf 64327672045637) (lf 64327672045637)) (lf 3490079)) (node (node (lf 9887652990688889487364) (lf 16912449580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 9002983960264349253640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68725987057693) (lf 3539297)) (node (node (lf 3691192343) (lf 7822284280641524072506) (lf 3691192343) (lf 3691192343)) (node (lf 105565801365660) (lf 8560136008302017871892) (lf 105565801365660) (lf 105565801365660)) (lf 13282196226605860028456) (lf 6715398548333900709904)) (node (node (lf 1318945) (lf 9150566962934502342742) (lf 1318945) (lf 1318945)) (node (lf 1062963874826322060) (lf 846777891189915704) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 66528306077753) (lf 1135002771930857496))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (node (lf 11745411214) (lf 6789032397843495747592) (lf 11745411214) (lf 11745411214)) (lf 1761367) (lf 3359035)) (node (node (lf 11745222795) (lf 8855256906177794457646) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 6936741460621285212172) (lf 66524816023605) (lf 66524816023605)) (lf 123709555343520) (lf 3309941)) (node (node (lf 84628054252200188107210760) (lf 8043744292016778559552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 8560262109091584475156) (lf 565315) (lf 565315)) (lf 1941613) (lf 7084369458605781860368)) (node (node (lf 417827) (lf 666609717040283660) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 9002983986652628320312) (lf 62127843434513) (lf 62127843434513)) (lf 68727329366109) (lf 14227767320))) (node (node (node (lf 11208417415) (lf 102258474123308) (lf 11208417415) (lf 11208417415)) (node (lf 7583670289) (lf 7453232278088559411208) (lf 7583670289) (lf 7583670289)) (lf 66526426882073) (lf 3211591)) (node (node (lf 936828446616682632) (lf 12214255668) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550600218) (lf 8560136003903971360780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1990891) (lf 79167790186512)) (node (node (lf 51129237020685) (lf 138552693194836) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 8560136018197622521894) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584194641) (lf 138548129792016)) (node (node (lf 1035923583082487942) (lf 1044916484390510612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102158438020456222141603906) (lf 972880879779774524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2072817) (lf 1117015860944044056))) (node (node (node (lf 92368641532038) (lf 954865381221548076) (lf 92368641532038) (lf 92368641532038)) (node (lf 133053390676114) (lf 7231970428395444469768) (lf 133053390676114) (lf 133053390676114)) (lf 136354476007638) (lf 3195219)) (node (node (lf 14161240211) (lf 16912449588) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 9002776801278559600660) (lf 68723570860085) (lf 68723570860085)) (lf 16443547845) (lf 7084306408210998558736)) (node (node (lf 846764701413228684) (lf 9150539936938691559502) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15772278987) (lf 7231970447087142141994) (lf 15772278987) (lf 15772278987)) (lf 68727597867061) (lf 3490021400)) (node (node (lf 128105521160359) (lf 972885278027612228) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 1044942872669552708) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 1134992876326256668))))) (node (node (node (node (node (lf 155653) (lf 9297996768450533867548) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 909835982755938374) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 8707836094666878156880) (lf 51132995625029) (lf 51132995625029)) (lf 3195149)) (node (node (lf 5033517067) (lf 1008911876090232876) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 882780299929878536) (lf 64324987412501) (lf 64324987412501)) (lf 51133398212635) (lf 3227993)) (node (node (lf 46731190542357) (lf 1135039055815114804) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311925) (lf 7674674278363839266836) (lf 68723839311925) (lf 68723839311925)) (lf 7047274535) (lf 79168327221264)) (node (node (lf 221207) (lf 9298122896727891165262) (lf 221207) (lf 221207)) (node (lf 15906513099) (lf 8707746001783609655338) (lf 15906513099) (lf 15906513099)) (lf 136905641320661) (lf 123151745122328))) (node (node (node (lf 1409359877) (lf 864783491727196200) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1062968266563772504) (lf 59926403964941) (lf 59926403964941)) (lf 134704738771155) (lf 3162411)) (node (node (lf 9731940491) (lf 1135023662652096556) (lf 9731940491) (lf 9731940491)) (node (lf 101167352135830) (lf 6272559594774731063308) (lf 101167352135830) (lf 101167352135830)) (lf 794719) (lf 3211625)) (node (node (lf 12282159239) (lf 113262583201856) (lf 12282159239) (lf 12282159239)) (node (lf 138551351550108) (lf 882786896999645204) (lf 138551351550108) (lf 138551351550108)) (lf 1117024664621465828) (lf 8264925050528321617936)) (node (node (lf 2214797329) (lf 9150666047623862812768) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 7969885253729721565240) (lf 44535523139655) (lf 44535523139655)) (lf 13872496542763149099064) (lf 131948911951896))) (node (node (node (lf 1006706695) (lf 9150666016837537234984) (lf 1006706695) (lf 1006706695)) (node (lf 7583686701) (lf 6124985639985762959368) (lf 7583686701) (lf 7583686701)) (lf 118211661586583) (lf 3440961)) (node (node (lf 44531361882121) (lf 8855301942174068244526) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279021593) (lf 7231952416195958210572) (lf 66524279021593) (lf 66524279021593)) (lf 942183) (lf 3506553)) (node (node (lf 10537361547) (lf 117661569302606) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 9003056024455457079316) (lf 1630403) (lf 1630403)) (lf 13429788193594314407980) (lf 8855274904083629555728)) (node (node (lf 15302197380) (lf 945832893937762316) (lf 15302197380) (lf 15302197380)) (node (lf 12396716473473078771728) (lf 882808887232200764) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 14020088513050138345532) (lf 16643981336))) (node (node (node (lf 22541666230281) (lf 131948911951916) (lf 22541666230281) (lf 22541666230281)) (node (lf 11216124825265393434640) (lf 8707610875103090622472) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 12691900407449987498068) (lf 3162443)) (node (node (lf 3422724115) (lf 954865381221548084) (lf 3422724115) (lf 3422724115)) (node (lf 103366643826858) (lf 8707836057283482812428) (lf 103366643826858) (lf 103366643826858)) (lf 7047258181) (lf 9663873040)) (node (node (lf 85837127663781805736280084) (lf 131956025983066) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 8560235097389424853030) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175145169) (lf 9150566924451595370512)) (node (node (lf 2751782921) (lf 1098969576328912934) (lf 2751782921) (lf 2751782921)) (node (lf 120410953392339) (lf 8707908141265799938108) (lf 120410953392339) (lf 120410953392339)) (lf 2040001) (lf 10469343260)))) (node (node (node (node (lf 155659) (lf 9150449837458353291292) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 945866978798223434) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 1044950569250947154) (lf 46734814781461) (lf 46734814781461)) (lf 3326229)) (node (node (lf 13624254603) (lf 13825065004) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 8707800026287440527368) (lf 64325524299797) (lf 64325524299797)) (lf 14698496154) (lf 3244381)) (node (node (lf 117108525670547) (lf 131953610063926) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661785629) (lf 8560117993903508357140) (lf 33538661785629) (lf 33538661785629)) (lf 15503777959) (lf 954842291477250064)) (node (node (lf 1319067) (lf 9298276019115222040654) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 9003074050948594499626) (lf 15906463885) (lf 15906463885)) (lf 1135043461982863572) (lf 95661001654296))) (node (node (node (lf 4630683653) (lf 1080956277062205480) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 134148203995228) (lf 59927477723149) (lf 59927477723149)) (lf 134704738771141) (lf 3326257)) (node (node (lf 10537279629) (lf 1117024657037197356) (lf 10537279629) (lf 10537279629)) (node (lf 35737953558581) (lf 8559955859918876213260) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3195245)) (node (node (lf 31337759285257) (lf 131954281152576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 8560226080294565445652) (lf 1581121) (lf 1581121)) (lf 1117024664621449384) (lf 819734300642934800)) (node (node (lf 10805813393) (lf 882780300131205128) (lf 10805813393) (lf 10805813393)) (node (lf 114363102478534) (lf 8560226100085774745656) (lf 114363102478534) (lf 114363102478534)) (lf 16712016089) (lf 1116992771199516696))) (node (node (node (lf 4765048839) (lf 11677319212) (lf 4765048839) (lf 4765048839)) (node (lf 7583834159) (lf 8707529810309797806088) (lf 7583834159) (lf 7583834159)) (lf 118211594469526) (lf 3178821)) (node (node (lf 114908697059469) (lf 136351119769646) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565532897448) (lf 8560117989505461846028) (lf 105565532897448) (lf 105565532897448)) (lf 106994141370981130044981282) (lf 3375485)) (node (node (lf 14698111123) (lf 136353267253326) (lf 14698111123) (lf 14698111123)) (node (lf 1459221260487139394) (lf 8707628905994274553894) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16980517101) (lf 8855301925681393827856)) (node (node (lf 88859811120682653817520134) (lf 1062926485121916940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448465) (lf 891816086486958140) (lf 14027448465) (lf 14027448465)) (lf 16980484285) (lf 1117009263874179096))) (node (node (node (lf 9740061028098951421958) (lf 954863182198259756) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32439284441139) (lf 8560054936911655288840) (lf 32439284441139) (lf 32439284441139)) (lf 136903762043093) (lf 3178833)) (node (node (lf 10134659219) (lf 1116998268757737524) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 6936723450620822208532) (lf 1548349) (lf 1548349)) (lf 15906709733) (lf 6420169578360718196752)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 1044926379995136038) (lf 1663051) (lf 1663051)) (lf 7852679219) (lf 9298275985030361579536)) (node (node (lf 3825541129) (lf 1062942977796333610) (lf 3825541129) (lf 3825541129)) (node (lf 120410819158163) (lf 8707800059272789360708) (lf 120410819158163) (lf 120410819158163)) (lf 3162371) (lf 1134992876326191132)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (node (lf 102266259726474) (lf 1098989367538212938) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327403610181) (lf 1098997064119582808) (lf 64327403610181) (lf 64327403610181)) (lf 3490077)) (node (node (lf 1155085) (lf 15033172012) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 972852292477452296) (lf 31339772796967) (lf 31339772796967)) (lf 68725718605853) (lf 3440993)) (node (node (lf 116558232961156) (lf 8855446061760190873654) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557187741) (lf 7674692292762348781588) (lf 106115557187741) (lf 106115557187741)) (lf 13282160193960349040680) (lf 1116971880478507024)) (node (node (lf 1269903) (lf 9150666041026793046100) (lf 1269903) (lf 1269903)) (node (lf 15906414733) (lf 7231970454783723536440) (lf 15906414733) (lf 15906414733)) (lf 7986896951) (lf 11677319192))) (node (node (node (lf 13221568645) (lf 95668786282536) (lf 13221568645) (lf 13221568645)) (node (lf 96218677297294) (lf 5460866824533992112136) (lf 96218677297294) (lf 96218677297294)) (lf 9002984002601856041108) (lf 3359031)) (node (node (lf 9731956871) (lf 1080959575597154350) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 8560036924712169029644) (lf 66524816023607) (lf 66524816023607)) (lf 12986944728738600452128) (lf 3342701)) (node (node (lf 48932092846089) (lf 8855365002464456196160) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559225) (lf 945837291782946836) (lf 12953559225) (lf 12953559225)) (lf 7181262891) (lf 981863889644191760)) (node (node (lf 15100813457) (lf 1044909887320743944) (lf 15100813457) (lf 15100813457)) (node (lf 1712209) (lf 972878680756518968) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 1080969471201902616))) (node (node (node (lf 13355786375) (lf 1116988373152940076) (lf 13355786375) (lf 13355786375)) (node (lf 7583670313) (lf 6789149491433807593480) (lf 7583670313) (lf 7583670313)) (lf 48934106603545) (lf 3293509)) (node (node (lf 114909770817673) (lf 9150666020136072118318) (lf 114909770817673) (lf 114909770817673)) (node (lf 1531963) (lf 7305757406889440149516) (lf 1531963) (lf 1531963)) (lf 1876163) (lf 3383707)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 7231970444888118886438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584211053) (lf 123154966773776)) (node (node (lf 127005338443943) (lf 945837291984273428) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948497) (lf 8707800054874742849596) (lf 16174948497) (lf 16174948497)) (lf 974943) (lf 1008926169741606936))) (node (node (node (lf 756683911430455428) (lf 1135007169977434156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266796662930) (lf 7969822176946659196936) (lf 102266796662930) (lf 102266796662930)) (lf 123159866687700) (lf 3293521)) (node (node (lf 12013723795) (lf 15033172020) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 6936741465019331723284) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 8855139796094808195088)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519691862294538) (lf 7969822195638356869162) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16309182643) (lf 783718697226534936)) (node (node (lf 11342766217) (lf 891820484734795844) (lf 11342766217) (lf 11342766217)) (node (lf 8929188018558074372242) (lf 9002956971651933814852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3285391) (lf 864776894657495068)))) (node (node (node (node (lf 1204363) (lf 8043744272225569259548) (lf 1204363) (lf 1204363)) (node (lf 4094009387) (lf 1062964968028889170) (lf 4094009387) (lf 4094009387)) (node (lf 51132995510293) (lf 1099005860212703324) (lf 51132995510293) (lf 51132995510293)) (lf 3162407)) (node (node (lf 9887652997286160605194) (lf 954876376337989676) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101717107957911) (lf 1044909887320719368) (lf 101717107957911) (lf 101717107957911)) (lf 68725718556701) (lf 3162467)) (node (node (lf 5838675991) (lf 9150449853951027707962) (lf 5838675991) (lf 5838675991)) (node (lf 138551351550138) (lf 8707709960891962720276) (lf 138551351550138) (lf 138551351550138)) (lf 132506789404841) (lf 6862972500923845558288)) (node (node (lf 2214830105) (lf 9298140915524447191126) (lf 2214830105) (lf 2214830105)) (node (lf 129756332376204) (lf 8560136028093227171896) (lf 129756332376204) (lf 129756332376204)) (lf 66528305946681) (lf 100059182432280))) (node (node (node (lf 1220741) (lf 8855301938875533361192) (lf 1220741) (lf 1220741)) (node (lf 96218677297294) (lf 6936606350433440595976) (lf 96218677297294) (lf 96218677297294)) (lf 48934106587207) (lf 3506491)) (node (node (lf 11745222791) (lf 102266258800686) (lf 11745222791) (lf 11745222791)) (node (lf 31339638497305) (lf 7231889365801174908940) (lf 31339638497305) (lf 31339638497305)) (lf 843877) (lf 3252619)) (node (node (lf 84628054252200188107194376) (lf 8855419045659984740416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 8707836061681529323540) (lf 581699) (lf 581699)) (lf 68727060930605) (lf 100065222246416)) (node (node (lf 15369314437) (lf 765688908842614796) (lf 15369314437) (lf 15369314437)) (node (lf 62128917192721) (lf 8707908139066776682552) (lf 62128917192721) (lf 62128917192721)) (lf 68727329366077) (lf 14362001432))) (node (node (node (lf 13355901063) (lf 105557411659820) (lf 13355901063) (lf 13355901063)) (node (lf 4362412049) (lf 7748380183268449107976) (lf 4362412049) (lf 4362412049)) (lf 66526963769429) (lf 3227975)) (node (node (lf 936836693155233932) (lf 954863182198259764) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 8707709956493916209164) (lf 103916399648939) (lf 103916399648939)) (lf 1089999768121016514) (lf 783705503086870544)) (node (node (lf 51131384569877) (lf 119861129461846) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 8707709970787567370278) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584161873) (lf 7896134284241535614992)) (node (node (lf 1035927981128999046) (lf 1062930883168428052) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102157552558725185994768402) (lf 8560262131081817030716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2072801) (lf 1117024657037197336))) (node (node (node (lf 92368641532036) (lf 1116994970222805036) (lf 92368641532036) (lf 92368641532036)) (node (lf 1089973376620322962) (lf 7674692286165279014920) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 136354476007636) (lf 3227987)) (node (node (lf 14161436819) (lf 1008919572671742004) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 6936804515414115024916) (lf 33539064438813) (lf 33539064438813)) (lf 2007269) (lf 92368640737296)) (node (node (lf 846763051944411276) (lf 8043744299713359953998) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14698504331) (lf 7305757423382114566186) (lf 14698504331) (lf 14698504331)) (lf 66528305913909) (lf 100059182366744)) (node (node (lf 128104447402121) (lf 107758515617860) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076883) (lf 1098986069003305028) (lf 51133264076883) (lf 51133264076883)) (lf 3227913) (lf 8855256896282189807644))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 1044936279962468488) (lf 108858027245638) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 8707908152260916215888) (lf 64327672045651) (lf 64327672045651)) (lf 3244301)) (node (node (lf 9597722763) (lf 1080969471201902636) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 8560172030501967134728) (lf 33538930286613) (lf 33538930286613)) (lf 14698561738) (lf 3277145)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221912093) (lf 7748461254658811691028) (lf 35738221912093) (lf 35738221912093)) (lf 6912794663) (lf 819734300642869264)) (node (node (lf 778267) (lf 8265123242996786741326) (lf 778267) (lf 778267)) (node (lf 14027415693) (lf 8707836073776157229098) (lf 14027415693) (lf 14027415693)) (lf 136905641205973) (lf 131948911886360))) (node (node (node (lf 4630585349) (lf 11274649640) (lf 4630585349) (lf 4630585349)) (node (lf 4094009357) (lf 1098997064119607384) (lf 4094009357) (lf 4094009357)) (lf 119311307530389) (lf 3195179)) (node (node (lf 10537246859) (lf 1080987063388209196) (lf 10537246859) (lf 10537246859)) (node (lf 101167352037526) (lf 6789068428839538032652) (lf 101167352037526) (lf 101167352037526)) (lf 778331) (lf 3228009)) (node (node (lf 14429642887) (lf 116561118134336) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 9002893894868871446548) (lf 532543) (lf 532543)) (lf 1080992019110461608) (lf 8855220860888101011472)) (node (node (lf 4362346521) (lf 9298276037806919712880) (lf 4362346521) (lf 4362346521)) (node (lf 43435743043599) (lf 8707755016679445807160) (lf 43435743043599) (lf 43435743043599)) (lf 16712114361) (lf 136347495333912))) (node (node (node (lf 1543577607) (lf 95661001654316) (lf 1543577607) (lf 1543577607)) (node (lf 3154452497) (lf 6789068426640514777096) (lf 3154452497) (lf 3154452497)) (lf 118761685926086) (lf 3506497)) (node (node (lf 5435957261) (lf 9150449847353957941294) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719529) (lf 7305739392490930634764) (lf 106115288719529) (lf 106115288719529)) (lf 942187) (lf 3539321)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 9003074038853966594068) (lf 1663171) (lf 1663171)) (lf 13429788191944845590572) (lf 105562780467216)) (node (node (lf 1867908) (lf 972854491702034444) (lf 1867908) (lf 1867908)) (node (lf 1513271053890756624) (lf 8560172059089269456956) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 14020088509751603462204) (lf 16912449560))) (node (node (node (lf 79790579942186610048679940) (lf 138546787024940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11216124835161132302352) (lf 9002758780282980319240) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 12691792317210438565912) (lf 3195211)) (node (node (lf 5570207763) (lf 1135009369000722484) (lf 5570207763) (lf 5570207763)) (node (lf 103366643826842) (lf 9002983962463372509196) (lf 103366643826842) (lf 103366643826842)) (lf 7852630117) (lf 954842291477086224)) (node (node (lf 85837127663781805736280076) (lf 136354072559706) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 972868785151868966) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132506990739664) (lf 8855446040869469945872)) (node (node (lf 7046766631) (lf 882798991828877354) (lf 7046766631) (lf 7046766631)) (node (lf 133605092925651) (lf 9003056046445689634876) (lf 133605092925651) (lf 133605092925651)) (lf 1974497) (lf 954848888547016732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298023790048298139676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 972888576562495562) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1098993765584699474) (lf 64327135158293) (lf 64327135158293)) (lf 3424537)) (node (node (lf 11476787339) (lf 14227767340) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966136882) (lf 945830694713180168) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 120410617757850) (lf 3277149)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723570810925) (lf 8707691946493453205524) (lf 68723570810925) (lf 68723570810925)) (lf 1908841) (lf 981863889644126224)) (node (node (lf 1319063) (lf 8043744303011894837332) (lf 1319063) (lf 1319063)) (node (lf 15906513093) (lf 7969822200036403380274) (lf 15906513093) (lf 15906513093)) (lf 1117027414004498644) (lf 819750793317302296))) (node (node (node (lf 9463472261) (lf 1116985074618040360) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1062977062656868447) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 3162419)) (node (node (lf 10537246853) (lf 1135039055815114796) (lf 10537246853) (lf 10537246853)) (node (lf 31339772813337) (lf 9002677717688710758412) (lf 31339772813337) (lf 31339772813337)) (lf 53332555800657) (lf 3244397)) (node (node (lf 48929945329673) (lf 136352327729216) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575929) (lf 8707800032884510294036) (lf 4362575929) (lf 4362575929)) (lf 1925227) (lf 864770297587728400)) (node (node (lf 12953329821) (lf 909801897895477256) (lf 12953329821) (lf 12953329821)) (node (lf 114363102478478) (lf 8707800052675719594040) (lf 114363102478478) (lf 114363102478478)) (lf 16711884985) (lf 1080966172666970136))) (node (node (node (lf 9597689991) (lf 954858784151683116) (lf 9597689991) (lf 9597689991)) (node (lf 7583686673) (lf 9002677715489687502856) (lf 7583686673) (lf 7583686673)) (lf 1777753) (lf 3195205)) (node (node (lf 88520417976457) (lf 138550143057966) (lf 88520417976457) (lf 88520417976457)) (node (lf 136352328261814) (lf 8707691942095406694412) (lf 136352328261814) (lf 136352328261814)) (lf 1892581) (lf 3391869)) (node (node (lf 12550627467) (lf 138552290541646) (lf 12550627467) (lf 12550627467)) (node (lf 1459212463387459588) (lf 8560090982201348735014) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16980484325) (lf 9150449830861283524624)) (node (node (lf 88859811120685952352403462) (lf 1098955282677751820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178595473) (lf 8707755018878469062716) (lf 132505178595473) (lf 132505178595473)) (lf 139104597409980) (lf 981902372551442456))) (node (node (node (lf 9740061028098951421956) (lf 1008906378532012076) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 92487031319405306755432466) (lf 8707628889501600137224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 136904298930391) (lf 3211601)) (node (node (lf 10403094675) (lf 13825065012) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 8560036929110215540756) (lf 35738222026805) (lf 35738222026805)) (lf 16443580645) (lf 702640710196887568)) (node (node (lf 88521223348365) (lf 138553498501216) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 8707908129171172032550) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7718199347) (lf 864776894657298456)) (node (node (lf 7046897705) (lf 1098976173398679602) (lf 7046897705) (lf 7046897705)) (node (lf 133605361377491) (lf 7969939303522319876164) (lf 133605361377491) (lf 133605361377491)) (lf 3187075) (lf 95667980976156)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (node (lf 128655344124075) (lf 972892974609006674) (lf 128655344124075) (lf 128655344124075)) (node (lf 48933972254741) (lf 8707908156658962727000) (lf 48933972254741) (lf 48933972254741)) (lf 3522845)) (node (node (lf 24740957921293) (lf 16107044908) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772698647) (lf 8560262102494514708488) (lf 31339772698647) (lf 31339772698647)) (lf 68725987057749) (lf 3490145)) (node (node (lf 954848892909928580) (lf 9150666024534118629430) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139101174472891) (lf 7969840197942238478356) (lf 139101174472891) (lf 139101174472891)) (lf 13282196222757368004648) (lf 1134986279256424464)) (node (node (lf 1237135) (lf 9298239993616737894484) (lf 1237135) (lf 1237135)) (node (lf 129756332376260) (lf 7305757431078695960632) (lf 129756332376260) (lf 129756332376260)) (lf 2039929) (lf 1080959575597105176))) (node (node (node (lf 10000375941) (lf 8855220874082240544808) (lf 10000375941) (lf 10000375941)) (node (lf 11745444006) (lf 6124949611188743929864) (lf 11745444006) (lf 11745444006)) (lf 1098995421161226388) (lf 3424567)) (node (node (lf 11745239183) (lf 7084369475098456277038) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 8707610877302113878028) (lf 66524279136281) (lf 66524279136281)) (lf 12986944728738332016672) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 8855392024062220468288) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559201) (lf 9002956945263654748180) (lf 12953559201) (lf 12953559201)) (lf 15906726059) (lf 1080943082922737680)) (node (node (lf 319523) (lf 1062924286098661384) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 8560262128882793775160) (lf 62128917192783) (lf 62128917192783)) (lf 8389615675) (lf 1116998268757737496))) (node (node (node (lf 11208351879) (lf 1135002771930857516) (lf 11208351879) (lf 11208351879)) (node (lf 4362444817) (lf 6936723444023752441864) (lf 4362444817) (lf 4362444817)) (lf 66526963769431) (lf 3342661)) (node (node (lf 720655664502898824) (lf 9298239972726016966702) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 7453331359479384997900) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 3408255)) (node (node (lf 51129237069837) (lf 131955623329876) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026937276495052932) (lf 7674692302657953431590) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129722695761) (lf 131951059927056)) (node (node (lf 100616656707719) (lf 972858889748545556) (lf 100616656707719) (lf 100616656707719)) (node (lf 1080987069898670224) (lf 9002947960054632546364) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 14093861976347205419070) (lf 1080983764853276696))) (node (node (node (lf 79174032212100) (lf 864793387331960876) (lf 79174032212100) (lf 79174032212100)) (node (lf 133053390700723) (lf 8560117987306438590472) (lf 133053390700723) (lf 133053390700723)) (lf 1117015867454570708) (lf 3342673)) (node (node (lf 14161207443) (lf 16107044916) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 7969759133148945661972) (lf 33539064504365) (lf 33539064504365)) (lf 15906676933) (lf 756683905188560912)) (node (node (lf 720662262378037388) (lf 7896161339924160348238) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385788735498) (lf 8707691958588081111082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007157) (lf 11274616856)) (node (node (lf 15637749927) (lf 909834883244310596) (lf 15637749927) (lf 15637749927)) (node (lf 8929206032956583854226) (lf 972885277826285636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3350935) (lf 10469408796)))) (node (node (node (node (lf 873778601320824964) (lf 9150666010240467468316) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3020251149) (lf 1098993765584724050) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045589) (lf 9003074085033454960744) (lf 64327672045589) (lf 64327672045589)) (lf 3227943)) (node (node (lf 9887652997285959254020) (lf 1008922871206674476) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 100617327796375) (lf 1098953083654471688) (lf 100617327796375) (lf 100617327796375)) (lf 12839492374438441861204) (lf 3228003)) (node (node (lf 3691175955) (lf 131953878499386) (lf 3691175955) (lf 3691175955)) (node (lf 1135012671898730652) (lf 9002857866071852417044) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 132506789388457) (lf 7084333429808762830864)) (node (node (lf 2214830097) (lf 9150593984532266614870) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 8707709980683172020280) (lf 129755929673868) (lf 129755929673868)) (lf 66527500640313) (lf 105557411659800))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (node (lf 3154485289) (lf 7969624018563054534664) (lf 3154485289) (lf 3154485289)) (lf 119311441748167) (lf 3350935)) (node (node (lf 13892968591) (lf 8855274920576303972398) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119913) (lf 8560054939110678544396) (lf 66524279119913) (lf 66524279119913)) (lf 876645) (lf 3375481)) (node (node (lf 3959660571) (lf 8855446067257749012544) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 9002983966861419020308) (lf 614467) (lf 614467)) (lf 13429788193594314408036) (lf 8855256889685120040976)) (node (node (lf 1376388) (lf 882782499154460684) (lf 1376388) (lf 1376388)) (node (lf 1513271053890756686) (lf 9003074058645175894072) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 68726792364093) (lf 14630469656))) (node (node (node (lf 13356032135) (lf 426028) (lf 13356032135) (lf 13356032135)) (node (lf 7583834153) (lf 7969741112153366380552) (lf 7583834153) (lf 7583834153)) (lf 53332287332377) (lf 3260743)) (node (node (lf 936836693155233928) (lf 1080963973643681844) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 9002857861673805905932) (lf 103916399648923) (lf 103916399648923)) (lf 1876069) (lf 79168327057424)) (node (node (lf 51131384569869) (lf 123159664394326) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 8560172046994641551398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177961) (lf 8855391997673941401616)) (node (node (lf 1035927981531652230) (lf 1098959680724000788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438002440724053245970) (lf 8707836083671761879100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2072769) (lf 1135039055815114776))) (node (node (node (lf 1138699) (lf 1135009369000722476) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 8560136001704948105224) (lf 64325255864371) (lf 64325255864371)) (lf 1794139) (lf 3277139)) (node (node (lf 7748434236364146507923) (lf 1008922871206674484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 7231952420594004721684) (lf 68723570860061) (lf 68723570860061)) (lf 1876165) (lf 8855193839290336739344)) (node (node (lf 846764701413179532) (lf 8265105228598277226574) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 129207314800843) (lf 8560136020396645777450) (lf 129207314800843) (lf 129207314800843)) (lf 68727329169461) (lf 105557411594264)) (node (node (lf 12416524425) (lf 1044942872669577284) (lf 12416524425) (lf 12416524425)) (node (lf 48933972369477) (lf 8707908145663846449220) (lf 48933972369477) (lf 48933972369477)) (lf 3293449) (lf 7084387479601361141788))))))
set_option maxRecDepth 524288 in
private def p18794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c1a84a7589e61abe01c81c28d4b049c00f814303311a5e25284b502c6199634986138da2184a2a4c4630a9119660d98625816e037a2fdc0bf075d0fae1f5848a8be7191c2f8c6990d2d17be01b8c3f003d132e01e8438899315d407e827882ff02dc0d980d682fb05f40c6817e8947141c026835e84471b2c2fd420d841a13cc5db420d844629d427f8ba3094608345d4833f09be13e45dc83510ca217cc357853109fa2eec2ac853f0b762ed2251c02718dd0836106833b18dd0836637820d044629d427e8bbb09be1354268834b0992193432786510bde17c42f986590d4a1abc5da84a3070231b45d584f917720e842dd8557007214fc2618c7d0a29128e27e8bbb18a6132432885f30d1a0d2c2658b09087213e423f8bb517762ee42dd84a302b62b241c38bab0aae256c2ed8956899711fc5da84fd1776314c26486510be61a3432685ef0cf2132c0718c3301e60f845d844cb89fa2eec27c803d177216ec25181550221132626f8350841b13f45dd84df09fe2e8c62a8c630ca217cc303864d0bde1a7432c8625044629d427f8ba306760234564802301262dd463281b900fe007427e8bbb0a6608b41068bab171e31b463444c58b76151a116c023018a026a111cc6f044608b4564808b16ea13f45dd84df18aa19342f7862509f213f45dd86650ada2e3c26584c7044601fc00e8bb904420836269820c845b13f45dd86650ada2e3c26584c9098e1314111807f003a137c26984f918aa2ee432685ef0c4a08b45ba8225041b083416a827a845b00ac63d8c67045a2e62332cc63044613f45dd84df09fe2e8c62a864d0bde19945d48093011a2dd4564802b044a317a332c531044613fc5d1833b00fe007400c84fd1776137c332869d06e60e8c6408ba50a06133462e81b918e62dd45cc85bd0116151c1168ac899031354267836698e706e40dd8b7518ce2e3a62ec33b00fe007426f84d509a61aac35785ef0be619943288375069a11fc1fd840b18b930ce2b5856d176203f45c74b51818201da16bc55704fb14c42a1422384461354019801f09f22ee427f8ba309fa2eec26f84d104fa2b2401582d70a820304619864f0be206fc31481e103ea2d441158265045e08c410c8b7498670cec62883551612102c0798bb08c3b16f42a24541806601da16bc4f90ab22ee213ec4f9177209f45cc85410ab213e45dc84fd177616f416b85448a832e6427c822917710b5e01984df05ae1ab213ec0330446135400f827d161213fc5d1833b09f22ee427e8bbb09be3144327855905af17c435281bf03c207d428a850516a109f66388173187e032c058422389aa004400d8c7309f22ee41118b9909fe2e8c015802d15922c240b980b10b2206fa111c05316a2079c26f84fd1776010c0298b5100aa2e94281801b18e615045ba82230a6616f413e85ef186509f61118533000606dc269861d0c4a18bc0e6820d05ae0a4c16a827d171d1506639805316a20144027801109fa2eec26884ff09f22e8c5dc802b005a2b245848219045e150463fc0b102d605bc0cc45418182079c2a04c7398e62dd40298b5109fe2e8c02a8ba50a060cf4021801109be0d4432685ef0c3a06dc2688219045e072c63ec1e1037d31ee26f83510c9a17bc34e84f91772133463c856d0b7a2e3c6338b9898e713fc5d184f9177214cc02a8ba5067a13f45dd84df18e62e6411185bd18f30d442a38c778ca231d635e86ae98e7014c5a884ff174613e45dc853300aa2e940db833d09be08846398ac901020d4432685ef0c4a08c41054c7380a62d44028804f0036004426a8c71033205b4058859103ce209a638c171019e02c2637c4ff174531b61d183a9174a140c025835c98d309ac0dd84df09aa133c2b684cd0a0614145d28b5100be0dac63481dd18d704a41524c6983ea29d4061822b0135319e26982dd04f531961128c6389f22ee2630c6650d92193262fc4f9177214cc27f8ba3067613cc5db83510ca217cc3578c5a98bb0fdc5d84c5b8ab2150a62cc019002601da62bc0190026034403b4c5586760d34629c41b17693146275802d08420d52627c1290891313633286c90c05312e09d85a31893184434c86c48d7f064411d45498656046c2c9829b0b4618d436a86be823313cc0e0411382320054089407d811602c203dc07d002201ea2a2c549097e1512623cc3f0221311629885468a83156427082290b7a0994314862b0be217cc35686a70a82130c28a4c3f81de03b40cc4623987e18722fbc5f70c451986348866098871b243324c418bde1962003c007000214140e542d7800e001414182d6987f1b243514c3d8d92189261dc5bd0a8d19fe058801d022117d62fa867e80130024000850306b930e62f886a485af0b5c2b6826e8cb717c432d4c3789fe071a61ac6690d7a19f2619c6ab0a8d30c633286c90d552e0621787b692171b2430e47b786860d5a093c123024e007a092c1250242007a3d6c14909151b3631d86d50d991ea607882788b2301c4039801e8b1b1644269858c855b0ab43d682c105621ea23d6c2ad12160abc3db42ad85760ab415c87ac923708ac10f8b808fa7117c22e84510fa50bde17b891a985f15742ad8bbc985b15cc13c4c2b832206540bd4c2989b209cc0ef4c27828e0b9a612c55b0aba2f9202bc05700b60662611c33b082e0d3a610c1ab0661) (ReplayFast.packedGroup 6 0x1fee27887b68fe71fd43f982f50ff50cae281804b0655319621f8c64868315bc074834099b722cc12688f699b303cc08a4cd7807e1eda66ac4f10685334e27e81c492970c141984919923223a417a88e292330bec18289188c8318d432043bb9296334c4a483bb0ea9334e1de83b70ea1252e3ab894b077225aa17fc7f711f60bfc47145c58b6e1712668c191075d333e0a9848a85b702cc05a801e84130c4c10482da8bdf022c2f746d58346050424986d5096503ee15b80fa85370adc08d859305352ef66678bbd0b3a307a667c5990b3e2efa534c7c114d2257a665cccb0f89171e29e85c6999304a4226413b835204ea22bc45712c2118c3de445788ae11643e240fb8236332207bc0fb01ee0662666c45f12b1332e22e87ba999306a4231813a998f069c18282b9066130a60a38198853f30a414f4cc5815e050c00f40bf817e0ec2661c08b0a5b14dc10c452b8a56133c2964cc187ca112265fc049039932f62da85c4997700c403b42a182420a820a1c143021a05da65ac497035232d213ac0f104e932e6094844a996f098412d882e996b117c25986a10b8532ce599823a996302fc11d437d86fa0544246401b80360442657c379195b12340ca83ae99570b1c65246178c2e059a654c4e506a1329e01b80b0994b074411d8197054d328e286805f06d1328605f8238993f026c3048656993b30e43274c9b80c607242878206975302b45d44bc380621a7c00f4b1797c22c5c2108bc29933065406f4c9781e2045264ac4fd0381324e2798a9e992300cc647c4f9038d323630a86468d4b13cc1008baa815302a435241458286051400f429f853e09e2645c14705d132260a1810d02f131ee25b8c7b0279321e30486b4958300f45604c85807a071a591c6470be317c425b435989360d6216dc13f0b6e0b6a321c68f0c8505260a48b22827712dc63d813a815f02bc087817698ff30e435646d3824a0a9a30bc6170da531e60da80b901bd31c628581da984713e40e04c21829212325c7c3e5090d2c8e1bc848c91c3054c24648d983460d6236bc03303891b5633281668da302dc11c46cf8be60d62365c4ef0a511b2609f81668d8700cc5d146bd8c22191a35cc03300f11ade2fa86528d431a3c349469f809e01440cc469d806606fa34cc0fd0aea09ea34bc03718fd1a4646c81da8c970cec63c464983461a5a201c40f0805131627384c48a930adc2a444b584a22c8a1bbc02711c10dce19d8b8e845b0894116420b805e31c20dcc1b904150d7e19f837686b3129425a433d867a0d62195c33d06bd0a6e195829a839b06dc0e641cb836e072a0e7c1b7039d09be19f8372837706ec1374327864e3082198c32706610d4619d835087bf00b4611434d86760d321a0c34107bd0d6e19e835a86bb0cf41ae43db86820f6a1f1c34107c50f761a083dc8c7f192c324418b8d32062a30ac6990c29184634c86108c5b18fc31646098c7e1822300c63f0c0119d634886748c671b0c31940eb8da203aa347c6d10d9d18ee36a863a8c6b1b5431a468d8d6e1ae2343c6b70d1d1a0e35b86868cf31af434646718d7a19c2334c6bd0cd118ae35e862a8c0f1af4303466f8d961a0a314c6cb0cdd186e365862886531b24194400f8d92003a305c6c90cf1175e36b85d6899b1a8426645ed8d3e1332194c69d0999062e30d818a81d7182c075400f8bda003a16cc32905b10b6e19482da86e30cfc1b84375867e0dd21b7c33f06dd0f861a083e0896312942584357835612ca1a1c34306ad01d60fa807498cf0d246334c5186763142251c33d09452e062788b8087030d1c1c043f986920fe21f9c34907e50da61a2836886d70d141b54367868a0d9a1b1c34506c50d961a2836487ef0d241fb4c8389fa2eaa640c13718f71a54307c6c30c1d045e07981168c3318640c54c7389b2162a31bc6c30c6d1aee32a86ba966702f405d801e86a70cec1a944b3894a12ca591c25304aa1d32207c40f0802106420a8b20881f2ccc207840b16452cce599842117dd0fd61a483f498df02dc11d4c6d881e2fc230bc64b0c2d12de25284b686af00d41ab4c698a1614a23e8c46108ba114c3e8491d8d2a1b0636186c090fb12940d184990965203653f8a4102b2292a201cb2717f2100c5fa480396822ff42068c0e87eb15d41fa47eb90fa203440182f10fd50fd607e83f490fb247444482f310f901d6019805300e9319e07983f6923b0bf4183891c98cb0d2407983f498c71aa42ffc6910bfd317e1a2850906cd317629c809304352b762bd85c2835f06bc19c4ac189fa071a55dcac11576088456e4ac184520874560491b844e246a28bc4e50a2d0d3e19d834e94d3116c22c896c91db23b409a812f154d23b6564812d15552386272835291b307cc15281de8f4f031c0648a3a8f3b29a4579812f16e90ab6156879d0f4e236416188e08f4f0acc15b88ec8f3b0ab43d3879d056a1e7a62ac03d02212ad60f881e51569299653281e715410d5601584e906a919563488654951f13fc5474c5389fa162a61dc039037d2a7e01c81c68c1b18fc3064a8f8082070a542ca8f153e102c5424c33821205925dbc45d09652ed619d84e906a108b6040822c9763139c61d462f836a1892070c6c90c5d036e070819101b52eae01e81c4975302e406c429986560a625d2c2230c9d2e8e27981c2971f)) (q (ReplayFast.packedGroup 6 0xac43d5474d922e0abc3ee471f8e9a096412d82450e3d24f66178baf0ab22eb2405c80b0daa24f252acb5314ee079c52a4b5383e207945a9491187a611ea465c8d704861daa37fc9111b311bee0448db68df31bfc12d824504aa1be225acc03096a096412d86fa918b07fc34e48379a06096412288c0906720dc12c824504aa20ca420c8c5108208fc46548c5848a095441a483d9b8a371a0a9c15305d520de462883d048220da6e4c05f03b5371e420825112592e965d2806e9b8b095412c883a9b8725c4231896a9b83096c37e46238a0a352c31185148c83069c320491184b609643a3411d823a046c48849978af6265a37fcdc10dfe08fc3934dc18486094c41b48b58dd2090c3cb47378e6e090c45a4dbf8eae090c46542df85be09ea665cccd1995340e4968241119512de0d484b68e9b340c3a682410e4d12de2318593023612da6ccc75704ae24b2462c251047e2312602c75704a62102601cd99096a1bfa25bc4b70d2a18de30786370d820a6409b82850b412fb62fc8068965b15645f64993965e2cb23d9c7b313252d0e601855918092cbe2ae855b16852cb65978559165936f60d48dbb88c612da6dcc2c1104136de0b680b08cff00dc33f4db58ef209243b946618c4219842514db382061f92325c0270c952c8e0d58b22901320243854db1904e09843854daf80be317a320c29b0c820cc26d6c3d308f936ae15a877c9b53093442a4d7b9af6209a6d3c3d30c5d368e0d38da28c5718ac3284da5990212da65bccb70e29368e2318b228be7065c06b435786ae17cc1934b2396460c9a631cc6300d1306e2cd8c1a9b432184452857b114519fe0b9867e9b3f0074058484b909a093444047038e06093c12687088e07212c13187029b3b02b41924d9b83e229922d1c0c30e1502862c985a2813b0284001809c9b2f009c6cb4d9984ae094c41e4825904a1c2412f86f6904b098413188249b2f01a46cacba506e5364e05b8d91835a02b406b4cf781c604425b8cb7103ca2a8a11ac0b70469214e1258852971b0c3c4984289971a0a2467b4d8f90be2204182889a90ff363c18282ef10fd363e43b82fb1115363605b81ad01bd362e2bf857d116136260c6819501ad361e14e80f504f1361601380491a96355c03446a3835a05d22b6c55d112d06ee02a8366800f141428a86a30d52242c32a800706a103962b680e50375360e0158d259a4a0d426c0c5050a2935fe01e81be9afb06b406b4d7b84be22026b8c25d110d3446024864d0cae193c48586011872344263dc1a918f5192e274864a9a0b13846824d1980560d423e9c0231a310a7e02d829e8fa31f443e94d2780560d4a16bc4e105ad33362318ccc844b08946b84ba9879a2ea265fc1eb197d319627d8d2686b3109c632435583460d6219dc33b06a90dde19d83769af30f246574d77831a065406e4d7589ca0dca6b9c4ff153d35c6040853303712ede22e8bb68533164c14c4d6f89e6081a6b6c08b010e08e26b5c3e50f5906c60d884ba9ad3064c0c781769acf081403d4ae380b20662545ca8b0192031c51f4a8b9516030c571499f835a02d40cc480984b6098c44047f583fe01ea361c2030d851f6e05c81988f67165c534479f8cf219f23b7c76f0f3e23ac08187b28f3f0424082879e8edf1dbc3fa810710111f4e3e987db0fa611544cf4d6599be159a6b1c08b04352ea60d68ba89ac3068c0b241678346059a6afc1f31845263e1fe898e9abb254422c89548b1f13f42c745ab89fa16aa6adc3fb19c533ce0128cf2986f010461b405383fe00cc0294d598ca231d429f4d57921617e26aac08b0431327613c82ea8d7b04dc35e83308a2f327428b49978afa265a30fc2310c3d354e27f8c8498fb00f463e41c583c207126a8c54d0649353e07881109a9b0e946a04d4b8a0a01240f581ca9a9314dc10d4d478a6e15426a2c0f104f5350e01981c69a830134283835c9a7f134c3db4d3d812614e41c045818d1a1602321c6430b8134ee27e8a9e9a73004c0e3494b85ba0c72337c66f0c9d170e30385fc8b6b06ac2da8491060a252c32185c280a7014c03c4d378462072a69ac5530aa134ce0788c549a6307846114d118a2a34440344d2f89f23212696c05506c934ae0a982e89a5314c4686c4e91a192ede25284970af22edc48e85a09a4f10a41a14d25993a1452691c2d50435348602681ca9a3f16c42944d1d999e0e0268dc59908c9346606280a09a2f020c04d4d158bc211f2689c0830a6209ba65fc505197d187e0e582650c56187a363c3310d8e1682074c0e90ade0f82688c24f0395343e17a885c8b5716ac2c746c78c7e1b1a685cd0b0d66151a686c35318ee150a685c65518a13426118884c9a0f020c24083749a0b155c28a4d038486095c4624d018106026c302822300d1140e281851498ff138428185570a2a31fc2a14cff920e0adc4974cfd8b52149267dc02706a62e940344cf9856e0b0c4344cbb81a232ea624cc49026d336e66d88e899ef166c47c4cf589b6162a679c04b025a01aa678c081013518e62ac85148be317c431c465f8bea197a677c6e1056a1b8a676c50d00be077a675c13500d533a6281833c99cf10fc02a8368970300fc5c04ce5808213fc3db4ce380821eda439c889056621ca670c3d501b9316e2708c5a99bf13e454f48e785e6239a66ec01d0229) (ReplayFast.packedGroup 6 0xbc449b826304ae2282178c70d0e910bbe17b82f110c20bbc43d42f186020bc447242f791060bdc475470d8ebe0964386493791062ebc49b487f9b1e0c2643f88e9061223ea43fc3011719216e26784d70aa1067e43f885b1a1e219a04bc19f0626025c09e4df589ca346214fc0f5053d37262868dc89be7113423d4df18806103c20b83ff166d376627c81c2854f17cc1534dab816e035a64dcc9b112d361608d8775834604143ba4a9388361014549489d9142227c1db889c9ac308c4665c1eb1b09059e0d18166974b1f4446380df0fb632da22ac95f08aa1f022bac373004e2e921fbc57507ed2cd6439877e92c321cc6d5878888b70adc6ec445388a6116c4ac845512c12c9659a840b164905060a084931ac11e4e66587930f8137be22584569ae302946b84ded9b861f726e9c89508c61e02664c47d07d211ea16cc44f1ba50a6614c818505b1073634c8cc8809b01340e64deb8582118c6ea4de985f20bec4074dd395ba115a677c0f11ba50fde07e83f68e9f23a416087b08e8300bc03b46eb8dd633bc16182b70e751bae3a786eb05661d023b1c57b0afa1d8a6ddc5a112e51e4e665879308c225525d6c0f30861200617d88008a9315742a4439b87aa0e6a48bc13b122d053e0a78bac9b6b07fc0fa82a697ab2f542ac8bd296870fa4224493f968615742ad8c16922b24fc320891488b7118422d895088a71eec3de84530f89352e00e827a8be7063c2f94a699646352a403cdb5100d0586081816088af115c5344add888e2b72402c2ef06060c1440247d1831e36ea3d9c7d119961eca6f3c2c305761e826efc92b1a97352c4b54db5902e09343f74c8d89d2365a0b0c1a10606171c64681609a9709344644c538ae6314a602c089010e0662412c82518093336573821f171132de02c8366993302440cc496d996e077a463c18d19311e4e666896c8c7b2be457d859b15e5171615b8dde85fb063c6a541a78586069a104c49b0412171431e822b0c2a0bf2366cdb50486095c3c945c58626082436685c4834f11840d347299bce1ca412b88c69bcf090c120874e8eeb117c24c87749bcb040c0ce857b1bb1378e1108abe9bc319641c9817e9bbf067423081050af237626eec25b0e79242615b82c312112dde01c807c95772aec114821d16ed2aee5b98221173d246e48d8aba8c6f0adc23181a90c6e0c04322832681430adc05046378236164c31b4769893212ca332c6650ed1376e22f87808b8f068418183308497092c44041a7820a069c185849d06621914323860f0c2a171a6ecc11b0b2631226ebc6af038600cc06d4dd58206126c2594dbb832e037a0a1c0ad01b603746bb814302ee00c416d4d4b832e037248ec3d501b502860d48dbb123a0282461c3030e09028623180a08f071e0c3c48d4b11511e0e4618783113d16860d185a0986704fc17c8c328c2306b405c80ad079a037209bc4630352046c25b81030aba184409b4dd3806e04422d2c91d0b49168618885a08967067425986950d26183c30985c78b8e04da2d0c49b0af616842594dd190ba093442346bd85721af23f1c3110fc52cee59e855916751af60d3810306061af2690c2af10b933e66908880888f0d241a2844690e733e44394dcf953e036a448c3490aea137222cc459112132de00881c6993722541db888c81430a6c07d8c9b01411e0e4618d4b0f052b76093844a9187118422e87848e9732dc45645d18e9609042e8474b9182090c3a3424b909a092c38547218e96090c461454b8a96368a2e8c72104ae23022d0c6950d261b0434785a10ba22b720b3c1670961373604782189b470f542b3495b92ea256c2be88fa996b15fc47c48358586368a2e0c57b0b8108fe41a8251047e230241ac835048220ea5dbc1a9176e15e42e88cb48e971d2c6e5c2410e4936d636e82410dc532061258850989331242d0484585ba085a0b4c10302d11dd664084b0825304a41544169862205a212acdb504aa09143ba481b861a15ec1aa47f9908a206c3fc484582060414480481b820e206a380c24504b61c62332ccb704aa1c020b3c66502cd17062e085d10b411da642282530ed136c637a82430fe120966d882551049371e122825b0e51214e122825b0e351b16122825b0e41184630886c501411f5e0c6848a8dd31ed412b86e88d93126c18583568277046c09d4649830a192217ec1a305fa1b22367c6cf064d1c7e3b886d50fad0a6e0d4829a8be315f42d0429b8536118c2f847038e3e1c0c3898853110d371641b884b9096225a6e0c77f0ef209343c34db78af625ca6ccc04b18c6140a15ac90d125a0ad44b84d7b987e04aa6b8c0ab0249352e22f84631145348615c82b310b1340e23e83e508f532f609482a6985f032438548098dfe2022416c5071a412026404889685bf03e416f46a19aae352a30bcd7b112d06060da83d301b904f60a08617197904e609e81810271171e0c2816486ab126c1aa86a10b8d05a624d83550cca05a2412cdc1104d12d625a8825105a35c438946e18dc2096c3a646618a0e013433081ca980724b448682b30f852ebe12c825b0e912eb60a5859091ab235412187688dc32eb45d786df05621b825d7c2b705821cb25d6c74111f20abc37547018e02096c4224b5395a208ac5df4a778dda1b7408187188e9b1d3447c88df056e1e923a6c74d0582))) (q (q (ReplayFast.packedGroup 6 0x27ea19ec00109be0d3c27c833d005a13b420d856f069a19343af860b01cd13b626984df14562764344856f0cda18a45108c410c9e11c41a68a0708160d6450c433d89f2137c19e84ed06a21d7e1da864d0c9e310431484710d1228745048a250d6f10fc33b839706f219ba344c4ab094a1f5a276c4a9094a10542cc84ed06a519de25384a912b919be25584a91289000e32e8c410cd219341b8800306a115be25484a5082a16641a684ed8cde1192233c4ab094e1f2a1a7c001069e13cc2334469938a26ec4e08359138d119e26f89b51452106c0648086869f000426f834f09e600cc23383fb0842102c4ed8cd91435119e25584a5069a193c31480e287b7129c4a94035894e129401a433d88160cf21a7c4f309f228ba19ec3530d6e039e25384a90ad60f6a043c4ab094a0f043fd834c80ef129c254856b080e01dc3cf83da80ef129c25285bb080e127a021c1b500ed00d62dd849e8013106c50340058c161a02000c00913e2000451881ef010d00060738a03000226e401a800913e200144f084ab095212942788cd50d120fec0218a27146604c423386850ce2038e2ad83be810f039c5018001137200d400489f1000a278425584a5008628cc2ab84e1077e19d4354851b0b3e13fc3448a26800312ac25281f9001227c400289e1025a19dc30080c903da0002012c087011a0eba004c0e7140600940048a8e80f312ac253853106dd009603c856f146100260f0800903e62792004c079146219d435486770c0200144f08009137200940738a03009214140348d05018a038a03cc00513c200244dc80250956129403c81e103f627940648049078201a4300867680f300244dc84ab094a01e4102c65d0ce207e606483c080f3039c50184f1001226e400289e1095612a425280790aa60efc339868303f21d7c29489e50a12128c50541f9895212942cb85b1144e04bc2344079867a149c2848a0a8013039c5018035069e19b4620800903f228c4102807883f30d3c3368c41001219d435480e7140600d400289e1008628cc2ab84e103f214540f0807883f314144f281f9151d11c625584a919d10d3e25584a5078203042b78d671461039e00289e1005a12ac252834f144e039c26f83510c9e18a41df8471146213b42ad8a3288e31294255800513c200b41a78a2701ce137c1a883df8c9e0d6e3148344869f00144f084ab0952129420b83df0ca6193c341862908ce0f04098812f018227c43fa89b881cf00144f080e7143e00b425584a7094a28b420e834f0c9a194c3278c4118861a1c31484a1093e0efc0ad85b90aa6273c1ad8a310aae28cc1c68551142a14bc1b7435b8952129419e8a0b0a1210fc292895f08e2254219ec4ab09520cf41ad84a30a02012c4f2852703fa26e23e5c08306e1039e016840d069e1adc0734689894e12943db87cb07f6108c34489ce8f97010c51984ab094e1edc1c583fb0846285450f853106de30d40734689945a287c0ad80e707bb1e7c250411782b61282073c4a70952039c1ee40438956129c25284f7072a1edc4e7838907f628b450a815b010612841b88c430d1100163e58a33000a280c0218a15022e19b425584a507820e5406389ce8f97001450187cb146213c40218a15007e1edc25584a70a620dbc33585f5022e1a2401f84a9094a0fec2158a2d143e12841ee815519ed1f5e2ab83be8f9700145018043142a045c336856f895612941a2c55d077d045e25584a718860dbc1b885310106038e5198395139d010e02180e3095612941a28379022e25221f1c4ab094a252208bca33000a280c01f83b5022e2e045188557022e113c2f581010baa12ac0c181890bce24d43e585e313160b0c6244117836212ec08b87d6868b010c5168005140600fc25384a9076a0f8c1a28a27036212ec08b818f143e11244c7434587c6038c519800514062e045188557094e0d121f1c04301c628cc51680051406129c25283b513220f8c5c08a310aae159c4d043e3807e289c1fe8a1f1a7e319a021c0e31466156c0028a030856010c66784a7094a258c1a2c5e712c9010e0028a030856287c1fd80e3146612ac252838b139e010c2ad80e9818e0f12021c66d0c16010a071c0050712280a021c4a709520f741ed80e901c615a413d89ee801312ac254804300aa0d6c50540058956129c25484a5007a32a44e78d131462139468789b90aba0efc33686291882310c305864f06a2000c002800906e2282c50a834500aa023400f80f301e2287c4f7856f07c5343e6898a3103e2343a689c03d17461b0c0f08d0f137132a66c789b9005600f425584a5018e0f0468986290406193c6548a309a2700ac25584a51a25363e015803d0956129468780c503c2344e1e086290c9e2ed46ec8a329a1f00f401384ab094a03246878069009227941e086290c9e35d451881f71745343e25584a50bfa19c41e04cd18a620dd2367c02300d106ae0d586ce8a1b017c2864cb599a212ea626c05703bd14362868366975f226c42f857b1131256e11d8baf046d23c64ad8c1111e215ec4ac4c118af232d25d7c0bb04352e3662f8509196e017c11d493784020462472c3c70ff719c4328475f83f631a23a4c10d021e2cca222c4ed0a490da668b8c4d1a2501be2a28c87013901b6222805d06d10006037800100d91c3601d87fa85ef101420d8c1085e3) (ReplayFast.packedGroup 6 0x419e84ab094a0efc33986871ab600d2004c001000600244fe8001000600242dd855709c60cf425584a5077e19cc31486750d0e1ab435480350a7e107c26189d10a2a00f40e240058002000c2ab84ab0952129401d800500ee285c2cc8413077e262c23240059442286420080048077000400180090aae138c25584a5007616641df86730cea1a0c354851b03c22a3c19584fe807700ec4e38a210002000c00489fb0aae138c2dd80790716283a01dc03b0002000c00489fb0aae0cf425584a5008626c41a183fb144200d4345862901d1010e000800307ba19cc3438a21126a00d201dc001000600244fd833d007e10ac3db40098aae138c34487cb0ade19b43148c410c9e11c4628834d176a0dcc20d840b004200ac2348a11069a102c20d8009143202341a3834d08360dcc62889d9136603cc02a801e8007000401d80031402010c20d8a2a8087138c500856f144a0ed41a6864d1882182c23880e714121adc50e4003808600ec03f800313fa0e344fb80010956129c02c80850a5e136c1b7879f09da199a042c03b00fe010c001800113fa016420389f9083e274407983fb071a27dc25584a5076a26d44f380850cce196c3148471078227d4060843f07e630841be8ca680b300ec021807f00060e3419e805913fa27dc25584a7094a0ed44da89e7010a19ac33386870c52127c1df85b91a6901661c689f70956129c252852f06de0d6c3334003871a000427184a7094a000c1a680870c9a194c0608c410c161a1c23880e700b228445028a0d094210fc0aa867706fa036601c80b080b312ac252800109c6000c1a6864f0c520efc2a986530d0e1934621833d094e0ed41b780850a5e26d42a889eb0b72127a001c4e3076a106c210840b1422276450c800308e2281c1ac84d909b6339c4da89b313d60dcc6308084800712ac2538002808700ec1da839900fe00ec00084e30956129402c804307be0d32021c001007601fc02c84ab094e12a425289bf13fa14d44fa8043135a0f7433686730c161a1c07384a113f2056c21f89d1084e0f6c1bc8976808727f425384a5008627e4073867d0cf212840ad87f48087015425384a9094a10fc6738d2d09b20de41d5899907f203dc00a804280b3045c4fe840713f2107c4e880f3137e0fec25584a9094a0ed406383c10cda310423889f5087e0d641f984d906f2339c3ae897f036a036402c836a822f138c25584a5083610844e489d900560d44326864f188218a423881f90782281c018805516a101fe01d8001040a01fc08b8345069f27ec20d8a20868b138c2b7832b882627f203fc4e3071a01fc2b789fd082600e4195407f89c612ac25389fb141e288420d83db069a23843268c4306e2021403f8d4913d1081601d800109c612ac25384a507f608141c68439006e0cac4fd8a0f14420d34043864d0ca60304621868706e2128403f815501610cae27184ab094a15bc27f89f713fa1a043428c430ce219e404283c1069e279c060815500f908161fd811780760004271811713f6271c0638086822f00ec00084e30ade13fc4df835f0d0900ee19e8001094e12941a2803b072a0e2408b89c71442283c233866b0cce17d4343862907ba26c41a183fb0942039c0ad8a170856275a08bc33d0002045c1fd832b0cda310c2fd84671392107c10245fb87f6284420f8cd713a50cae19e811707f60d0c00081f9083e08141ee85fa840b335c4dd41f993920f744d94117867a00041da811706860814073867b0cfa18a433481f907ba119c4d741f9895612940fc89a8840b0d0c25584a9094a0cac4e289a912a22704102847086570d0c25487d708ce28344d783dd0cda3104195895114091f5e1a1866b0cce1a1c31483dd13660d0c25384a50942056c2fdccd713550f7625584a50fad045e25384a5085e108c08b867d01ce271450c8a0d13aa119c0ad866b0d0e128208bc4ab094e12a42528669022e270c1b8808500fe26f42968d490bf623844c3846b12f9045e33c8669094e12942338a11022e274a01dc3450002129c2528a25131e00ec4e68a2b136e10bc21189dd143a056c1ee80e6936f00ec4e6898f068a289419e8001095612a42528343136e03141e0866d1882182c19580e7141228744a8c43f12a100ee4c78345144a0cf4000803b137219ac2fa80e7143a108c3db49b98716284c04289ed0956129c1b7852f076a26d625584a71ac6355447085fb128d264601d87b6931f0cf41fd80010f6e28ac01f841f13b90d160008345131e104c5154345800212ac2528395071226441fd834493230cf400084ab094a263c20989c91422119c3338629078203141a189b2931f000425584a5068b13fc34286710689260e25584a9094a260c2f1897e931719c434240059442286427f800501cd24d6209841f13ad1f5e06283c08cbb18a41df4469938a11a44e089a909b21f5a29ac4710cba0d7e33884ab094a157407440858956129c042853506bd1fd669789d08faf339c4e340798a6201e4618853e8f9712ac2528079077e18a4333434f894e12941a744ff8952129468d434f8826128219ec4ff067a0d3c27989fe869f0cf41a780008f3f101c20f89f906b227423afc17319dd13b632d847113e90d3e26989fd069e13e4500434f895612942ab8077077e27e4336867318821a1c238803513ea107c20989d106b2)) (q (ReplayFast.packedGroup 6 0x127e1888dd482d306740b4435586260d52247c2b30c8111d616084b6800300044f9447185d60c6a223c2210c3d014628a834d09863562027ccbb01a2315c028804f0d2d10ae4b78815092a258a207c41d081a2eca201c40f080610ac2234401882a10045f843fd882610441fe8bf488df1264619406b804e01aa235cbc508162f62234c30511f105060818140835306a46d242bd857a0b1447c4467816e0cf21f2c14705c50a4614883e488cb13a41b9406b9b2a01aa026c5070099111e59f840d181510ae2278df087e70e4c06f401789aa005c0e343ef98122fdc2058c1484bb1c2c12e888085230c2c14843e58522201447343e391ea118c3d043e18ff60f0a1efc0b9079e03721eec0550d710f6e1888dea878319943a543bf89ba14dc11c43b18ff21dc408487a4875705140d6819901ba028c09243998a6e1b421c6c4d119e90dfe09480fd189d0dee0c8823886f30de42ae8b2c86f32fac2ad8bfe86e3306c60b436f836a03721b5cb1706d62c4c20a8b1e86d7105c20c8bca86c330945ea435f8a5e08621adcac10b650d66114861c869f065c11d400789ca001a0dcc4e50a0a3492040c0c70056020404d86030c1230f432b81b9097e0d421a4c5371ac50d1e28b8d7483d301240f48cea868b189c30d8264868703ac30c433d83a208ea195cbe308422f1209ec495027907360e68c6a853308c411242918fe620146f487fe851f02dc136c1ad015a3382102cc3f022907e60d68178838b30ec0bf400585f600120d3c215011f023c64c41898a46159a0c3cd7b033102360468b34830713a427284eb183d058627284eb1831054626b84d10a49053615d83050af60a4208bc14502e9027e061809a805300a40ac809e81d321c4159878681cf00740098110811b0cb44b040878b521b2a042c43708e901e62798c8480ef10f42514059874a10f44a2403b993e0dca01ac56b07c10016158826d0b6e15ec0028631051d001631a863b0531000e2c3858509b9000601a8059007600042378003000901662ee803a806b00ec00180010bc611e2001c0010076000c25584a908d62512000c0030956129c4a3803b0bd6000c25585dd006a01640c6848b0bc600041f28943129e24944a681a70f7101661da84bb007500d61da8003095600ec0d88810800300ec2ee85eb000600042bb85d30956060c2548933130a1f2418589830bce0b0c01a898080870544043403b87c6000e1da8caf000500d62ad86430661000e253803b000600d42f587bf058624a201ac4a5094e00ec00180350fa900260d983388007129c2528963094e12a44ae85e7094e25942ee803b0b2e0024000800308d6162427a84ef0ab6157451740038bd600042538187076a24a400184f509f623cc0d883a110261efc04a816080070ed42238009196a12ec1bd81910006137201dc03b008500fe0da84ba8077178c2538966801300fc2ee85e3000201642bb8573007617ac227800908d61632004c5d5094e060c254899d1276266c03b80090d8d016601d80590ced01de25384a905da0c2c17a881d184e248a02cc03f000215c41da8076807f010c01dc0010ae20ed41bc83ad00760eba004c4a7095224ec16187ce800b1634000400386c20ec2000c003076a0024002807901d201640738001095602144a14003876a0024002807901d201640738003067a000425587b7002200fc25d818f0896317c046894280b3016466040e9895612a44a280e780f235e4002408d944610644ed4087829a007a042c34f082a0caa03cc4ab094a25240028009067a0ed403c8349010a0fbc043836109ba0dfc65640878762065c2254085895212944af4079800a0de42438004807706541d5848e800b129401d84a9094e257400483b5000a01de2248059831e12ea002c04300120cf41da8077000a12ec0c783490956129c254895d128e0f9c22583af06c20162002c0430002129c2f1800480ef00241da8191097501661bd84dc8013002425384a512c60214004805900ee000c19e8001090e0fec04685ad1a0501660048077095612a4252807900b225fc5c7897880b301641da8077010e01e2042c3b500ee021c02cc4a9094a257c004c0090cee0ed4657866f001300042378009076a0cf4001807708d6177402c80e709560212073c3ad06c2179c2924087875a0ebc21f8195091d0216042894c8013000c227846b08de17ac4ac84ab076a250c3dd89270586002403180c918f21d4a03bc4a9095601e41bc894500f20de400084ab00ee021c235846f0bba25ec608898c810f12ac252807906f2252203bc07906f2000c19e80010956021c514807700b2250a03bc00307f60f9403b8a1a811b12ac252805912f1021e19e8079094a12ac1bc80870b2e0004046898901ce25e42be88fc81cf0f942458193089a14242ed8524811b12941bc84ab0af623f2043c07906f212ac23589430bba000425580858af2253a03cc67700f2010c2358001094e00162ee800480ef000c000807701ce28bc2fa8389071a194c4ff89cb09d6349a03fc0b9076101e633b84a7094a11bc4b140599452106c20f89ff19ae276a021c4a7094a258a01dc4a712c500d61608902801317540c18189189500164a989690af2259a001c0050012000c2ab80010956129401a803b07f6108c50c80e70cba19ea01dc009067a338a01ac0030aae) (q (ReplayFast.packedGroup 6 0x13cc01c8c6f039207cc0fa81d103a6007c0c5854b153e13443688d630296002405b84f31a76337c30c85b3089e1a1c069819901ea0b9a343c3611b1a23dc496890d0f86205c08d86bc8c330ad45cf8b9d0ab224b44868971091e1f0a0c5cc6f03e6002418485db153e13443688d63007235b463781d3003e052c0f9800903a202dc2798cdf06120b9c07a85d9015a066415a818b01a624f2305c8b704861cea2cfcbcf04562b522cecbc904562b4a120c85b0c15059e0b3824117ce16745ee42418b36167c5f040998c32090404c440f8a1a103a334cad3043e2dea30fcadb043e2dfa207cad5043e2df21d7c02709ca36621b9c1f503920ebc1b0850d0eae16e41b9437d826a1f0a1bdccc91be50ad615a825901310c1e1838b97009629ca1bccb9d14e62e54061866886e715a430f875084130ce4336837a83972c3c53c812f1771059e5d08b9d0b322e6209fc25b03960de209ecd890d45025e1898095016201f4174809715761a0410480c90486096c46b87f1117e234c3cb813f0936118c0b34097812a0c4c29d837d081e04f404b42b78cce19ec33b837304562f9428a8bc88413082412286dd056e1c6a28cc4d109b61462342cb7f04422f92207c3130412091409e853d0e55082637a87450ece1dac1048726812f090c46b87f1012e2342189c40f0d0a090c46b83130fe11a1637a83130ed51a0e10e8229169a2e2c537851517091a06540822114d519f65bd82211791197633d865d0b720dca33dca81045628f232ec65d0396008c569437395b614545694045843a089c5588abf1472145455e4001800201141b9865d8092072c03486a1178d011653f8a7b0cba29f2000c00113c6295c5598b5716b601145aa46678452089c5218ae9156e2b8428ac667048a145233ccb4904422d7233bcab304562d72044c08901610dce33783728ceb2d2410f8ab2888702c400e8c05088604aa339ca6b043e28f227ac4f50bc20ab2337c0c7018629f2336c4f91a8d19ae2f286e08b7308ac0618a808aef09ec34845698aee0dce0648ad8808f089c27c8331159a28ec5628aa7046614dc6a384e506e6005c02385b90ca615a4568868d08420a342c1435786ae08a41138ace8cd313942ba461d8c3a2b6a32fc5d90aa10cc6198821d044e2ae227acc0309ea096432f405194e62e745ca8b9f17362e846ba85590b76106c3278c3900a1197e12d873b055e1cba27ac4f504b21ba22e9c135025a2cf227ac6e304b61ed209ec25b048a1bb4395813d0e45103e12d82450dda0c4c3954357958608ac5cf43319586087c5b9430794e62e745ca8afd09ca103c67d42678ba62c72128c199024a31320d0c2510cbd016e045805b194d062e40b83071259055e3ad825b12e5026667f87b0808f13d42e48550808b139401180c303e2157468c85751b2e195c327800b008e0114304862d187218a404c8267077e0f1c0d082c308c60cc41ab864702ae062a333c51504b6332a02dc08b0d2e05bc02d84b684a706bc404425184a2094c3a34665809201a232fc83b04ae1bf232ec55d000d18ee31d83d68cb71afc19c464381e205e2320c3bb0c7717ac40444bd8462072e024802700d217e4300890b0cae072c25e83728c6b13946924515809214140f8802709ca1452318c4e51b05145631185150486318a313c1b301b9187e56b8ad5074a2b6230ec59b15bd1866460879505862332305c5e5088917ee3a7892e80ab01543a045f781e2007a084c3d51bae13cc2a541078bee041c36f81090db1041e08281070ddd17de373873302061bca02ccb09160e2c2c5808059160517d66e8886487730ee438543e387c623e2150c2a105590ee644683b91129175e1018a8e8ae72e042118b0680b30e941da805881d703ac2eb44bb8bee15cc3dc405980b212bc25d89488827156c20945ed814a007a266c01d09d500d62738531067e12042b585ed099a19a42fa8034876f23dc47783b711e917be24d8491102517560a5801e8ba704b40f68574813f008c04f44bb8976063c22542a7858e35bc54f82a68b6f06b4614459191720914435458988be041c15c83030ed1128e2b182fc847b128c11e45878b0e162459b841b164116262028407164d161e5928b408b0b034c25b4143835a050a230c10508c2116a2bcc05d06cd15de55981f5147909be261826e8ae70adc02641ab861606aa22acc390a05114622a845108be1ef22b7cd5509a22a7a21ec1e71a220dda00dc01100350d0600881da80ef10f403b865f068114e628585268a6b12bc3aa403599a2003401a452f8b06131c5d8451b87ae0e8228cc279002a071a28bc4d1038d13fe22e887c892b04a4167405d80ba2b8a04bc495012d13ee255817689db06b40568145828a05da1a2c0930a720862112c21f068a08920d4c11b035107360e6850d19790efe28d84bd0a31005e00b83be8757005c1d544eb802e32ca001c0170005010e00b8042822f005c08b44e3802e1d22054c0170151051600b814489bb005c36944d5802e35c20a7c017029d050e00b814285b7005c16d44bf802e331225bc0170bdd12ae00b8bc2824b005c0924127802e049a254c0170b21007e00b801e894f005c26e446f9b8e2352209c5bb0a89068e0d1846e8803104c2004291865a0a42252c46d1685128e00b8b328943242448a4137858204da158c2b11bc9) (ReplayFast.packedGroup 6 0xc6c170848b017f0f3469e839e810b000418d820f003e0b8416e80b705da177419380850b660ab4106821d01fe10d409387b2810b177404a800106360b8410782dd016e0bb4227808501ee034c05f83ed07d21764156893d031a1c7c0a0811d11f2207c35e8940817f1774170820f05ba02dc05f85d908ed021607f812701090c9e2ee80950b0a044c07984310916113c2ec82ad127a063438f8141103e1b544d1414190160c9c247864711be1ff4489861502810dde05b837706f307d411d4377816e00046c8832486e70cc43e281cb86e608ac0e5437391da28ea198cb5306e608ac1984373959216645664229830608a2190caa704562c3a05fc127033203fc069843f07e20e5c05f8d3c82db0b840b6832086632ef45dc4287800213e464882871bc2173454f8330862f13e469c831686af07cc11b4331800213e40e38013062e00540088cab0aa208dc11c84db1abe06540c882790bca1b84175858b064612fc04b8312862f19b418b8d48865f0cbc198412f856a0adc3ce812f043e28ea198caf9043e2ab2197c63d0b36087c557431395a2087c5bc43098842107c5fb430795ee087c55542b796ea087c56442b5954e087c5794287850e1b44404428780021734336426783e631ba12cc5cd0649014602882530206205c12d86f084a71b9412d87c282cf059c028857b02ad090618a85df047f059c0c5805102ae001448f825b0e8508a6025837719f6193c12d8454844f000417682591646063210ec79307d2115a104c4d11ac5066e47c87a31202237402388fe831b1f6425089a483173774486412b803a04aa0c3c5370cbd059e3ac825b12e104fe0cc8479030e04ac07b8436812f025c09f876104b6265209fc13f04b6265c480413f8ec61cca04bcc11012e1db412d89a6820f086c0938088812f15f4608890504b61ce2048c2e101223522044c2e10331014647b825b0e61011e2a4829a808b041c12d87f907621eea000c0450002011c2f4823e808f011c022c0510bd20004022405180a200044128c3b0d3a05fa028c0011079011e0008840808b04240d0402183e218d2000c0210002014448d8345186e01142f4839b0ba1011602880211236000402284f3038e004c10c84d7040220dc292800904a5011600080510042246c1a28c37008a00cc0ff81c709a2086402385d1073620da023c00918b101160008021008a159c2f483d50ba101160108051008a07cc023867b0002246c1a28c370b3a0d5c41b85eb035e177c19c800903221794237837307ae0ecc6768ca318d634cc62981830c3a08ac2dc8266808f000430c8837035e177c0048312808b00840288c37056d008601084f9038e00cc0008051008a15842f480db0ba1011641b85df0481008600084f9038e004c296803300a230dc0f080210cd219cc30f85150cea01142a985e90ba2030406d83cf075e103a022c02100a2000427c81c7002614b461b86690c3e00cc33985150cea07cc00a8011106e177c19c855110b606340c782e909b615da010c00109f2071c009852d006634bc0288c37043a089c51c8aa5008a07cc1988287025a1e82000c05103c208bc0238001011213cc36181f70402071c642867b196219dc1ab80110042317c024859f105a18842ff8cf300d216e4554408980a2000404b85e10bd202241ab8ca50559025e044809703ea04fa04bc00100a202241ab820703a2025c058c66b1011025e0bf816704b2300a044c001008e08bc0288c3703c207cc0ff865d0ced0006044855f011207dc000813e8113014427c81c7006600041038089016207440e48047186e025c2b185e9040e07440e481e10bc219bc3ac87470e7a1bac2478378812f17a456185630bc215a437540898002025c27c81c70066081c0e881d5002634bc0238051186e078440480c10da2036c6c483991a920b9c32f83cd11220ad42868306800313e40e380330042011c1178051186e078410081f30112158c000408983e632c410084f9038e00cc0238c3718de18ec3208b5717a62f0428a8a7c808f1864044813f011201440238357065e07440b380090cd5059e4748907055e1ec2023c0470abe011c0fb8089027f196c63788088163158c06d4047808e17a42a68308808f022402380978bbe0822023c08909f2071c019820703a207546978051186e0c242ec82b5008d02260288c37040207cc0ff86670c3230dc028820103e607fc6378809008a177c3364051953e337c69d84d109e601446aa813f1576062c12982290d0a0224394859b17d208845c1408999be34ec54f84f309a201446aa813f1576062c129822909a600e42f581af0bbe0ce42f480b10112066c237801d18b20ba40b3809704f60a26635847a8453087411482891715094e2f085e50e05062e09f8a9f00a213cc004854b106d04fe54f84d100a235542798cdf186e07cc0ff86830d0a19f433c85150d01014654f84f309a2137c69d8cdf007230dc0f08d6d031602c409f82530bd2178431181f303ea074415680508c4708ec275895b032a06443218c2684a7062c54f8d6d007202c466f84df09e604fc129822f03c207cc0ff8cb10c8218ec5e98b5714fa0d84311413f827e18662f485db061104fe114818b1ada00e40588253153e062c11784f309be337c61b81e103e607fc65886410c76301c5468b63027e188a0c5ca9f1ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1412188be81ff096c122871c81df0b0419040d9842a085c009851680fb214c06c40519196096c122872a804b009405d807b00fa1be402885df0bca02d423780ef058e17ac07f80bf058207740b3846316a60244629828881ff1be416380010bbe0c5427c8d2f0aa2071c26d801504f635a415240ef80fa02ec000819b00a302ec2ef8050817f22d412d82450db902d63808736812f02d404b40518176179403e807b08de02ec37c8051058e17ac07f80010646009400e821d017e009403e8051186e03fc1d040bf876a02fc47b82c11169007601e8c851a660444268801d01de086417540978e6e22d40818db080a302ec2f5807b00fa1be401280bb02d20b2c04b812d03ba055c0c5822104a60144157849f0642113c1ad416980f601f4237812d03ba055c11083db04a5025e42d8096817f096c12280bf0e5615ec38c40ff817601ec37c82c7004a13e4697866d0aa2179403d846f071a03fc05a88cb0e6e15ec45a82c1062503fe19782b481b31cfc12188ba817f096c12286ed0e560d5439240b584b6091453b4097840e13e44b6407d80f6210405d81b300f600942f9800100fa0c540d385df01ae02cc05a80db07a60f346c485e5012e0b1c0e684bf08e6163447887b31999025e05d85e500f6000403e83150bbe05a203ec02501b60f4c05d85e5004a036c1da807b0bbe04b411081dd00fa0914467881b119901f64b887c307b625ca036c06d1bc62ba2036c21f04562e2a012c0bb004a01ec03686f9058e000403e8315017e34ec66f85e50bbe05cc6b9820703ae076401c80a7024a1a4434c8437012e04fc23785eb08fa100c10481570a7a255a03ec0bb004a000403d806d0df200e437d82c7040e01f406c80ff0bbe0c8a07fc337180a0a7c175406d817606cc012807b0002029405680ab1876135416382a703b201b42ef81d704a21754191406d8bbe0a94191827105b500966b98024808b011412287df0fba1ebc3d280050f5501160b8878c804b02ec2ef80bb0bca000407f80bb004a0c5411f402580f6000454f84cf01fe19fc66f86f91a7600e405d80d90032077c1038333180a06341b3806d088600941e48435012e01143c98b3e831b01ec23786f903c2062c096825302ae059c02885c5031903fe05d85df01fd05a6110816912e6247c486800512e105a61228591119e22f400288cc81ff06841e983b500f602ec2f280ad012a04b411080ff03ba05a43e2881b0f850776464824512d5068603d8001153e13446aa80bb0bca02b41918cdf118e04b40d0822103ba08443e185eb1b850886459824511ed08460ee8973121a25c415887c283bb01ec122899302061e520d0c0010ebe0baa0b8c7990f1e1e6c002879082db08fc18a8050825b1fbc1228816824306f4096822b153104760d68176817701ec41b4091959208ac5dc408581a603340cc407b810a02ec04886d100f502ee048808501761b442f481a08177021441280bb02390246042869d012102ee04281c48123024404285e9104a02140e28091810a047404880bb0acd0476042883c81230244042854f0381024633685e900020c74048820f010a0004192811d051e068208ec85b096a02dc0d680ad0476035c02b819903ba048427d40bb83420f5441e4085810a17a404280010176176c18e4107883a161a05ec5870842200a05dc0bd023a021405e823703a208e40ca82eb0992179c2f081c90176065c3688ca109ea0b3c28680b1089a05c207fc96f12ea23ec3e38475121d02f605e80850bd202142ed80850bc20214000816d063a0b7407f8207194a041a0b8c47b02e1041e15682330392000418e820f064a30dc2f3856707aa0f2c28680b11a76041c0b8c039153e0b6410641079a2a11ec6b58d3d073e05cc083416d810a0004192831d19be179c16e80ff040e07240e8823304da02c6156800105da05b412b87a7016105b63aa86e502da1d1c3ac86370e7905b639788f90e5a123c36f40ff83e603fc167410782da05c421b8441033102c6483892b125e0a6c3d840858002021408386d1016232ac0cdc5e5048104fe5bc8221177d04760fa8236820f021414380b119560d5c2f286d1000208e40ca80bb01b2177c19182eb18a604fa058c0850da21bfa042c001010a02c418a8107006607d408e4107810a00040588315017e05fc2f285df195608fa058c2110162081c05ec379016e02f42a040b1810a32ac10881f503a6041c5bb8287033602c410ec0510641066e0428233043a000209fc6e102ce2d4a083c233039217ac61b80010bca19640bf81b30b0a00e469d8a9f1ada02fc268801f05c2041c07b813f08ae100c21b820d03361eec1608958843b00f419b8c468423021419a80008263174c5268131153108265de8370837b23b451a8131147d06365278b29164e08a45a24141884a16aa08ec1c709a2133410d40ff869e0aa2042c6ff000202dc1bc8377010a0c646be80bf84122a7a042c377016e0de461b828700020c6c1088085007a00e40de80d701b606d41338207039207540e884a70bb20ab419080bf089e172c1b940bf855a0ed4000831b05c2089c3b783eb017d0216000831b041e0ddc05b8379186e0a1c0e384fd18de07240f981d103a6007c04280d701b606d408e80ff0b660ab41b940ff80020c6c17085f305ba036c08e80ff0bb2332208ec0f30002) (ReplayFast.packedGroup 6 0x4340b5805d003d08562278119040e148c00080ba83b311440ec4119842a000408c85eb0c2d08562f3811881eb03d413c420b89e614e208ccc95042a046410681c082330464105879280cb1f04032875484172a3c26581be83fb082c0fe421582320854105c2bd04161e820eec1dd057a1e2415f877a842b04640fec1fd1085084605b8dcc84170af415f87c481f303e41744119823216ca0efcccf03bd08265ef8bdd0aae2f42083c4cf18e502f605e8587083e041a0fec83905821dda07ac0f901ea06620efc7ad063d07764178db90ee507666ae87ba83af112c05f41cd8002225a037c5bf02be01ba0e5c4051815033e0ce8460808b011406741bd88320c220ddc00118b506860008268833700041324123824612920c6c2dd09a613446a5821a8077009c01d418b87f60ec20b8c5b5112505b65eb8bc108422c520b4cc7100222e8a0a9c29102a5055e09282a482a7246449841078812041c5fa414f97122a6c60c8bf91ac22daa09fc2c1127104ee15d82b90f9904c615c87c4825f113c6f7412d9a2e321c13e412b8092141422341278462089205ec803017a31b42c341218fee23a418588fa80c3049c21f80608143028443540dd9102037405840cf819e1f8c44541098f022264435889508ea217a07fc78110d604ec44a40fb864a16dc18e40ef911e376c44a40dd8fca0c0c42f40d98afa169427f40cf860a0c0c3f640bf8f02116444a40bb9ba6226205acccf07ea054a058c8811646225200ec01d021102a621585ef1032124c4b44071933e01c204bc8e51a3102460e081bf099e0d02044c3e1176901ee16f82a880870184021406d98be0d8c008846d0f6d014666f80da808b0c04186830f101d0076022812d01120072022c01d01a21b0c6b2401d923a324400e403382860c9200ec01d123900be16d8d7c803b1b0c6d14001808a01b400e81f7046e00cc000801d00a200bc38185e500f501b6000802f0066014418b880880a300742af80338066011608c801c806700cc03685eb186e007402881f7196200bc022851a80fb108c6724033803a00cc00e820100a20114017801d000213cc36181f7190a01b465585df01321b840b6832080db0114017880880a300743618045005e1c0c2f2801d0402011401780bf00da11bc381801d000213cc0fb8c850122177c18a8051016a036407f857b0582001409f807d18a60a8a048c02f017e02d404b80ee80db0074100801d03ee0262022c01d0d86179c2f4801d040201b4652801d0a46011423d843b012201b4117851d03c200bc0fb823b196232dc15680b10cc22e9c1158ac6808b00741008091003a147c0548c85008902a601787b104ae1b92036c5e900d9011602281ca80db1744017c01d0d8601b4054817f017600bc41e40a9815202ec01785e5106502a605d802f015102ee1ea806d003a02be36180da815314ac00e406d803a29d4017c02f00f20072022c1bd045604c2017c02f015217ac000801d017600bc2f2806d00f6054406e81b30bbe033c18a821709e61b0c0fb81c71b120a9c057804508fa1e4c0978121060d03760bf81fd18dd033e01785df00020c8c00e80bb00da17940a881b309e61b0c0fb81c70a4a362406b82a7002a13646e68c9c817717a401740a98402007204ccd6f153d024600e80898a3e2a7a03dc4450b9a216a017c01d005e07dc6374071816612fa017c02f106d00fe1e9803e80db324c00e40338a422a7a017c02f015a055c000402f923a1b0c00e40258112069a00ec0250d3a04ac012802f003a159c1da81ff03ea00cc2f085e900f61ca42f38169004a018c03d800105da316436684dd106a03ec305402f80020074048801d0bb600746d1801d000201c400e806d0bce00bc012807300f606b41ef85e90ac6128c06e80b30a5a02a422584490a1a0b6c1bf83e90f2607fc04c40a980f606b406e80b30a5a007403685e7005e009422b81ff1b6a026604c82b6812317a42ed8d9c80db00742ed801d1b460074000806d00e317a4192406d805e00742f38563028611f2017c5e1003b007403d85e5106d007600e807b0d8a01c200ec07b003a17ac41b401d81520094039802f025601ec00080bb03ea350c26884d309fa053c06780910e9a32f41518db508ae211407a806d199a09ec2cd8315003a23e41458306812302441988dec819f01ec0008245019e0ed40b88cbd0546115c422806d0ab22b9410f8b86829f00946a184cf03ea02a4095802f00e602ec031844f08f632f40a783b503161d340c689a5122e1f720c6c0251a8613f43a68b530bbe01ec6db8220831700940fa80a908f632f401780730176350c267814f076a09140b8c07b03161e520a7c47b036635dc17e86270fb60b6c0dd8cc90899033e17e8627127e0b6c3c98b4308ad032e66482da80e301ec6df402f805e01c42ef80ba81532314012402f804a00bc00086fb18b21d04105869e80e30094017812b000201c406780d1019607fc05d85eb1a86053c19180a3075602a422b847b041a24fc3a6414f804a05c406580cf00e200bc0a782eb033203d42f6418b804a018c03d81dd117203ec466417180f615ba0b3c0a5024d04ae6488024803300640954025804a17a403d81670ba105a639082571b95059e012891d015a00946d180250bd200046a8802482af176c192412d87aa152c6e740ff81fe)) (q (ReplayFast.packedGroup 6 0x94017803903e60784060803307f6018419681b30bca0b1c2f585df18de30dc0e384d109a6355407a82e5010a00b40a18224810b00041e680a2805b0d84128812b034200b40c1827880c300cc012802f03e6018401c81c709a2231c00e8c6f1aaa01ec0a180010bea201c17482f9060621da03dc001003a0d8444b4061804a00bc01c81f3019a034c0308c37038e134403d823509a600040428045033e0f946c38c28810b007400085f5025203041288103015a201a030c0250b9d00ce017803903e6030401985e50bd6177c6378c37038e13446aa847d010900ce012802f007207cc01988c70b9e07e461b81c709a20114030807b98de3552030c01d018203740b68c2503160942019c025005e07cc67285cf07a602b402280dd044e00041574025805e00e46b9807b00c2009421c8437006606cc2f285eb0196037a012c0610fa2231c03d802f153e13446b980391b3a06cc32c80df004a1f6c16d80ad180a0c8c1cb8381016a0fc4667406180f600bc6b9803903e6033406980ef087210dc07b8d9d0bca0182002c85f113621ac002887880c30334052801f00c22442077c02f076a01ec0f98d9d0bca0b1c6d685eb153e13446b9801d018200043c1827718de3554097814f062a304409b40dd803a0932051c01d19360422042c793048901ee0178a9f09a613446b9803903e631bc6aa8085087210dc03d88c70bba0cd405680a508e203f42ec82db003e018423d407b8b5e01ea042c0850bba03742ee80ee810b00bc54f84d103e631bc6aa84d30072176403dc335059e02140c9807a810b021414e8125014611c2077c5d908f9037600e800101de24fc44b40bd858e06f2017cc3701b60f4c1da8001005e17941638108805f036c1e9811d017a10e4227802f0556000406d83b501b904a6000801d1b81047661b8335017a10e406d84b9089e0bb406d83b503e60aac6378128817b362408e80bc825f0304145878304ee30440a74129803a00045348880817b036c67285f31b1207cc00e82df034e13e40e38011017a06cc2f285eb0bbe1f6c42d8385091a0d9c09780a902c102f600e80db19ca069c27c81c7002202f416f83b50be60aac09485d910b601141e983cd06ce090c22581d8825333940d384f9038e004c05e82df03e60aac16780db04a60f4c094425398de14b2094c0db076a362406082e902521ecc0a782430fd6094c2be82ee834f02f416f8ce50be636240f9825903661794163817f0bd6177c06b82631b9a14640d3426381b60ed46c480c100020ba413b8783050e0a2c2bf814e84b302f416f8ce503e600742e7804504c609360008883114231bc126884e8487098c12140bd85c202f419a8258817b036c1e982df03e60cd405e41bd8002042205ec79305da036c67283b50be6362415580c1059e0c6c1548c6f05ba02f40a783f507ee32e424683a9003a000414482bd037a2cea05ec2ed017a090a16fc5af05bd0b862f280f885bf36b406d42bd803a1e1c45388ad106a221a15cc1f31875069e17381a6856f0004447424384862552158caef16ca10345af4289800217d444e82890562220a144c28911061f9c1818860856b30446c58866855f0abc24c84970fd90ac615d8da91159017e02f801e855f22ac24e87e8825704ac5e442a7954207945b742a589ce342a095cbc714f62d540958b7a8547000430b429f90ba208412f8864852325c440b8dbb12d503e62ec832481eb03d46e680f884e309c40f881e714c10a3e6408710851721b445188a510c2001443d428991062c8c44f42798c560d4a11cca7f03ca2d6a03bcbdb17262f645e6807716b105865fb8a951826305459c8b6702c2108413c4229845208e2095c1e5025509e6013827880c30044030412b8ab204aa036c50900d900d6203803484f3141421e40d988ba0362010c027004104de00087bb11421f9c451889f10c204dc436427790ce09dc3c5415d82b6057c0ae8aa684ef22c443a84751155043e087810d003d03e613c80f904ed0a1e47c88670ef61f8443088591822033a0adcafd1736056c561427b846e1c0a110c221150909d65dd8b99051a2c22134c43104d20fe2138ca9d03ca2db2021c043091501760b7805c84db16c4100852a84d32eb421c426783ce07c45334265887210c40798c5484c70fec089836a84b715743ab402f9b1200bc351403b801600ea12bc8f711d2098c398425391c623a417987f684a32bd45898b1b14923584576424b892a11da076cd3318aa03b4154424591e2053a121cb23124d00be086810f005d04561208115024a03c4154422585fe08944008818844b0c4417c8920825304a41128c4e8483004c66e423f991609d2114c2f7047d072e0e58228847f2fcc2038c00847330745fd840b181908ae2358be284432a4c54184071511072e1fe81cb083608820e5c3fd03962fe2114c3ef08022ff41ff8c0e844f0cac58c422587ee34ac34c4221880e2fba10bc2170a85087e000824a842b00546cf40259b9a009204cc5e70bc202620feccf90f0104c62fd8de7026223e204cc21f0132081c0fe40998aca026410f8215003a088423d8cbd0bd20ab2110ca8b00021c2a04cc09903fa087e110855f043e08861038a55024300044134045808a0482021c193032a010a10fc5650742026453a421d8056343210dc5331a19085e63b835080bb) (q (ReplayFast.packedGroup 6 0x1a45578395168e156400080f300ae1d5a037c391166101a65a28095018601a45a3838f00c6015c59880db04b501a62ac84e10186008c04a800100c6015c0968b2b0706036c3ab40578aa601e45278057168e00040468aaf0046030c0348b450ace13840108b27070604b4595406980ae2d1c000808d155e01e452780c300d22c9c274806f014f00ec6cb406f80f2293c0f68937162101a65a080a7166201a403c8a4f011a2abc02b8b47073a01bc1168afb151e0d140fb80d280df01e4527804100ae2d1c034808d155e030c2a9800100de029458f80a70bb60e74598801d0c0a186c0d0832d019a037c2578b3f00fa03f45888ba303be1cd40c482bb0ec9037e0538b31011a01e45278aaf0186154c3028629078d033602b8b470aa6000430486b50a8a18143148079149e023455780c308fe12441e283a30a1a34f4578812715f5029e034804100f2293c0468aaf0186008c0008057168e00742a9838307960f445a08b2b171a020c2988d17014a180c30286091886186c35a837503421514248828e80d301e45278b29009601040468aaf0186008c000806916620e0c0528d01165501a603c8a4f1652012c020808d155e030c011800100ae2d1c2a98b41014a01a42fe86710c0e31d41e387d309361512052c1e11745023603c8a4f014a0e4459880c9003a2d04046807d167e179c29a408d814a0e445a08079149e2cc4064808d1656000400e8b37090e120438740a580ae2d1c0468b2b0a62000403c8a4f0aa62c9c01380f8811f0084593408d80ae02341c38566811b00e4279838b014a070a02bc00100f2293c00e8057185e2cc202bc05707262aba02bc079149e007402b40798d3a00040fa8af100f22bec11b8d0880f301e40ff8b110002023c44b85e90bc2087c652808c811f1b0c5a2855919222d1a03cc1f500021b0c5a2801d18de212c44b85df0ab219b45a3405d83c21a7202dcb3100c607dc578800101921b6c06d8c6f19861de41188afa80af00042d1404f9886310402583a504de0d72002cc8509a200145bb8d5500b605cc0b58d63006e13ac07882e6800b00040b481731876013c2f2803701ce023c5608cdf0b9e001444c404f80ba05a461d804f03e6015c078810d046e033406f824a80af00dc0278c3b03e608f410f404f958230dc66f8079190a134c0b48173009e30ec6b7814f01d235140b5816f00ae01742e78037017204c42f080a7021e000412b82f1033e051c11082290456106c0108be8814f029c0b4414f82e6322a074c5cf0002067c0a9404f99be30ec03c804f0ace07d413d405d82d205bc0b9816b02ae321403c8c3b158200dc02e81ff03ea1a7c0d785b3041a029c25585f705410176560816902e6055c6428079186e00dc02e814f0b66083466c81cb035e03a20a7cc3b00ba05a40538ac119be05cc2e78c8509a601e461b803702be33640b081cb029e0b1c000828a80bb05a40538ac102e605bc0b58c8509a601e461d8c37006e3224087805d00ae0584103823d043e17ac05385e9058e2b741348149077606f20abc15702d3085462a4157889e321426984cf00f230ec61b8ac1006e05ac0b780a702c2055c0d88387079212342bc8add04d2114a0b0c5b303e60b2c11b80cc82bf05cc01b83e51a56023c64b826900ba32e20abc0a7006e1e4c02e82d881cf0b1c0d780e71a660b1c0ab4153973a2e545cf802114e5053e16782d303e604520a3cb95172209fc5e540b5803a02d20a1c42d0e19023e0a3823f05c5006e00d82d280330064047413f986e029209dc1e5191904de0fb8538825f13bc67e40998a5631a404c412b80961b3a092c559037104760fb81688223031411685c30d9d00860138020820708045d140fd89e608042848d1e81f313a410b40218ab2138400080210986085a07ac0010ad903ce00e889681df07fc02340ed84ce2dc2074c7bb01d204ec09f40e991f20b0c47540e59b7a118c2d240a58402029206fc5e70e0503760af87e481a732c45c640cd8bc21c0a065c69d01bd02e62138cd8816b221c00e80e8815301cc16d84a901160dba052c1f70406026202dc23300b5028e2df8546810b0a14072407b912e1c2c1de889480ef366c1534061847207c40f38a56808f0094697801b80f6006c03081ad1b1205ea00dc06101b60f3402380250226006c62a812306ca03cc0308d3303e601ec2f28077070616bc13240779b12044c2e780a507f6028c24482e702a602a403b407b808e1764012807b1752018402385e5063a00f46a981c700e233641cf84d10482347203dc2e1008d018602385e5004a02b403080f90b9e0114352807a808f011c352802480c300dc056806080e317cc6c481ad00e235f2023c0251a5e021402382c70167036c1da83d3037902961e983a1085e00fa051c42f073d011e01281f3007a0b3c08a8025059e07cc04285f31b12011c0764085804a04041558037014a02b404281b3058e311c0888d4f032e02dc05c80cd0bd6071c26784d11aaa02cc2ef82e5003a2e9416c837b044a028c104829081670cd404240a3803a0f8c46d83b711ea06a43d04085815a009401b80850fa2353c16781f3055102160568025006e018606680d3188d011e4cf8d7d0166043a012c201004900b6000802c806722644358881091e1e02016c01d10d6226444a8781008e225a012c02f19be) (ReplayFast.packedGroup 6 0x1a5434d86c10c7e1dec2e3877f05961e0c3c485930be1019e3b9882b1b0a208a030c2ab00c2221441582cb058e22a4437800d10c50186324877480af13840058638807f08bc01f403780020a7a018c205006200dc06b40518a56002a014c001109a1c2c1278896802b07b40f18a448027126c0d5400d8afa033a005c1e10d3a0784000808f011a00ac04080930016079c0068c2300ee156419d8d290c9a086c52d80e114a235fc64a81c118ba2914076818d05aa0214529400d8016023c040808d0002018469880770ab20cec3288c750a8a16fc138400b81260204046808f03c2004c0058c2314c9002e0308a630056025400081e10676193432b890b0c1a182402880ed1906334c525880d002a00a404e800b001a091c130810b043a0a042618a71039e0a4c61640518676194463a86530d1a195c304864d121600ac00081e100ce015c1ac8bb10506292c1308249098629c45d5809b09a6002c3d48293039d004e0498a630102023404781e1184601dc19d864d187a038414c8a6d1afe32540e081bf09a206340098d2300a1024e0f08093192a03b2049c1f103ca023c0468081018631f4577800103c2024c030805718462dba02bc28d0b7a015a049c02b18462dbc19d864d0cae03843048cf11a2e2d2c5b08c5d05aa0b740428b4e8103023c0f0809303da07c40f28a5501022bbc01e8c8301da10542058b6901722d92040c34b0202108420b82b101da02045b44093811e024c53181e314aa025c5258421082e10340768a9701022a4204bc1e1007a320c076841508162a5c05c8a908127023c0f081ef03ce29540498a45007a320c07684150816297c05c8a5c8127108420b840d01da297c0408a5c811f078404781f103ca2a3c5af408f83c2023c0f38a8f14b1023e0f08a8f150d023604681e1011e30ec520408f811a07840f38c3b146d02360f08c3b156902062b8814080bf328c091805e80fb10a40074079809204ea037c001010101b60fb8a7480d7030404b83c3095a0e8c013404b818607940258d570255012e025850703ca34da034c559018604b2033c5bd09ce14ba02bc057098e0a9202dc01d0e15015e27385830d760cea028ca4b14e20214551404f80020974413404d89d209f2023c4e50a0500fe196802e802f007400b402f843e00746e24017805e005c01f402f992214dc1088047009a00bc0c785cd01f501360d9802e808f19b42ef866d0a6e08440278017009a011c01781ad0bb20ab466f8c8f007a30dc21c879304ea016a023c0470599013e33685df0a9e14dc0278017047607440c382d3023100be1f980d6802f014400b81b500ae02dc0268d4709ee0f4c0c0862f019602a42f183490156052c07b8c3f033210dc017847880a3177400bc0510cda019c02b80b7047601a40bf85f30a9e0f3400b82a280d30e4c028c05100cf19b402b869d016e08ec0e881c90bb200b200bc1d50bb2143400b847d08f60f9c226405b855a1fdc0ae815b1596056458540578a6e013e10c8013191d01362e4866c805f059c17e4027803a000464d400f811a00bc5a38027168a003c047402780ae1b0c527802703c207941058af0804f1b0c5278001001e2c9c0178b4709d2009c55780c3014d009e2798027001e2c9c0178b4709d20d4432b86010d5e1b0c527804d167e009c0fb820115e207a45884027801e2c9c013808c809b00bc5a3800f164e015c03c8a4f009e0134578404f80f2293c0f2800f164e00bc5a3844f00f2293c0278b4509e601242748d9701862a7c557404f809213a46ba81eb0a0a19346cb806b068e242c0d2845b197d01360108b45008313cc09b402f99be010403c8a4f00022abc0618c23040200bc38540419846337c557804100f2000402b81f7009a2bec33685cd163e05f406e8b40809b2bc45278aaf01862c440f6800f097a2c9a020cb4500f2293c58881ed0002003c5938041155e030c021c4e5014d01060078b2700f2293c5a284e5162207b46ba86570c9e18b461c83931662157406481a1077e0b0c2ba400f80d201040528043071e2d1c1c18b2b0a620cfc0348391155e020c3618a4f00462d044f089df00da2ca4025804f00b601bc58881f709822bc400080c306d2345c1d386030c0a242c621800f044601346688d0700ce0a5414b848502660d0a036c0690d86293c0218391155e008c1c18b2b071e2d1c27880570a12149c292820103ee2c4457880490002030c1b48d17074618140368223167e04d4033406f80860e3c5a38383165614c419f806907222abc04186c3149e008c5a089e113be012c0278b1100b607dc57881b70a0e0004061812d1a2e1554301890b1886003c194804d19a2341c08f8595052a120c24280ea80b701045d18068809f010408180688087010c59f8b3100d21b0c5278a8f0402013c5888b47026a016a027c6c3149e08042ad806e808701a42d68b31019a2c4403486c3149e13c402b852b0a4a05440f085090a162ca4578804b009e2d1c069838b155e031436781110bf22bec62080931a820e8c1c0804100fa010a069cb2916622cac1d68d4d074a198c25d894c809f01a43618a4f00ae13c429285091652012c29581e1072a0e24557804f16550336034805704d901a6034808d80f2293a027c083004603140278bec80df2cfc02b837d162101a60348aaf011a0324037408d968a)))) (q (q (ReplayFast.packedGroup 6 0x3e0038b050726012401a8aff16162c3c0038b0500020e1c581803f008e14c457f84e9188a028c2dd8afd009e003a023c6b30caa1b0c2328a46807f001c5828b0d0ab2008401f8a470d5a034403a8c390016011c02a8b00809300d457f8b0b161e01245868007160a0e1c581853100021b0c523864b0b7634ec0074049961600d457f8b0908222c3c274834d0ca231d401fc007160a00042ac804c806b001c1c88b04800f001c57f803f154e00d41c58b02806b001c57f804909e200fc5538991000e2bfc01a8b070852003c585803f154e0e5458785bb009213c42b9804b161212bc02883a51602142429285e30bb225ba028c00715fe00d45838429001e2c2c01f8aa7072a2c3c02886290d5a019a028c00715fe00fc5538b0b009200d42b98b09095e0e540718b0e806b2c2c01f8aa7000e2bfc0248035001e050c58484af09020f641b684f1072a2c3c02580510a1214942f184870ab62682028c36d076a0eb402c404b96162c242578049000e2bfc00e813f0bce175c5238065107d00d6585848107b20fec1b6800715fe0124278803f154e15ac1ca8b0f0a62139c2dd8035090e012c2a9813f0a7e14a435885970b01012e29285d912d100d6024803f154e001c57f85010a1600d40db8aea8093001c57f83b500a100fe0038aff076a014401f8a47000e175c57f403f800e2bfc0248389007e2c341da8095015e0314587855b000e2bfc1da8a8f00e21d5a024cb03007e2c340038aff009204fc54740498002020c04f8605044600fc58680c500c60104575801500921b3a01fc00715fe0ed4287803e800f001c025855d1619012e0258b0f19be00040258b0f1922291c55380c5076a02bc385404b8ab6001e0258a4700ae2c3c1a5801b0d8607d40038b0c8097015c587804b154e03240108079161a01b457540578096337c553404b80c2291c0628057161a00ac04a83b501b6012c580806f15e601ac587808900f20e8c6d78aea80df01bc117823115d607dc6e4406b80020212025c061148e015c58683b5012a036c00080c500d62c3c0258af3010b02142ed8712809701845238057161a01bc025822f023a2baa042c66d027e006a035c09506960ed429d83a080c302541a583b519220e8202bc0611922015c5874061948e0314021c00103e2010a02bcdf50a76193c31484e50a1e01ac1da856700c1001e57f85570a1e2bac2828007154e002c318400795d6141457f85570a1e002c02b80070d4e08bc1188c7515e606ec045835e806b0e2c5858035160502063618b0c809b01341c38b0280bb078402d8aff00562c3c58681f5024a2baa02dcb0d161e13841c18b03161614c434e81e119ca07d457585590376141435586ad188630e46838513160e3194211800f0b322c22028c03f148e017401f8a47161a2c142ae805100b6159c040838b00c22a9a040cb0f09c22c142ae8001160614c416b8c7f0d5a2c0461c83dd1b0207d45754061818e1d5a02dcb0d160a15740008395154e031c02d875680a32c3400e80f5160900fe5868b05007e159c07a403f961a2c1406481f10aba00041ca8389154e2c0c041809f0c0a186c0cd803f0341013e2d4804f0b96041a027c12f027e021a00dc04f0bca000441380510002021413087050db60214028800104c2013c00d8051011e000404282610e22154c1e082bf0a2215ec03d80e480a3023c042804f0002177c040825500a20924428885510ae1444162884707b615ec3f2802501c9014602780510bbe0004418808f105620bc042808104aa1a7408c844f03660ce417681dd1042127c5db87e500c220a2028c69d009e071404982ab011e0214000825501220144417882b1afe2084231804f0bbe0004418869d0b421f94056813c81270cd40274051810a154c028408f8bd6013a042c085039902360008780810b17a402740818d3a0714027c04f003a0a8a00ac015148e079457540778bc217a40984071827e159a00bc0170da1019e000841280c302b40384031822606b401840378f022264435829b1129009e22781d6804b1844013401b8bbe1c5a006c2ab00020034012819d020a006c38887750932117c25881850d2a1a4c30786130272059401b88c30e1100de15580010bca0b1c38a86f70e0a07c406c401b804a04140aa8067003a0094082819d001a0fec1558001006e01dc0f082c908ce1e0c6ef84990962162434a869300c2183c30984b3012a04e40318d89003501de0068037003a009400080770b12220203bc0011056229c12f88848037055408282ed00ce0fec0008045006e16240d1887705d20b9c00b82730bb2163c00d4037803a00dc2338cda80cf0fec00085e50bbe044c2c682b5001d009600682ab00021e1436d801d0f0e00942f282c70f121dcc040877a804b000400e87870efe04a412f84670ee500361558001001a019c01280770db5020628880d880ef000400e878704be1dfc2f282d0804b0004155800d00ce1a740128711003a229c12f8249110a21440bf82b918dd0096082819d00021dd424c845f030a046c25887070d260074309887102c6097c124809510d205fc424400d8556000403b800d0eea117c08d8859093e162443a85df10d10036000871110de000400e83fb02aa044c431800d11520b2c6ef8c6f00a6169c012407780021e14000877d09320fec155800111b2) (ReplayFast.packedGroup 5 0x3e00082ab0016003c00980110fc9004e009885d07b61dfa008c00b00360b3c0e88237001a000c19e81970552252c0c88195002200140bb401180360cf40e884e3007a0452007c01b00160b3c006833d0322065400182ab0002222c3c5883508c60bb4022800f000b00140bc400f8002000c38b878b032206540ba810109c631ec2c6800f018611f4573400d8bb6001a005c0bd0035001e001801b0002001c16582c700f60422003c8090007006c2338c6f0392000c003802c8007176400140078bba000e00d80070bd6000c63781c908ce00b2003c003003631bc0e48467005a369c0018001011a006c233887318de074c0e486d1016e005c00e86c300e6014c44b8881113600cc016893d05da0bd402281b501a221e408b820f0015000e00087810bc6000c00d8c6f03a61b4405b800d0c4a36ac25b803909da0e4400680b70006006c6d58d6d18de074c36880070072007c07b84b7002210ca006c019000e000c0d6800d031e006c6378467002900460038003001a006c2f284670002113c00840158bca00041e6850d002900660038003035a00340c7801b0bca31bc23380db1ada000401c805f002b009c008c1fd008a02c2006cc6f00020ed406d8d6d076a007464d807f0156017a001c00318de014c00d86c30bca119c00b800101e607f449e400398de014c00d86c300c6001c2f281d50da2119c00083b501aa000c2548123017e07f407f40038032084c2368002800f02dc0188006801730fc25b84a901ad001e15b800b0036179463781d308ce005c00080151b261f94082800d1b4e00043f281050bca001c010400d803607ec008400781820004597800d03fa001a010c01d114e221c45780b508be1b2200ac01b0bca007400086c300e6014c44b81fd000e24f408280d501a205143f240118002001c1598d208017000400d846710d5002600488c500160b1c16580ef1a7602ca005c937118a06fc0e08c3b0022133c0bf81db00160482007c2b51b41000e00185b2800f003c5538b0b000e2c14000801500422c3c1c18b03010614c401185d719ca291c04f86030c12310c35a8d07098a01f45834023800e2c141c18b03161e0004586805b09c2291c0118068804300d400ac00f154e001c5828aff0042324452380c300862c342b08041001e2a9c00080211922291c57f8007160a0e145818083013e181411180c300562bac00a866480432bfc587803b03c200fc58680210d3a291a01fc4f30076078436b84f303c2005404c85e1008100ee57f8b0f09d2003c5538001007e291c061803b191900fe0408b0f001e2a9c0038b050a1e0084523805d0d3900d6003838f1609)) (q (ReplayFast.packedGroup 3 0x17a400285eb00022252005cdbd0d261a3c34a86c10582118c17d857b0b82156407240058bca002c25683bb000200a43c08899000a32ac050400b800200a465885eb00f617940e4801b000200a40e88036800f17840034003800600ba003c5e7000217a4440800700ee2ebc42f889b112a02ec0b88001003a21fc05881490771001e00087e51132226c42f878107b6179c44a4005800200144548007055617a4444800b01762c8a005c0010bb622c42f484691111001600d800100160b3c0e8833d046e065c006800f1156218c3c28885198e191431982a904d6252c0a68db30036002c1678003067a06440ca80051855) (q (ReplayFast.packedGroup 1 0x225c3c0889b1132225400387e5062a217c43c80250015001e00087810bd622542f288990bbe226c1ed885e800b001c40480050035001e2ed8006800b) (ReplayFast.packedGroup 0 0xa00040048002800300140018005003a00042ef85e50bd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18794 : (runProg 6 (evenMask 217) (s18794,get4 s18794 0) p18794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h110 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5128 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1011 82),Z6563,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2139,Z7767,Z2139,Z2139⟩,Z3359⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1294,Z6837,Z1294,Z1294⟩,Z2300,Z3725⟩,⟨⟨Z459,(R Z5569 u90 90),Z459,Z459⟩,⟨Z1511,Z7109,Z1511,Z1511⟩,Z2594,Z4782⟩,⟨⟨(R u15 Z727 15),Z5825,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z7442,Z1923,Z1923⟩,Z2986,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5194 u86 86) u90 90),Z35,Z35⟩,⟨(R u24 Z1080 24),(R Z6675 u110 110),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2156,Z3505⟩,⟨⟨(R Z273 u38 38),(R Z5400 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1388 u95 95),Z6881,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2370 u38 38),Z3771⟩,⟨⟨(R u79 Z550 79),(R (R Z5671 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1550 u86 86),Z7131,(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2688,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),Z5863,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1976 102) u110 110),Z7642,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R Z3094 u64 64),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5274 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1184 24),Z6728,(R u24 Z1184 24),(R u24 Z1184 24)⟩,Z2219,Z3614⟩,⟨⟨Z353,(R (R Z5454 u36 36) u100 100),Z353,Z353⟩,⟨Z1410,Z6944,Z1410,Z1410⟩,(R u49 Z2513 49),Z3860⟩,⟨⟨(R u15 Z622 15),Z5750,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7169 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2775,Z4836⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z6067,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7690,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R Z3199 u64 64),(R (R (R Z5017 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5333 u86 86) u90 90),Z139,Z139⟩,⟨(R u24 Z1201 24),(R Z6775 u110 110),(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2258,Z3649⟩,⟨⟨(R Z405 u88 88),(R Z5519 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1481,Z6999,Z1481,Z1481⟩,(R u49 Z2542 49),(R Z4738 u76 76)⟩,⟨⟨Z692,(R (R Z5777 u36 36) u100 100),Z692,Z692⟩,⟨Z1808,Z7374,Z1808,Z1808⟩,Z2897,Z4887⟩,⟨⟨Z970,Z6167,Z970,Z970⟩,⟨Z2108,Z7726,Z2108,Z2108⟩,(R u128 (R u127 Z3295 127) 128),(R (R Z5074 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5141,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z6595,Z1025,Z1025⟩,⟨Z2143,(R Z7833 u110 110),Z2143,Z2143⟩,Z3380⟩,⟨⟨(R u65 Z225 65),(R Z5371 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1301,Z6847,Z1301,Z1301⟩,(R (R Z2343 u110 110) u111 111),Z3742⟩,⟨⟨Z478,Z5605,Z478,Z478⟩,⟨Z1515,Z7113,Z1515,Z1515⟩,(R u113 Z2623 113),(R Z4788 u86 86)⟩,⟨⟨(R u15 Z737 15),Z5834,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1956 102),Z7482,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3012,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5201 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1091 24),(R Z6691 u110 110),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2170,Z3546⟩,⟨⟨Z284,(R Z5413 u86 86),Z284,Z284⟩,⟨(R (R Z1393 u95 95) u123 123),Z6890,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u63 (R u15 Z2420 15) 63),Z3799⟩,⟨⟨(R u79 Z557 79),(R (R Z5712 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7144,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2697 u100 100),Z4811⟩,⟨⟨(R u15 Z765 15),Z5955,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,Z7662,Z2004,Z2004⟩,Z3111,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5314 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1189 24),Z6737,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R (R Z2238 u111 111) u123 123),Z3619⟩,⟨⟨(R u24 Z372 24),(R (R Z5469 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1429,Z6977,Z1429,Z1429⟩,(R u49 Z2521 49),Z3866⟩,⟨⟨(R u79 Z648 79),(R (R Z5764 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2779 u38 38),Z4852⟩,⟨⟨Z917,(R Z6087 u110 110),Z917,Z917⟩,⟨(R u102 Z2058 102),Z7695,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u128 Z3214 128),(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5341 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1208 24),Z6781,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R Z2267 u36 36),Z3665⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1497 u95 95) u125 125),Z7034,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u49 Z2547 49),(R Z4748 u76 76)⟩,⟨⟨Z697,(R (R Z5782 u36 36) u100 100),Z697,Z697⟩,⟨(R Z1815 u100 100),Z7389,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2912,Z4901⟩,⟨⟨Z978,Z6331,Z978,Z978⟩,⟨Z2113,Z7732,Z2113,Z2113⟩,(R u128 (R u127 Z3299 127) 128),(R Z5084 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5149 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,(R Z6615 u110 110),Z1064,Z1064⟩,⟨Z2147,Z7841,Z2147,Z2147⟩,Z3437⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6871,Z1311,Z1311⟩,Z2351,Z3756⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5640,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1519,Z7117,Z1519,Z1519⟩,Z2665,(R Z4795 u86 86)⟩,⟨⟨(R u79 Z744 79),Z5843,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1963 102),Z7578,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z3017 u90 90),(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5207 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1130 24),Z6707,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R Z2183 u110 110),Z3563⟩,⟨⟨(R Z294 u86 86),(R Z5417 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1398,Z6917,Z1398,Z1398⟩,Z2476,Z3814⟩,⟨⟨Z581,(R (R Z5716 u36 36) u100 100),Z581,Z581⟩,⟨(R Z1629 u64 64),Z7157,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2706 49),(R (R (R Z4816 u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z788 79),Z6011,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2028 u111 111) u119 119),Z7673,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3117,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5323 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1193 24),Z6764,(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2243,Z3635⟩,⟨⟨Z392,Z5500,Z392,Z392⟩,⟨(R (R Z1444 u76 76) u90 90),Z6981,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2526 113),Z3875⟩,⟨⟨(R u79 Z659 79),(R (R Z5768 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7338,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2801 u86 86),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z948,Z6131,Z948,Z948⟩,⟨(R u102 Z2070 102),Z7713,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u63 Z3237 63),(R Z5043 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z5349 u86 86),Z173,Z173⟩,⟨Z1273,Z6815,Z1273,Z1273⟩,Z2280,Z3691⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1502,Z7067,Z1502,Z1502⟩,(R u113 Z2570 113),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨Z711,(R (R Z5786 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1893 u38 38),Z7396,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2946 113),(R Z4918 u76 76)⟩,⟨⟨(R u24 Z989 24),Z6491,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2122,(R Z7755 u110 110),Z2122,Z2122⟩,Z3320,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5156 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6659 u110 110),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2152,Z7847,Z2152,Z2152⟩,Z3462⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,Z6876,Z1364,Z1364⟩,Z2361,Z3763⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5653 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1536,(R Z7124 u110 110),Z1536,Z1536⟩,(R Z2672 u36 36),(R Z4799 u90 90)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5853,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7638,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3085,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6716,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R Z2188 u110 110),Z3578⟩,⟨⟨(R u79 Z335 79),(R (R Z5433 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1406,Z6934,Z1406,Z1406⟩,(R u128 Z2497 128),Z3847⟩,⟨⟨Z589,Z5736,Z589,Z589⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z7163 u110 110),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R u113 Z2745 113),(R Z4825 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6027,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,Z7680,Z2039,Z2039⟩,Z3177,(R (R (R Z5013 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5327 u86 86) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1197 24),Z6769,(R u24 Z1197 24),(R u24 Z1197 24)⟩,Z2249,Z3642⟩,⟨⟨Z401,(R Z5510 u90 90),Z401,Z401⟩,⟨Z1470,Z6985,Z1470,Z1470⟩,(R u113 Z2531 113),(R Z4733 u76 76)⟩,⟨⟨Z688,(R (R Z5772 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1786 u36 36),(R Z7349 u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u24 Z2872 24),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨Z952,(R Z6155 u110 110),Z952,Z952⟩,⟨Z2083,(R Z7719 u110 110),Z2083,Z2083⟩,(R u128 (R u127 Z3291 127) 128),(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6827,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R Z2292 u76 76) u100 100),Z3697⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z7079,Z1506,Z1506⟩,(R u113 (R u82 Z2574 82) 113),Z4769⟩,⟨⟨(R Z720 u110 110),Z5819,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1899 102),Z7433,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2977,(R (R Z4937 u76 76) u86 86)⟩,⟨⟨Z1004,Z6547,Z1004,Z1004⟩,⟨Z2135,Z7762,Z2135,Z2135⟩,Z3351,(R Z5112 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5136,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1012 82),Z6567,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2140,Z7824,Z2140,Z2140⟩,Z3372⟩,⟨⟨(R u1 Z201 1),(R Z5366 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1295,Z6842,Z1295,Z1295⟩,Z2303,Z3726⟩,⟨⟨Z471,(R Z5577 u90 90),Z471,Z471⟩,⟨Z1512,Z7110,Z1512,Z1512⟩,(R u49 Z2597 49),(R Z4784 u86 86)⟩,⟨⟨(R u15 Z730 15),Z5826,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1951 102),Z7443,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2990,(R (R Z4945 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5195 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1085,Z6679,Z1085,Z1085⟩,Z2164,Z3506⟩,⟨⟨Z275,(R Z5401 u86 86),Z275,Z275⟩,⟨(R (R Z1389 u95 95) u123 123),Z6882,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R Z2373 u38 38),Z3793⟩,⟨⟨(R u79 Z551 79),Z5693,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z7132,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2691,Z4808⟩,⟨⟨(R u15 Z762 15),Z5866,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z7647,Z1977,Z1977⟩,(R Z3096 u64 64),(R (R Z4972 u76 76) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5275 u36 36) u100 100),Z88,Z88⟩,⟨(R u24 Z1185 24),Z6729,(R u24 Z1185 24),(R u24 Z1185 24)⟩,Z2224,Z3615⟩,⟨⟨(R u24 Z365 24),Z5460,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,Z6971,Z1413,Z1413⟩,(R u49 Z2514 49),Z3861⟩,⟨⟨(R u79 Z645 79),(R (R Z5761 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2776 u38 38),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z6071,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7692,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R Z3200 u64 64),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5336 u86 86) u90 90),Z141,Z141⟩,⟨(R u24 Z1202 24),Z6776,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2261,Z3651⟩,⟨⟨Z406,(R (R (R Z5522 u36 36) u90 90) u100 100),Z406,Z406⟩,⟨(R Z1494 u95 95),Z7017,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2543 49),(R Z4740 u76 76)⟩,⟨⟨Z693,(R (R Z5779 u36 36) u100 100),Z693,Z693⟩,⟨(R Z1812 u100 100),Z7381,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u128 Z2899 128),Z4888⟩,⟨⟨(R u24 Z975 24),Z6249,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2109,(R Z7729 u110 110),Z2109,Z2109⟩,(R u128 (R u127 Z3296 127) 128),(R Z5077 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5145,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,Z6599,Z1046,Z1046⟩,⟨Z2144,Z7836,Z2144,Z2144⟩,Z3403⟩,⟨⟨(R u65 Z226 65),(R Z5372 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z6864,Z1304,Z1304⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3743⟩,⟨⟨Z484,Z5606,Z484,Z484⟩,⟨Z1516,(R Z7114 u110 110),Z1516,Z1516⟩,(R u113 Z2624 113),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z741 15),Z5835,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),Z7486,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3013 u90 90),(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5204 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1092 24),(R Z6695 u110 110),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2171,Z3547⟩,⟨⟨(R u102 Z286 102),(R Z5414 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1394,Z6896,Z1394,Z1394⟩,(R u63 (R u15 Z2421 15) 63),Z3810⟩,⟨⟨(R Z562 u76 76),(R (R Z5713 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7151,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2698 u100 100),Z4812⟩,⟨⟨(R u15 Z768 15),Z5959,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,Z7668,Z2016,Z2016⟩,Z3113,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5316 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1190 24),Z6745,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R (R Z2240 u111 111) u123 123),Z3620⟩,⟨⟨Z380,(R (R Z5470 u36 36) u100 100),Z380,Z380⟩,⟨Z1438,(R Z6978 u110 110),Z1438,Z1438⟩,(R u49 Z2522 49),Z3868⟩,⟨⟨(R u79 Z656 79),(R (R Z5765 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z7304,Z1712,Z1712⟩,(R u102 Z2791 102),Z4855⟩,⟨⟨Z940,Z6091,Z940,Z940⟩,⟨(R u102 Z2059 102),Z7696,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u128 Z3216 128),(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,Z6782,Z1235,Z1235⟩,Z2269,Z3666⟩,⟨⟨Z429,(R Z5535 u90 90),Z429,Z429⟩,⟨(R (R Z1499 u95 95) u125 125),Z7056,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u49 Z2549 49),(R Z4749 u76 76)⟩,⟨⟨Z702,(R (R Z5783 u36 36) u100 100),Z702,Z702⟩,⟨Z1817,Z7391,Z1817,Z1817⟩,(R u49 Z2920 49),Z4902⟩,⟨⟨Z980,(R Z6335 u110 110),Z980,Z980⟩,⟨Z2115,Z7751,Z2115,Z2115⟩,(R u128 (R u127 Z3300 127) 128),(R Z5086 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5152 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z6623,Z1065,Z1065⟩,⟨Z2148,(R Z7843 u110 110),Z2148,Z2148⟩,Z3452⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6873,Z1341,Z1341⟩,Z2352,Z3759⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5644,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1520,Z7118,Z1520,Z1520⟩,Z2669,(R Z4796 u86 86)⟩,⟨⟨(R u79 Z747 79),Z5848,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1966 102),(R Z7584 u110 110),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u63 Z3025 63),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5211,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1167,Z6711,Z1167,Z1167⟩,(R Z2184 u110 110),Z3566⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,Z6921,Z1400,Z1400⟩,(R Z2477 u64 64),Z3816⟩,⟨⟨Z582,Z5726,Z582,Z582⟩,⟨Z1644,Z7158,Z1644,Z1644⟩,(R u49 Z2707 49),(R Z4819 u90 90)⟩,⟨⟨(R u79 Z792 79),(R Z6015 u110 110),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7674 u110 110),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R Z3121 u123 123),(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5324 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1194 24),Z6766,(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2245,Z3637⟩,⟨⟨Z394,Z5503,Z394,Z394⟩,⟨(R (R Z1446 u76 76) u90 90),Z6982,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u113 Z2527 113),Z3879⟩,⟨⟨(R u79 Z660 79),(R (R Z5769 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),Z7340,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2859,(R (R Z4861 u36 36) u100 100)⟩,⟨⟨Z949,Z6139,Z949,Z949⟩,⟨(R u102 Z2071 102),Z7715,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u63 Z3239 63),(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5350 u86 86),Z179,Z179⟩,⟨Z1274,Z6818,Z1274,Z1274⟩,(R Z2289 u100 100),Z3692⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,Z7070,Z1503,Z1503⟩,(R u113 (R u82 Z2571 82) 113),Z4761⟩,⟨⟨Z714,(R (R Z5787 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1894 u38 38),Z7423,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2947 113),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨(R u82 Z998 82),Z6507,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2131,Z7756,Z2131,Z2131⟩,Z3322,(R Z5103 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5175,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6663,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2153,Z7848,Z2153,Z2153⟩,Z3465⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1366,Z6877,Z1366,Z1366⟩,Z2364,Z3764⟩,⟨⟨(R u15 Z518 15),Z5656,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z7125,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R Z2673 u36 36),Z4800⟩,⟨⟨Z758,Z5855,Z758,Z758⟩,⟨(R u102 Z1973 102),(R Z7639 u110 110),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3086,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5258 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6719,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,Z2189,Z3589⟩,⟨⟨(R u79 Z340 79),Z5440,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,Z6935,Z1407,Z1407⟩,(R (R Z2502 u110 110) u111 111),Z3848⟩,⟨⟨Z590,Z5738,Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7164,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2753,Z4827⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6031,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,Z7681,Z2040,Z2040⟩,Z3194,(R (R (R Z5014 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5328 u86 86) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1198 24),Z6771,(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2252,Z3644⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1471,Z6989,Z1471,Z1471⟩,(R u113 Z2534 113),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z689,(R (R Z5773 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1787 u36 36),Z7350,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u24 Z2875 24),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R Z966 u81 81),Z6159,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2104,(R Z7723 u110 110),Z2104,Z2104⟩,(R u128 (R u127 Z3292 127) 128),(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5356 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6829,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2293 u76 76) u100 100),Z3699⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z7081,Z1507,Z1507⟩,(R u113 Z2575 113),Z4773⟩,⟨⟨(R Z721 u110 110),Z5821,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1900 102),Z7434,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2978,(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨Z1005,Z6551,Z1005,Z1005⟩,⟨Z2136,(R Z7763 u110 110),Z2136,Z2136⟩,Z3352,(R Z5114 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5137,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,Z6571,Z1016,Z1016⟩,⟨Z2141,Z7825,Z2141,Z2141⟩,Z3373⟩,⟨⟨(R u1 Z213 1),(R Z5369 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z6844 u110 110),Z1298,Z1298⟩,Z2304,Z3727⟩,⟨⟨Z472,(R Z5585 u90 90),Z472,Z472⟩,⟨Z1513,Z7111,Z1513,Z1513⟩,(R u49 Z2598 49),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨(R u15 Z731 15),Z5827,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1953 102),Z7451,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2994,(R (R Z4948 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5197 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,Z6683,Z1086,Z1086⟩,Z2165,Z3517⟩,⟨⟨(R u102 Z277 102),(R Z5402 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1390 u95 95) u123 123),Z6886,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u63 (R u15 Z2411 15) 63),Z3794⟩,⟨⟨(R u79 Z555 79),(R (R Z5709 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7133 u110 110),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R Z2694 u100 100),Z4809⟩,⟨⟨(R u15 Z763 15),Z5869,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,Z7655,Z1978,Z1978⟩,(R Z3097 u64 64),(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5310,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1186 24),Z6732,(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2230,Z3616⟩,⟨⟨Z366,Z5461,Z366,Z366⟩,⟨Z1414,Z6972,Z1414,Z1414⟩,(R u49 Z2515 49),Z3863⟩,⟨⟨(R u79 Z646 79),(R (R Z5762 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7171,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2777 u38 38),Z4846⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6079,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2054 u38 38),(R Z7693 u110 110),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R Z3201 u64 64),(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5337 u86 86) u90 90),Z158,Z158⟩,⟨(R u24 Z1205 24),Z6777,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z2263 u36 36),Z3661⟩,⟨⟨(R u1 Z414 1),(R Z5525 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7029,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u49 Z2544 49),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨Z694,(R (R Z5780 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1813 u100 100),Z7385,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u128 Z2902 128),Z4896⟩,⟨⟨(R u24 Z976 24),Z6291,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2110,Z7730,Z2110,Z2110⟩,(R u128 (R u127 Z3297 127) 128),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5146,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,Z6607,Z1048,Z1048⟩,⟨Z2145,(R Z7837 u110 110),Z2145,Z2145⟩,Z3420⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z6867,Z1307,Z1307⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3745⟩,⟨⟨Z492,(R (R Z5614 u36 36) u100 100),Z492,Z492⟩,⟨Z1517,Z7115,Z1517,Z1517⟩,(R u113 Z2636 113),(R Z4792 u86 86)⟩,⟨⟨(R u79 Z742 79),Z5837,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),Z7488,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3014 u90 90),(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5205 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R Z6699 u110 110),Z1096,Z1096⟩,Z2176,Z3551⟩,⟨⟨(R u102 Z288 102),(R Z5415 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1395,Z6898,Z1395,Z1395⟩,Z2454,Z3811⟩,⟨⟨Z579,(R (R Z5714 u36 36) u100 100),Z579,Z579⟩,⟨Z1606,Z7155,Z1606,Z1606⟩,(R Z2699 u100 100),(R Z4813 u90 90)⟩,⟨⟨(R u79 Z786 79),Z5991,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2024 u111 111) u119 119),Z7670,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R u128 Z3114 128),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1191 24),Z6746,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R (R Z2241 u111 111) u123 123),Z3632⟩,⟨⟨Z383,(R (R Z5471 u36 36) u100 100),Z383,Z383⟩,⟨(R (R Z1441 u76 76) u90 90),Z6979,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2524 49),Z3873⟩,⟨⟨(R u79 Z657 79),(R (R Z5766 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7305,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u102 Z2793 102),Z4856⟩,⟨⟨Z941,Z6095,Z941,Z941⟩,⟨(R u102 Z2060 102),(R Z7701 u110 110),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u128 Z3218 128),(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5345 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1236,Z6790,Z1236,Z1236⟩,Z2271,Z3689⟩,⟨⟨(R u65 Z434 65),(R Z5540 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z7057,Z1500,Z1500⟩,(R u113 Z2568 113),Z4753⟩,⟨⟨Z705,(R (R Z5784 u36 36) u100 100),Z705,Z705⟩,⟨Z1871,(R Z7392 u110 110),Z1871,Z1871⟩,(R u49 Z2921 49),Z4903⟩,⟨⟨(R u24 Z987 24),Z6343,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2116,Z7752,Z2116,Z2116⟩,Z3317,(R Z5087 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5153 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6627,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2150,(R Z7845 u110 110),Z2150,Z2150⟩,Z3456⟩,⟨⟨Z247,(R (R (R Z5378 u36 36) u86 86) u100 100),Z247,Z247⟩,⟨Z1343,(R Z6874 u110 110),Z1343,Z1343⟩,Z2358,Z3760⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5647,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1529,Z7121,Z1529,Z1529⟩,(R Z2670 u36 36),(R Z4797 u86 86)⟩,⟨⟨(R u79 Z748 79),Z5850,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1969 102),Z7633,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u63 Z3031 63),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5212 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6713,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2186,Z3572⟩,⟨⟨(R u79 Z331 79),(R Z5428 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,Z6929,Z1401,Z1401⟩,(R Z2478 u64 64),Z3817⟩,⟨⟨Z585,Z5729,Z585,Z585⟩,⟨(R u128 Z1645 128),(R Z7159 u110 110),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2719 49),(R Z4821 u90 90)⟩,⟨⟨(R u79 Z793 79),Z6019,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2030,(R Z7678 u110 110),Z2030,Z2030⟩,(R u63 Z3127 63),(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5325 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1195 24),Z6767,(R u24 Z1195 24),(R u24 Z1195 24)⟩,Z2246,Z3639⟩,⟨⟨Z397,Z5506,Z397,Z397⟩,⟨Z1447,Z6983,Z1447,Z1447⟩,(R u113 Z2528 113),Z3881⟩,⟨⟨Z671,(R (R Z5770 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1737 u38 38),Z7343,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u24 Z2863 24),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z950,Z6147,Z950,Z950⟩,⟨(R u102 Z2072 102),Z7716,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u63 Z3242 63),(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5351 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6824,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2290 u76 76) u100 100),Z3694⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z7071,Z1504,Z1504⟩,(R u113 Z2572 113),Z4765⟩,⟨⟨Z718,(R (R Z5788 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1896 u38 38),Z7429,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2958 113),(R Z4922 u76 76)⟩,⟨⟨(R u82 Z999 82),Z6535,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2133,Z7758,Z2133,Z2133⟩,Z3324,(R Z5104 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1078 24),Z6667,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2154,(R Z7850 u110 110),Z2154,Z2154⟩,Z3498⟩,⟨⟨(R Z271 u38 38),(R Z5390 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1370,(R Z6878 u110 110),Z1370,Z1370⟩,Z2367,Z3765⟩,⟨⟨(R u15 Z519 15),Z5661,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z7126,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2680,Z4801⟩,⟨⟨(R u15 Z759 15),Z5856,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1974 102) u110 110),Z7640,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3087,(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5265,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z6720,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z2191,Z3595⟩,⟨⟨(R u79 Z343 79),(R (R Z5444 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,Z6936,Z1408,Z1408⟩,(R u49 Z2509 49),Z3854⟩,⟨⟨Z591,Z5744,Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7165,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2768,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u82 Z906 82),Z6043,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2050,Z7685,Z2050,Z2050⟩,Z3195,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5329 u86 86) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1199 24),Z6773,(R u24 Z1199 24),(R u24 Z1199 24)⟩,Z2254,Z3645⟩,⟨⟨(R Z403 u88 88),(R Z5514 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1478,Z6990,Z1478,Z1478⟩,(R u113 (R Z2540 u81 81) 113),(R Z4736 u76 76)⟩,⟨⟨Z690,(R (R Z5774 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1788 u36 36),Z7351,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u24 Z2878 24),Z4877⟩,⟨⟨(R Z967 u81 81),Z6163,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2105,Z7724,Z2105,Z2105⟩,(R u128 (R u127 Z3293 127) 128),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5361 u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1287 u81 81),Z6832,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R (R Z2294 u76 76) u100 100),Z3701⟩,⟨⟨(R u65 Z452 65),(R Z5562 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,Z7107,Z1508,Z1508⟩,(R u113 (R u82 Z2576 82) 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R Z722 u110 110),Z5823,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1906 102),Z7435,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2981,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z1006,(R Z6555 u110 110),Z1006,Z1006⟩,⟨Z2137,(R Z7765 u110 110),Z2137,Z2137⟩,Z3353,Z5124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5138 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1021 u88 88),(R Z6587 u110 110),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,Z7830,Z2142,Z2142⟩,Z3375⟩,⟨⟨(R u65 Z221 65),(R Z5370 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1300,Z6845,Z1300,Z1300⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3729⟩,⟨⟨Z475,(R (R Z5598 u36 36) u100 100),Z475,Z475⟩,⟨Z1514,Z7112,Z1514,Z1514⟩,(R u49 Z2610 49),(R Z4786 u86 86)⟩,⟨⟨(R u15 Z734 15),Z5828,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1954 102),Z7481,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3005,(R (R Z4949 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1090 24),Z6687,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2166,Z3519⟩,⟨⟨(R u102 Z282 102),(R Z5412 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6889,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u63 (R u15 Z2417 15) 63),Z3795⟩,⟨⟨(R u79 Z556 79),(R (R Z5710 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7136,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2696 u100 100),Z4810⟩,⟨⟨(R u15 Z764 15),Z5872,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1990,Z7658,Z1990,Z1990⟩,(R u128 Z3110 128),(R (R Z4977 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5313 u86 86) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1188 24),Z6736,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R (R Z2236 u111 111) u123 123),Z3618⟩,⟨⟨(R u24 Z369 24),Z5462,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1425,Z6973,Z1425,Z1425⟩,(R u49 Z2518 49),Z3864⟩,⟨⟨(R u79 Z647 79),(R (R Z5763 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7172,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2778 u38 38),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z6083,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7694,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R Z3203 u64 64),(R (R (R Z5020 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z5339 u86 86) u90 90),Z162,Z162⟩,⟨(R u24 Z1207 24),Z6778,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z2264 u36 36),Z3663⟩,⟨⟨(R u1 Z415 1),(R Z5531 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7030,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u49 Z2546 49),(R Z4744 u76 76)⟩,⟨⟨Z695,(R (R Z5781 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1814 u100 100),(R Z7388 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2908 u88 88) u119 119),Z4898⟩,⟨⟨(R u24 Z977 24),Z6311,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2112,Z7731,Z2112,Z2112⟩,(R u128 (R u127 Z3298 127) 128),(R Z5081 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5147,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z6611,Z1063,Z1063⟩,⟨Z2146,(R Z7839 u110 110),Z2146,Z2146⟩,Z3434⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1310 u18 18),(R Z6870 u110 110),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R (R Z2347 u111 111) u125 125),Z3746⟩,⟨⟨Z503,(R (R Z5616 u36 36) u100 100),Z503,Z503⟩,⟨Z1518,Z7116,Z1518,Z1518⟩,Z2647,(R Z4794 u86 86)⟩,⟨⟨(R u79 Z743 79),Z5838,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1962 102),Z7573,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z3015 u90 90),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5206 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6703,Z1129,Z1129⟩,Z2177,Z3553⟩,⟨⟨(R u102 Z291 102),(R Z5416 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1397,Z6900,Z1397,Z1397⟩,Z2465,Z3813⟩,⟨⟨Z580,(R (R Z5715 u36 36) u100 100),Z580,Z580⟩,⟨(R u24 Z1617 24),Z7156,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2700,(R Z4815 u90 90)⟩,⟨⟨(R u79 Z787 79),Z5999,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2027 u111 111) u119 119),Z7671,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R u128 Z3116 128),(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5320 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1192 24),Z6747,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2242,Z3633⟩,⟨⟨Z390,(R (R Z5472 u36 36) u100 100),Z390,Z390⟩,⟨(R (R Z1443 u76 76) u90 90),Z6980,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u113 Z2525 113),Z3874⟩,⟨⟨(R u79 Z658 79),(R (R Z5767 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7329,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u102 Z2796 102),Z4857⟩,⟨⟨Z943,Z6099,Z943,Z943⟩,⟨Z2066,Z7703,Z2066,Z2066⟩,(R (R Z3228 u110 110) u125 125),(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5348 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1260,Z6791,Z1260,Z1260⟩,Z2274,Z3690⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,Z7065,Z1501,Z1501⟩,(R u113 Z2569 113),(R Z4754 u90 90)⟩,⟨⟨Z708,(R (R Z5785 u36 36) u100 100),Z708,Z708⟩,⟨(R Z1892 u38 38),Z7395,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2932 49),(R Z4910 u76 76)⟩,⟨⟨(R u24 Z988 24),Z6447,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2121,Z7754,Z2121,Z2121⟩,Z3318,(R (R Z5092 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5154 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6655,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2151,Z7846,Z2151,Z2151⟩,Z3458⟩,⟨⟨Z261,(R (R (R Z5379 u36 36) u86 86) u100 100),Z261,Z261⟩,⟨Z1349,Z6875,Z1349,Z1349⟩,Z2360,Z3762⟩,⟨⟨(R Z510 u90 90),Z5650,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1530,Z7123,Z1530,Z1530⟩,(R Z2671 u36 36),(R Z4798 u86 86)⟩,⟨⟨(R u79 Z751 79),Z5851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7634,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3071,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5219,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6715,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R Z2187 u110 110),Z3575⟩,⟨⟨(R u79 Z334 79),Z5432,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,Z6930,Z1404,Z1404⟩,(R Z2479 u64 64),Z3823⟩,⟨⟨Z588,Z5735,Z588,Z588⟩,⟨(R u128 Z1648 128),Z7162,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u113 Z2733 113),(R Z4823 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6023,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,Z7679,Z2038,Z2038⟩,(R u63 Z3128 63),(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5326 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1196 24),Z6768,(R u24 Z1196 24),(R u24 Z1196 24)⟩,Z2248,Z3641⟩,⟨⟨(R Z400 u88 88),Z5507,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,Z6984,Z1452,Z1452⟩,(R u113 Z2530 113),Z3882⟩,⟨⟨Z680,(R (R Z5771 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1762 u100 100),Z7346,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2871,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z951,Z6151,Z951,Z951⟩,⟨(R Z2081 u100 100),Z7717,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 Z3247 63) u64 64),(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5352 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6826,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R Z2291 u76 76),Z3696⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1505,Z7077,Z1505,Z1505⟩,(R u113 Z2573 113),(R Z4768 u86 86)⟩,⟨⟨(R Z719 u110 110),Z5817,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1897,Z7432,Z1897,Z1897⟩,Z2965,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨(R u82 Z1000 82),Z6539,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2134,(R Z7759 u110 110),Z2134,Z2134⟩,Z3328,(R (R (R Z5105 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5190,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1079 24),Z6671,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2155,Z7852,Z2155,Z2155⟩,Z3501⟩,⟨⟨(R Z272 u38 38),(R Z5399 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1381,(R Z6880 u110 110),Z1381,Z1381⟩,(R Z2369 u38 38),Z3769⟩,⟨⟨(R u15 Z524 15),(R (R Z5669 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1549 u90 90),Z7127,(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2686,Z4802⟩,⟨⟨(R u15 Z760 15),Z5858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7641,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3091,(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5273 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1183 24),Z6726,(R u24 Z1183 24),(R u24 Z1183 24)⟩,Z2217,Z3613⟩,⟨⟨(R u79 Z346 79),Z5451,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1409,Z6943,Z1409,Z1409⟩,(R u49 Z2510 49),Z3858⟩,⟨⟨(R u15 Z621 15),Z5747,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7166,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2774 u38 38),Z4835⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z6063,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7687,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3197,(R (R (R Z5016 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1200 24),Z6774,(R u24 Z1200 24),(R u24 Z1200 24)⟩,Z2255,Z3647⟩,⟨⟨(R Z404 u88 88),(R Z5518 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z6991,Z1479,Z1479⟩,Z2541,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z691,(R (R Z5775 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1789 u36 36),Z7359,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u128 Z2896 128),Z4886⟩,⟨⟨(R Z969 u81 81),Z6165,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2107,Z7725,Z2107,Z2107⟩,(R u128 (R u127 Z3294 127) 128),(R Z5055 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5362 u86 86),Z194,Z194⟩,⟨Z1292,Z6836,Z1292,Z1292⟩,Z2295,Z3703⟩,⟨⟨Z455,(R Z5568 u90 90),Z455,Z455⟩,⟨Z1510,Z7108,Z1510,Z1510⟩,(R u113 (R u82 Z2577 82) 113),Z4781⟩,⟨⟨(R Z723 u110 110),Z5824,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1911,Z7441,Z1911,Z1911⟩,Z2984,(R (R Z4941 u76 76) u86 86)⟩,⟨⟨(R u82 Z1010 82),Z6559,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2138,Z7766,Z2138,Z2138⟩,Z3357,Z5127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18794 ok18794)
