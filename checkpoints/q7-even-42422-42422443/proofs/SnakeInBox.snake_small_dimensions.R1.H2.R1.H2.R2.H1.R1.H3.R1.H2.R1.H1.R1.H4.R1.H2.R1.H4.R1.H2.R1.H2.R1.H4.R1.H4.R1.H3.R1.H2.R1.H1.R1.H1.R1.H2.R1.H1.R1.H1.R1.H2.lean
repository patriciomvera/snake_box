import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s19294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002812823478508863496) (lf 57349) (lf 57349)) (node (lf 128655344124075) (lf 990895278289027120) (lf 128655344124075) (lf 128655344124075)) (lf 1549304248956272724) (lf 3277145)) (node (node (lf 13624369291) (lf 7453331359479384997900) (lf 13624369291) (lf 13624369291)) (node (lf 3825655849) (lf 8560136028093227171896) (lf 3825655849) (lf 3825655849)) (lf 7852564549) (lf 9150548910053085855760)) (node (node (lf 696341) (lf 7231970434992514236436) (lf 696341) (lf 696341)) (lf 117661570228358) (lf 132507057856721) (lf 2064508)) (node (node (lf 1237135) (lf 891813885987192868) (lf 1237135) (lf 1237135)) (lf 12470512453668838203410) (lf 1843393) (lf 8855401038958056620110))) (node (node (node (lf 4630585349) (lf 9002947931467330224136) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446959) (lf 1098989367538040880) (lf 62126769446959) (lf 62126769446959)) (lf 6510321693) (lf 3309929)) (node (node (lf 11745239183) (lf 801722100888141844) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 8707800052675719594040) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 8265096193911231774748)) (node (node (lf 172041) (lf 8707754996888236507156) (lf 172041) (lf 172041)) (lf 5436432397) (lf 139104933028053) (lf 7896071250339426730030)) (node (node (lf 56628003266567) (lf 909835981346619428) (lf 56628003266567) (lf 56628003266567)) (lf 5704933397) (lf 3408159) (lf 7231754255613330292744))) (node (node (node (lf 9597689991) (lf 9002677717688710758412) (lf 9597689991) (lf 9597689991)) (node (lf 3825623077) (lf 7231952437086679138354) (lf 3825623077) (lf 3825623077)) (lf 1135030266232520860) (lf 3383707)) (node (node (lf 114908697059469) (lf 9002776801278559600660) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 8707800054874742849596) (lf 8389107741) (lf 8389107741)) (lf 1117020816129425576) (lf 105564391079976)) (node (node (lf 33537050976269) (lf 828753594659684388) (lf 33537050976269) (lf 33537050976269)) (lf 7315628045) (lf 136905641238713) (lf 9150666024534118629430)) (node (node (lf 31338833174565) (lf 1062940778772693030) (lf 31338833174565) (lf 31338833174565)) (lf 64327135043605) (lf 3326251) (lf 9002677715489687502856))) (node (node (node (lf 756683911430455428) (lf 936825693676109836) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852236837) (lf 8117459203021131530290) (lf 7852236837) (lf 7852236837)) (lf 1594336947366314084) (lf 7895990169053459496976)) (node (node (lf 5570256915) (lf 7674647256766074994708) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 9003002007648207601732) (lf 1613893) (lf 1613893)) (lf 138554573168874) (lf 136351119769646)) (node (node (lf 121508719730837) (lf 127550328537124) (lf 121508719730837) (lf 121508719730837)) (lf 7584096337) (lf 139104664527069) (lf 138552290541646)) (node (node (lf 57728186064937) (lf 882803388063301680) (lf 57728186064937) (lf 57728186064937)) (lf 1098999269653250196) (lf 3260741) (lf 7674593206973476683784)))) (node (node (node (node (lf 1161938600137375748) (lf 8560117987306438590472) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1433647) (lf 909834881834975280) (lf 1433647) (lf 1433647)) (lf 121510733439131) (lf 3408225)) (node (node (lf 1946296333) (lf 8117450174931155845132) (lf 1946296333) (lf 1946296333)) (node (lf 991289) (lf 7748515317645549535288) (lf 991289) (lf 991289)) (lf 16443580645) (lf 95667980976156)) (node (node (lf 116558702747794) (lf 7748479269057321205780) (lf 116558702747794) (lf 116558702747794)) (lf 6107553867) (lf 1990771) (lf 131956025983066)) (node (node (lf 6509830173) (lf 990893079265738788) (lf 6509830173) (lf 6509830173)) (lf 118211795902611) (lf 3219847) (lf 9298167936022699835476))) (node (node (node (lf 4630814725) (lf 9003056017858387312648) (lf 4630814725) (lf 4630814725)) (node (lf 62125695639569) (lf 1062963868517138480) (lf 62125695639569) (lf 62125695639569)) (lf 68725718556701) (lf 3482023)) (node (node (lf 11745222791) (lf 891794094777729044) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 9003002001051137835064) (lf 102816351084699) (lf 102816351084699)) (lf 13282196226605860044900) (lf 9298167905236374257692)) (node (node (lf 6107144219) (lf 9002920916466635718676) (lf 6107144219) (lf 6107144219)) (lf 7315628107) (lf 1135043461982863572) (lf 123156980039726)) (node (node (lf 96218610196615) (lf 1062960569982205988) (lf 96218610196615) (lf 96218610196615)) (lf 64327135158341) (lf 3227941) (lf 666607514057605128))) (node (node (node (lf 11208351879) (lf 801717702841630732) (lf 11208351879) (lf 11208351879)) (node (lf 4094058517) (lf 9002839868166017318962) (lf 4094058517) (lf 4094058517)) (lf 778319) (lf 7084306408210998558736)) (node (node (lf 114909770817677) (lf 882786895388868628) (lf 114909770817677) (lf 114909770817677)) (node (lf 1135012671898730652) (lf 8707908141265799938108) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7315742795) (lf 113260972589096)) (node (node (lf 85837127663781805736280084) (lf 936839987327189028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 114912858300615) (lf 8255135803) (lf 117660629778496)) (node (node (lf 26940786663433) (lf 8560118003799113007142) (lf 26940786663433) (lf 26940786663433)) (lf 134704470319301) (lf 3309873) (lf 801715503818375176))) (node (node (node (lf 1812045835) (lf 1098955282677366796) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 8117504239017405317170) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925351) (lf 8855256889685120040976)) (node (node (lf 10403094675) (lf 8707664924895688933396) (lf 10403094675) (lf 10403094675)) (node (lf 14228693124) (lf 8707854105766852788298) (lf 14228693124) (lf 14228693124)) (lf 7584210991) (lf 1572928)) (node (node (lf 8117414157133615939732) (lf 846774590507466788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 123709085573265) (lf 1139544861982818492) (lf 131955623329876)) (node (node (lf 128105521160359) (lf 846777889042399280) (lf 128105521160359) (lf 128105521160359)) (lf 14430126278) (lf 3211591) (lf 828737101985349640)))) (node (node (node (node (lf 1138823) (lf 8707709954294892953608) (lf 1138823) (lf 1138823)) (node (lf 96218677297294) (lf 1062957271447273520) (lf 96218677297294) (lf 96218677297294)) (lf 120960977551514) (lf 3162467)) (node (node (lf 702640716170477700) (lf 8117477196528920117260) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106115288719529) (lf 9002893914660080746552) (lf 106115288719529) (lf 106115288719529)) (lf 16443547845) (lf 131951865233436)) (node (node (lf 450583) (lf 9002857866071852417044) (lf 450583) (lf 450583)) (lf 129206509461643) (lf 16443662515) (lf 136355548954736)) (node (node (lf 10805813393) (lf 936852081955274788) (lf 10805813393) (lf 10805813393)) (lf 133605092909203) (lf 3350935) (lf 9150666047623862812768))) (node (node (node (lf 10000375941) (lf 666609713886167052) (lf 10000375941) (lf 10000375941)) (node (lf 3959840787) (lf 1098993765584617520) (lf 3959840787) (lf 3959840787)) (lf 139103053766869) (lf 3277173)) (node (node (lf 1187857) (lf 1062930883167944724) (lf 1187857) (lf 1187857)) (node (lf 102816283967642) (lf 7453367414664683094076) (lf 102816283967642) (lf 102816283967642)) (lf 13282196226605860044840) (lf 123156577386536)) (node (node (lf 10537361547) (lf 8707809040083765051412) (lf 10537361547) (lf 10537361547)) (lf 7315529797) (lf 8121147447) (lf 8855401021365870575662)) (node (node (lf 127005875364007) (lf 1044956066809085988) (lf 127005875364007) (lf 127005875364007)) (lf 7852499029) (lf 3162407) (lf 6567707497755597504520))) (node (node (node (lf 13356032135) (lf 936825693676011532) (lf 13356032135) (lf 13356032135)) (node (lf 7852154901) (lf 9002857882564526833714) (lf 7852154901) (lf 7852154901)) (lf 15101305041) (lf 105562780467216)) (node (node (lf 936828446616682632) (lf 990873288056373268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516151) (lf 8707773037675025088580) (lf 516151) (lf 516151)) (lf 15906726059) (lf 131952670539816)) (node (node (lf 103914386186389) (lf 828755793682972708) (lf 103914386186389) (lf 103914386186389)) (lf 114363102478478) (lf 14020088513050138345532) (lf 8855401031261475225664)) (node (node (lf 57727112241161) (lf 8560226090190170095654) (lf 57727112241161) (lf 57727112241161)) (lf 121510330671253) (lf 3375425) (lf 909801896485879816))) (node (node (node (lf 5033517067) (lf 7231952416195958210572) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 8560280139982768406578) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 8855301925681393827856)) (node (node (lf 14161207443) (lf 7305739396888977145876) (lf 14161207443) (lf 14161207443)) (node (lf 56630687883271) (lf 9003074085033454960744) (lf 56630687883271) (lf 56630687883271)) (lf 62129722695761) (lf 138551351017536)) (node (node (lf 270363) (lf 936846584397053988) (lf 270363) (lf 270363)) (lf 131955422773392) (lf 2072817) (lf 131955757547606)) (node (node (lf 127555698237606) (lf 936849882931986480) (lf 127555698237606) (lf 127555698237606)) (lf 8120885333) (lf 3490127) (lf 1044909887320358920)))) (node (node (node (node (lf 1089541) (lf 9002902895471056437256) (lf 1089541) (lf 1089541)) (node (lf 35737416622121) (lf 936859778536783920) (lf 35737416622121) (lf 35737416622121)) (lf 8389369947) (lf 3309923)) (node (node (lf 85771571798148) (lf 8707800028486463782924) (lf 85771571798148) (lf 85771571798148)) (node (lf 136352328261814) (lf 8707773031077955321912) (lf 136352328261814) (lf 136352328261814)) (lf 7047274535) (lf 123155772080156)) (node (node (lf 12282159239) (lf 8707745989688981749780) (lf 12282159239) (lf 12282159239)) (lf 128657491845258) (lf 68727597867093) (lf 8855256906177794457646)) (node (node (lf 15100813457) (lf 1098981670956531748) (lf 15100813457) (lf 15100813457)) (lf 1744981) (lf 3391763) (lf 1098976173398417458))) (node (node (node (lf 1105927) (lf 7231790286609372577804) (lf 1105927) (lf 1105927)) (node (lf 133053122240658) (lf 1062977062656868400) (lf 133053122240658) (lf 133053122240658)) (lf 123709890928797) (lf 3219847)) (node (node (lf 44531361882121) (lf 8707610881700160389140) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107771) (lf 8707755018878469062716) (lf 8389107771) (lf 8389107771)) (lf 136905372803241) (lf 8264925063722461151272)) (node (node (lf 14698111123) (lf 9003056024455457079316) (lf 14698111123) (lf 14698111123)) (lf 7315529741) (lf 8121131065) (lf 105565330604086)) (node (node (lf 1035927981128999046) (lf 1099008059235991588) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 7852433429) (lf 3162411) (lf 7453151213295266594824))) (node (node (node (lf 92918464454791) (lf 828739301008605196) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825508373) (lf 7748515314347014651954) (lf 3825508373) (lf 3825508373)) (lf 876645) (lf 131951059927056)) (node (node (lf 1204243) (lf 6936777493816350752788) (lf 1204243) (lf 1204243)) (node (lf 11806208975238779502624) (lf 8117513256112264724548) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7584194667) (lf 100067235512366)) (node (node (lf 88521223348365) (lf 107756703318052) (lf 88521223348365) (lf 88521223348365)) (lf 6510223439) (lf 16980549821) (lf 119860592590926)) (node (node (lf 31338833158153) (lf 9002812842170206535722) (lf 31338833158153) (lf 31338833158153)) (lf 990909030104334484) (lf 3522881) (lf 1062924286098178056))) (node (node (node (lf 13624254603) (lf 8560117989505461846028) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 7231970454783723536440) (lf 1515577) (lf 1515577)) (lf 7047258149) (lf 136349106503696)) (node (node (lf 7748434236364146507923) (lf 8117396136133673811988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1468229559387742214) (lf 13577312605488510992432) (lf 1785946)) (node (node (lf 1319063) (lf 1062947375842476068) (lf 1319063) (lf 1319063)) (lf 1728595) (lf 2040033) (lf 136354475212896)) (node (node (lf 1342130966965346314) (lf 1098979471933243440) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 991319) (lf 3277139) (lf 7231925392399170682888))))) (node (node (node (node (node (lf 90119) (lf 6936804508817045258248) (lf 90119) (lf 90119)) (node (lf 128654538793098) (lf 1044938474622779440) (lf 128654538793098) (lf 128654538793098)) (lf 1794139) (lf 3391835)) (node (node (lf 13624500363) (lf 8707709956493916209164) (lf 13624500363) (lf 13624500363)) (node (lf 8120639543) (lf 9002857885863061717048) (lf 8120639543) (lf 8120639543)) (lf 7852564517) (lf 8855446040869469945872)) (node (node (lf 117108525670547) (lf 7305757411287486660628) (lf 117108525670547) (lf 117108525670547)) (lf 126457663250566) (lf 16175177937) (lf 131955220676686)) (node (node (lf 87971266216078) (lf 909828284765110308) (lf 87971266216078) (lf 87971266216078)) (lf 12470512453668972421138) (lf 1135043461647171776) (lf 9150548944137946316878))) (node (node (node (lf 1409392645) (lf 8560280116893024223240) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688721) (lf 945870276460675120) (lf 62125695688721) (lf 62125695688721)) (lf 68725987057693) (lf 3342697)) (node (node (lf 13892722831) (lf 828743699055018004) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 9002947957855609290808) (lf 103916399648939) (lf 103916399648939)) (lf 15503777959) (lf 8855392004271011168284)) (node (node (lf 466965) (lf 9002902902068126203924) (lf 466965) (lf 466965)) (lf 6241738821) (lf 136905641205973) (lf 8265006131814288850990)) (node (node (lf 10847144907794660253702) (lf 1062958370958917668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 51132995625029) (lf 3522847) (lf 7453115184498247565320))) (node (node (node (lf 10134560903) (lf 747674506507878412) (lf 10134560903) (lf 10134560903)) (node (lf 3825623061) (lf 7674674294856513683506) (lf 3825623061) (lf 3825623061)) (lf 1135030266232471708) (lf 3408255)) (node (node (lf 114908697059465) (lf 801722100888240148) (lf 114908697059465) (lf 114908697059465)) (node (lf 139100906021021) (lf 9002947960054632546364) (lf 139100906021021) (lf 139100906021021)) (lf 1117024664621465768) (lf 7822284270745919422504)) (node (node (lf 51129237020685) (lf 846767993437601828) (lf 51129237020685) (lf 51129237020685)) (lf 1695823) (lf 16712016057) (lf 9298239979323086733370)) (node (node (lf 22542605918217) (lf 7231925408891845099558) (lf 22542605918217) (lf 22542605918217)) (lf 121510330785989) (lf 3506479) (lf 747672307484622856))) (node (node (node (lf 92368171745412) (lf 990868890009862156) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852236821) (lf 9002902918560800620594) (lf 7852236821) (lf 7852236821)) (lf 1892581) (lf 8264925050528321617936)) (node (node (lf 5570453523) (lf 7748434233061047418900) (lf 5570453523) (lf 5570453523)) (node (lf 1459221260487139332) (lf 8707908145663846449220) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 138554371817700) (lf 1490998)) (node (node (lf 121508719730829) (lf 129749620228132) (lf 121508719730829) (lf 121508719730829)) (lf 6510223377) (lf 139104664527037) (lf 117661971955796)) (node (node (lf 57727649128457) (lf 936846584397054000) (lf 57727649128457) (lf 57727649128457)) (lf 1761367) (lf 3293509) (lf 8560036922513145774088)))) (node (node (node (node (lf 1106053) (lf 8707691939896383438856) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 936856480001851440) (lf 26941189349415) (lf 26941189349415)) (lf 121510733373595) (lf 3490145)) (node (node (lf 86321394720907) (lf 8560172032700990390284) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362543145) (lf 8117450199120411656248) (lf 4362543145) (lf 4362543145)) (lf 15638241477) (lf 105563585773596)) (node (node (lf 116558232961156) (lf 8117414150532183326740) (lf 116558232961156) (lf 116558232961156)) (lf 7181295691) (lf 7852679251) (lf 131956428636256)) (node (node (lf 532513) (lf 1044936275599491108) (lf 532513) (lf 532513)) (lf 133605361361107) (lf 3285391) (lf 8855446079352376918102))) (node (node (node (lf 9463472261) (lf 9003074032256896827400) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446929) (lf 1098992666072973360) (lf 62126769446929) (lf 62126769446929)) (lf 8389369885) (lf 3539313)) (node (node (lf 13892706439) (lf 909808493555646484) (lf 13892706439) (lf 13892706439)) (node (lf 103366643826858) (lf 8707908139066776682552) (lf 103366643826858) (lf 103366643826858)) (lf 108807751488355205487820840) (lf 95668786282536)) (node (node (lf 3959644179) (lf 8707800032884510294036) (lf 3959644179) (lf 3959644179)) (lf 6241738765) (lf 1117027414004498644) (lf 136351119769646)) (node (node (lf 100616656707719) (lf 1044949469739221028) (lf 100616656707719) (lf 100616656707719)) (lf 46734814781461) (lf 3260709) (lf 6124985639985762959368))) (node (node (node (lf 13355835527) (lf 828739301008506892) (lf 13355835527) (lf 13355835527)) (node (lf 7852236851) (lf 7674692309255023198258) (lf 7852236851) (lf 7852236851)) (lf 1843297) (lf 8264898028930557345808)) (node (node (lf 114909770817673) (lf 891794094777827348) (lf 114909770817673) (lf 114909770817673)) (node (lf 1135012671898730652) (lf 9003074060844199149628) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7315742763) (lf 116559507521576)) (node (node (lf 85837127663780156267462668) (lf 1044926379994693668) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 114912858300559) (lf 2072701) (lf 123158187999296)) (node (node (lf 57727649128487) (lf 8707709970787567370278) (lf 57727649128487) (lf 57727649128487)) (lf 117112149942421) (lf 3359031) (lf 828737101985251336))) (node (node (node (lf 2885787659) (lf 6789203536828359393292) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 9002947954557074407474) (lf 101717107957927) (lf 101717107957927)) (lf 1990887) (lf 9150404794865009737744)) (node (node (lf 12013707411) (lf 9002812830075578630164) (lf 12013707411) (lf 12013707411)) (node (lf 15302434948) (lf 8707854109065387671632) (lf 15302434948) (lf 15302434948)) (lf 7449731119) (lf 116561118134336)) (node (node (lf 8117414157133615939724) (lf 882803388063301668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 132505178595473) (lf 1007727) (lf 136353669906516)) (node (node (lf 128104447402121) (lf 882806686598234160) (lf 128104447402121) (lf 128104447402121)) (lf 118211594469526) (lf 3260743) (lf 846751500763267080)))) (node (node (node (node (lf 1204359) (lf 9002857859474782650376) (lf 1204359) (lf 1204359)) (node (lf 11745444006) (lf 1098986069003108400) (lf 11745444006) (lf 11745444006)) (lf 1810525) (lf 3195235)) (node (node (lf 79174300680324) (lf 8707773006888699510796) (lf 79174300680324) (lf 79174300680324)) (node (lf 136901614297257) (lf 9002902921859335503928) (lf 136901614297257) (lf 136901614297257)) (lf 1099008067021611204) (lf 138548935098396)) (node (node (lf 5838659603) (lf 7453367392674450538516) (lf 5838659603) (lf 5838659603)) (lf 128657491869899) (lf 16309182643) (lf 138554572243056)) (node (node (lf 12953329821) (lf 990895278289027108) (lf 12953329821) (lf 12953329821)) (lf 981902380739747986) (lf 3178761) (lf 801722101760671764))) (node (node (node (lf 13221601413) (lf 6567707499954620760076) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1044956066809086000) (lf 102816619585683) (lf 102816619585683)) (lf 121510733455517) (lf 3342709)) (node (node (lf 9346855575561) (lf 1098959680723779604) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 8117450201319434911804) (lf 1548349) (lf 1548349)) (lf 13282196226605860028456) (lf 131952670539816)) (node (node (lf 12550643867) (lf 9002956945263654748180) (lf 12550643867) (lf 12550643867)) (lf 5436383245) (lf 2039929) (lf 9150548926545760272430)) (node (node (lf 819750800968704134) (lf 1098999263142838308) (lf 819750800968704134) (lf 819750800968704134)) (lf 6241820693) (lf 3211559) (lf 6789068426640514777096))) (node (node (node (lf 1122313) (lf 1044912086343516172) (lf 1122313) (lf 1122313)) (node (lf 4094107685) (lf 7305793456577180106802) (lf 4094107685) (lf 4094107685)) (lf 123709890896033) (lf 1179664)) (node (node (lf 936836693155233932) (lf 1062930883168043028) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 516143) (lf 8117504248913009967172) (lf 516143) (lf 516143)) (lf 15772246187) (lf 136350717116456)) (node (node (lf 121506572230805) (lf 97859890708516) (lf 121506572230805) (lf 121506572230805)) (lf 114363102445710) (lf 14020088509751603462204) (lf 8855446067257749012544)) (node (node (lf 31339370061861) (lf 8707800042780114944038) (lf 31339370061861) (lf 31339370061861)) (lf 134705007206549) (lf 3408193) (lf 936823494652755976))) (node (node (node (lf 9597722763) (lf 7453313345080875483148) (lf 9597722763) (lf 9597722763)) (node (lf 101167352135830) (lf 9003001997752602951730) (lf 101167352135830) (lf 101167352135830)) (lf 7315726437) (lf 113259361976336)) (node (node (lf 12013756563) (lf 7453313349478921994260) (lf 12013756563) (lf 12013756563)) (lf 1468229559387799623) (lf 62129722695729) (lf 1687630)) (node (node (lf 221199) (lf 945853783786012708) (lf 221199) (lf 221199)) (lf 1080987069898670224) (lf 2072801) (lf 136353804124246)) (node (node (lf 127554691580040) (lf 990893079265738800) (lf 127554691580040) (lf 127554691580040)) (lf 712789) (lf 3539279) (lf 1062924286098276360)))) (node (node (node (node (lf 872488965) (lf 8707773004689676255240) (lf 872488965) (lf 872488965)) (node (lf 26941189333009) (lf 990902974870536240) (lf 26941189333009) (lf 26941189333009)) (lf 68725718605853) (lf 3342691)) (node (node (lf 5301985295) (lf 8707854071681992327180) (lf 5301985295) (lf 5301985295)) (node (lf 136351858475176) (lf 9002920936257845018680) (lf 136351858475176) (lf 136351858475176)) (lf 7449927751) (lf 131951865233436)) (node (node (lf 14429642887) (lf 9002893894868871446548) (lf 14429642887) (lf 14429642887)) (lf 5436432453) (lf 8389599349) (lf 9150404811357684154414)) (node (node (lf 1315106069458231300) (lf 936856480001851428) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 6241820755) (lf 3391773) (lf 5460866824533992112136))) (node (node (node (lf 2617319431) (lf 7305577262904345001996) (lf 2617319431) (lf 2617319431)) (node (lf 133053390676114) (lf 1099005860212703280) (lf 133053390676114) (lf 133053390676114)) (lf 139103053717661) (lf 3391869)) (node (node (lf 44533509398541) (lf 9002758786880050085908) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362575901) (lf 8117477222917199183932) (lf 4362575901) (lf 4362575901)) (lf 1117024664621465828) (lf 8855220874082240544808)) (node (node (lf 12550627467) (lf 9003074038853966594068) (lf 12550627467) (lf 12550627467)) (lf 7315628101) (lf 8121032761) (lf 7822284278442500816950)) (node (node (lf 1035927981531652230) (lf 828753594659766310) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 64327672045637) (lf 3195179) (lf 7674512142180183867400))) (node (node (node (lf 92918464454789) (lf 846753699786522636) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852204069) (lf 8117450195821876772914) (lf 7852204069) (lf 7852204069)) (lf 942181) (lf 136349106503696)) (node (node (lf 3422724115) (lf 7231925398996240449556) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238511067168) (lf 8707809066472044118084) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8389533805) (lf 105564793733166)) (node (node (lf 121506840682637) (lf 111055640854564) (lf 121506840682637) (lf 121506840682637)) (lf 7583965263) (lf 16980484317) (lf 123159127523406)) (node (node (lf 57728185999397) (lf 8707800044979138199594) (lf 57728185999397) (lf 57728185999397)) (lf 1098999269653364884) (lf 3547567) (lf 1098953083654012936))) (node (node (node (lf 11476787339) (lf 8707691942095406694412) (lf 11476787339) (lf 11476787339)) (node (lf 466999) (lf 7674692312553558081592) (lf 466999) (lf 466999)) (lf 7852630117) (lf 7896161305839299887120)) (node (node (lf 1220629) (lf 8560117993903508357140) (lf 1220629) (lf 1220629)) (lf 12027736550504854511622) (lf 13577312605488510795824) (lf 1835104)) (node (node (lf 1319055) (lf 1098976173398310948) (lf 1319055) (lf 1319055)) (lf 12470512453668972429395) (lf 2040001) (lf 138553498501216)) (node (node (lf 10994736881380318601226) (lf 891816085010481200) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 794709) (lf 3293523) (lf 7453286321284087955464))))) (node (node (node (node (node (lf 155655) (lf 7231952413996934955016) (lf 155655) (lf 155655)) (node (lf 128655344099466) (lf 1062952873400696880) (lf 128655344099466) (lf 128655344099466)) (lf 104576584825608357357895706) (lf 3490139)) (node (node (lf 7453250302387237781643) (lf 7453367388276404027404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532537) (lf 7453367412465659838520) (lf 532537) (lf 532537)) (lf 6778560549) (lf 9150593946049359642640)) (node (node (lf 117108525670533) (lf 7453331363877431509012) (lf 117108525670533) (lf 117108525670533)) (lf 126458200121478) (lf 16175145169) (lf 123159530176596)) (node (node (lf 270365) (lf 936849882931986468) (lf 270365) (lf 270365)) (lf 120410953392339) (lf 3162371) (lf 9150593980134220103758))) (node (node (node (lf 2483134469) (lf 9003001974662858768392) (lf 2483134469) (lf 2483134469)) (node (lf 35737416572945) (lf 990906273405468720) (lf 35737416572945) (lf 35737416572945)) (lf 8389369941) (lf 3285391)) (node (node (lf 11745222795) (lf 846758097832935444) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 9002956965054864048184) (lf 103916399648923) (lf 103916399648923)) (lf 1908841) (lf 9298113862040845713436)) (node (node (lf 270345) (lf 8117477200926966628372) (lf 270345) (lf 270345)) (lf 7315480645) (lf 9298276040563618513108) (lf 8855301942174068244526)) (node (node (lf 10847144912192706764806) (lf 1098987168514752548) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 64327672045651) (lf 3178789) (lf 8707493781512778776584))) (node (node (node (lf 11208302727) (lf 765688905285795852) (lf 11208302727) (lf 11208302727)) (node (lf 7852204083) (lf 8560118010396182773810) (lf 7852204083) (lf 7852204083)) (lf 794719) (lf 92368640737296)) (node (node (lf 88520417976457) (lf 828743699055116308) (lf 88520417976457) (lf 88520417976457)) (node (lf 105565801365660) (lf 8707854098070271393852) (lf 105565801365660) (lf 105565801365660)) (lf 1117024664621449384) (lf 8265006128515753967656)) (node (node (lf 51131384569877) (lf 882796790993436708) (lf 51131384569877) (lf 51131384569877)) (lf 44535523139655) (lf 136905574121656) (lf 113262583201856)) (node (node (lf 57727112241189) (lf 9002812839971183280166) (lf 57727112241189) (lf 57727112241189)) (lf 134705007206611) (lf 3211569) (lf 765686706262540296))) (node (node (node (lf 92368641532038) (lf 1044912086343614476) (lf 92368641532038) (lf 92368641532038)) (node (lf 7852040213) (lf 8117477217419641045042) (lf 7852040213) (lf 7852040213)) (lf 1925349) (lf 8855220860888101011472)) (node (node (lf 82814444134824463330082835) (lf 8117369114535909539860) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 125908377182341) (lf 8117504252211544850506) (lf 125908377182341) (lf 125908377182341)) (lf 138554573168868) (lf 105565599039546)) (node (node (lf 6936696433977169445004) (lf 134148203610148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7583965201) (lf 139104664395965) (lf 119860995244116)) (node (node (lf 57728185999369) (lf 1062947375842476080) (lf 57728185999369) (lf 57728185999369)) (lf 5839151175) (lf 3342661) (lf 9002758780282980319240)))) (node (node (node (node (lf 1138821) (lf 9002839845076273135624) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122137102) (lf 945863679390810160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 990912328639266970) (lf 3514795)) (node (node (lf 86321394720901) (lf 8707745985290935238668) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120705081) (lf 8560172056890246201400) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 1277980)) (node (node (lf 954848892909928580) (lf 8560136008302017871892) (lf 954848892909928580) (lf 954848892909928580)) (lf 7181393995) (lf 7718199347) (lf 136354475212896)) (node (node (lf 794657) (lf 1062950674377408548) (lf 794657) (lf 794657)) (lf 120410819158163) (lf 3293443) (lf 9150593984532266614870))) (node (node (node (lf 10000343173) (lf 666609713080860684) (lf 10000343173) (lf 10000343173)) (node (lf 11216124835161333678120) (lf 990907372917112880) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 123709890978005) (lf 3178869)) (node (node (lf 13892968591) (lf 936830091722522644) (lf 13892968591) (lf 13892968591)) (node (lf 103366643826842) (lf 9003056044246666379320) (lf 103366643826842) (lf 103366643826842)) (lf 13282160193960349040680) (lf 105564391079976)) (node (node (lf 6107389979) (lf 9002947938064399990804) (lf 6107389979) (lf 6107389979)) (lf 7315480589) (lf 1135041812513980628) (lf 8855364992568851546158)) (node (node (lf 127005875314855) (lf 1062963868517138468) (lf 127005875314855) (lf 127005875314855)) (lf 64327135158293) (lf 3309861) (lf 6272559592575707807752))) (node (node (node (lf 11208417415) (lf 846753699786424332) (lf 11208417415) (lf 11208417415)) (node (lf 3422855189) (lf 8117414167024857743410) (lf 3422855189) (lf 3422855189)) (lf 6510321745) (lf 8855193839290336739344)) (node (node (lf 720655664502898824) (lf 909808493555744788) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138551351550108) (lf 7674755369545411149892) (lf 138551351550108) (lf 138551351550108)) (lf 7181262891) (lf 117659019165736)) (node (node (lf 85837127663781805736230924) (lf 1062940778772611108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912858267791) (lf 68727329366109) (lf 131954281152576)) (node (node (lf 31338833174537) (lf 8560172046994641551398) (lf 31338833174537) (lf 31338833174537)) (lf 134704470319253) (lf 3506487) (lf 846751500763168776))) (node (node (node (lf 5033271307) (lf 9002812825677532119052) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 8117513246216660074546) (lf 101717107957911) (lf 101717107957911)) (lf 1990891) (lf 7896071233846752313360)) (node (node (lf 14161191059) (lf 6936804515414115024916) (lf 14161191059) (lf 14161191059)) (node (lf 125358554259588) (lf 8707908152260916215888) (lf 125358554259588) (lf 125358554259588)) (lf 1974385) (lf 131954281152576)) (node (node (lf 8117414155484147122316) (lf 891810587452260388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 131956429430990) (lf 14093861976347205419070) (lf 138552693194836)) (node (node (lf 128105521160329) (lf 891813885987192880) (lf 128105521160329) (lf 128105521160329)) (lf 14430126230) (lf 3293511) (lf 936823494652854280)))) (node (node (node (node (lf 1204363) (lf 7453367386077380771848) (lf 1204363) (lf 1204363)) (node (lf 11745443982) (lf 936857579513495600) (lf 11745443982) (lf 11745443982)) (lf 6510321755) (lf 3228003)) (node (node (lf 85771571798154) (lf 8117504218126684389388) (lf 85771571798154) (lf 85771571798154)) (node (lf 136902151184553) (lf 7674755362948341383224) (lf 136902151184553) (lf 136902151184553)) (lf 1892455) (lf 113260167282716)) (node (node (lf 12282159251) (lf 7748515297854340235284) (lf 12282159251) (lf 12282159251)) (lf 119860593516682) (lf 134156727763122) (lf 138555109113976)) (node (node (lf 15100813469) (lf 1044938474622779428) (lf 15100813469) (lf 15100813469)) (lf 1089990970819895442) (lf 3211529) (lf 801722103908155412))) (node (node (node (lf 13221666949) (lf 6789068428839538032652) (lf 13221666949) (lf 13221666949)) (node (lf 102266796662930) (lf 1062970465587003440) (lf 102266796662930) (lf 102266796662930)) (lf 139103053766813) (lf 3252619)) (node (node (lf 18143082815497) (lf 6789149498030877360148) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362575931) (lf 8707746011679214305340) (lf 4362575931) (lf 4362575931)) (lf 136904835915945) (lf 136350717116456)) (node (node (lf 14698127515) (lf 8707854076080038838292) (lf 14698127515) (lf 14698127515)) (lf 7315628113) (lf 8121147497) (lf 8855446057362144362542)) (node (node (lf 1035927981531660455) (lf 1062977062656868388) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7852433477) (lf 3309863) (lf 6936642379230459625480))) (node (node (node (lf 2751602697) (lf 1062926485121433612) (lf 2751602697) (lf 2751602697)) (node (lf 4094107669) (lf 7453367409167124955186) (lf 4094107669) (lf 4094107669)) (lf 123709823778976) (lf 116557896908816)) (node (node (lf 936836693155233928) (lf 1098959680723877908) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581121) (lf 8560226106682844512324) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 138549740404776)) (node (node (lf 103914386186381) (lf 101158828245028) (lf 103914386186381) (lf 103914386186381)) (lf 113813011087502) (lf 16980549869) (lf 116562057658446)) (node (node (lf 26940786647049) (lf 8707908129171172032550) (lf 26940786647049) (lf 26940786647049)) (lf 134704470204565) (lf 3473729) (lf 990866690986508296))) (node (node (node (lf 10403029131) (lf 7674674273965792755724) (lf 10403029131) (lf 10403029131)) (node (lf 101167352037526) (lf 9003056040948131495986) (lf 101167352037526) (lf 101167352037526)) (lf 7852597349) (lf 123154966773776)) (node (node (lf 14161240211) (lf 7674674278363839266836) (lf 14161240211) (lf 14161240211)) (lf 1468220762757849094) (lf 62129722499121) (lf 1736788)) (node (node (lf 86441664369572614215221262) (lf 990889780730806308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1080987069898670224) (lf 2072769) (lf 138552827412566)) (node (node (lf 127555698237576) (lf 1044936275599491120) (lf 127555698237576) (lf 127555698237576)) (lf 8120967255) (lf 3162451) (lf 1098953083654111240)))) (node (node (node (node (lf 1409359877) (lf 9002920909869565952008) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688745) (lf 1044946171204288560) (lf 62125695688745) (lf 62125695688745)) (lf 6510321749) (lf 3178857)) (node (node (lf 9731956875) (lf 8707908114877520871436) (lf 9731956875) (lf 9731956875)) (node (lf 1116998273120780456) (lf 8117504242315940200504) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 6912794663) (lf 136349911810076)) (node (node (lf 14429905047) (lf 7453376399873705295892) (lf 14429905047) (lf 14429905047)) (lf 6241787979) (lf 112434676557187077582389332) (lf 105564793733166)) (node (node (lf 1368103) (lf 1044942872669356068) (lf 1368103) (lf 1368103)) (lf 5704933445) (lf 3490077) (lf 630578717038575624))) (node (node (node (lf 4764803079) (lf 7453151215494289850380) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376620322962) (lf 1099008059235991600) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1135030266232520916) (lf 3416479)) (node (node (lf 44533509398537) (lf 6567806583544469602324) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389140541) (lf 8707773033276978577468) (lf 8389140541) (lf 8389140541)) (lf 9150666052579048063144) (lf 100066832859176)) (node (node (lf 14698111115) (lf 765703198936973348) (lf 14698111115) (lf 14698111115)) (lf 6241689613) (lf 16712114409) (lf 8855301946572114755638)) (node (node (lf 1384489) (lf 936839987327270950) (lf 1384489) (lf 1384489)) (lf 51132995510293) (lf 3244331) (lf 8559955857719852957704))) (node (node (node (lf 756683911430455428) (lf 882782497342357516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852204053) (lf 8560172053591711318066) (lf 7852204053) (lf 7852204053)) (lf 942183) (lf 6715398548333900709904)) (node (node (lf 5570207763) (lf 7305712375291212873748) (lf 5570207763) (lf 5570207763)) (node (lf 12953559225) (lf 9002956971651933814852) (lf 12953559225) (lf 12953559225)) (lf 1135039063399416036) (lf 1425454)) (node (node (lf 103914386137229) (lf 114354578391076) (lf 103914386137229) (lf 103914386137229)) (lf 5436465169) (lf 16980484285) (lf 131955220676686)) (node (node (lf 57727112224777) (lf 828760191729549360) (lf 57727112224777) (lf 57727112224777)) (lf 1098995421161226388) (lf 3178821) (lf 747672308155727880))) (node (node (node (lf 13624270987) (lf 9002839847275296391180) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 7748479288848530505784) (lf 4362543159) (lf 4362543159)) (lf 7315693637) (lf 8265105194513416765456)) (node (node (lf 237589) (lf 8707691946493453205524) (lf 237589) (lf 237589)) (lf 118211393151111) (lf 13577312605488242360368) (lf 1966192)) (node (node (lf 1269911) (lf 846777889042399268) (lf 1269911) (lf 1269911)) (lf 12470404365078758055954) (lf 1974497) (lf 136355548954736)) (node (node (lf 102816082649227) (lf 909830483788398640) (lf 102816082649227) (lf 102816082649227)) (lf 991317) (lf 3342675) (lf 7748434226463977652232))))) (node (node (node (node (node (lf 155659) (lf 7674674271766769500168) (lf 155659) (lf 155659)) (node (lf 1053944579064422538) (lf 1098981670956531760) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 121510733439179) (lf 3318163)) (node (node (lf 1155085) (lf 7674728317161321299980) (lf 1155085) (lf 1155085)) (node (lf 466985) (lf 7674728341350577111096) (lf 466985) (lf 466985)) (lf 15906709733) (lf 92369446043676)) (node (node (lf 85771907383428) (lf 7674692292762348781588) (lf 85771907383428) (lf 85771907383428)) (lf 1035945575865442438) (lf 132506990739664) (lf 138552693194836)) (node (node (lf 4362346525) (lf 945857082320945188) (lf 4362346525) (lf 4362346525)) (lf 133605092925651) (lf 3187075) (lf 9150593983432754987092))) (node (node (node (lf 2483200005) (lf 8707908112678497615880) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446953) (lf 1044949469739221040) (lf 62126769446953) (lf 62126769446953)) (lf 6241820701) (lf 3457393)) (node (node (lf 13892706443) (lf 882786895388770324) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 8707854095871248138296) (lf 103916399583387) (lf 103916399583387)) (lf 66528037642281) (lf 9298140883638609985564)) (node (node (lf 466953) (lf 8707773011286746021908) (lf 466953) (lf 466953)) (lf 5033730061) (lf 1135043461982863588) (lf 117659421818926)) (node (node (lf 100617059377319) (lf 1044946171204288548) (lf 100617059377319) (lf 100617059377319)) (lf 51132995624981) (lf 3195173) (lf 9002641686692668473352))) (node (node (node (lf 13355786375) (lf 76969035464716) (lf 13355786375) (lf 13355786375)) (node (lf 4094058533) (lf 8707691962986127622194) (lf 4094058533) (lf 4094058533)) (lf 778331) (lf 6420223621556246741008)) (node (node (lf 114908697043081) (lf 846758097833033748) (lf 114908697043081) (lf 114908697043081)) (node (lf 138551351550138) (lf 9003002003250161090620) (lf 138551351550138) (lf 138551351550138)) (lf 1925227) (lf 8855301938875533361192)) (node (node (lf 51131384569869) (lf 909818389160312868) (lf 51131384569869) (lf 51131384569869)) (lf 100949364644900102929465358) (lf 8389615707) (lf 116561118134336)) (node (node (lf 31339370061863) (lf 7674674288259443916838) (lf 31339370061863) (lf 31339370061863)) (lf 121510330785941) (lf 3244337) (lf 74770012209160))) (node (node (node (lf 92368641532036) (lf 1062926485121531916) (lf 92368641532036) (lf 92368641532036)) (node (lf 1499191) (lf 9002920932959310135346) (lf 1499191) (lf 1499191)) (lf 1990885) (lf 7084369458605781860368)) (node (node (lf 10134659219) (lf 8560090972305744085012) (lf 10134659219) (lf 10134659219)) (node (lf 15302557893) (lf 8707800062571324244042) (lf 15302557893) (lf 15302557893)) (lf 7584211023) (lf 138550948364346)) (node (node (lf 8117288054694580748428) (lf 828760191729549348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 132506252353743) (lf 139104127525053) (lf 123159530176596)) (node (node (lf 101716168335497) (lf 1098976173398310960) (lf 101716168335497) (lf 101716168335497)) (lf 118211661586583) (lf 3162439) (lf 9002776794681489833992)))) (node (node (node (node (lf 1204357) (lf 8560136001704948105224) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 990899676335603760) (lf 96218744414351) (lf 96218744414351)) (lf 120960977617050) (lf 3539297)) (node (node (lf 702640716170477700) (lf 7674755338759085572108) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8120639529) (lf 8707746009480191049784) (lf 8120639529) (lf 8120639529)) (lf 15906676933) (lf 116558702215196)) (node (node (lf 116558702747780) (lf 8707709960891962720276) (lf 116558702747780) (lf 116558702747780)) (lf 129207314800843) (lf 16443662547) (lf 138553498501216)) (node (node (lf 6510092321) (lf 1098979471933243428) (lf 6510092321) (lf 6510092321)) (lf 133605361377491) (lf 3326211) (lf 9150666042126304673878))) (node (node (node (lf 13221568645) (lf 6272559594774731063308) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795094032) (lf 1062964968028782640) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123709890977949) (lf 3195253)) (node (node (lf 7600842263877932630150) (lf 1044916484390027284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366643761306) (lf 9003074058645175894072) (lf 103366643761306) (lf 103366643761306)) (lf 13282196222757368004648) (lf 1376296)) (node (node (lf 10537361555) (lf 8117513229723985657876) (lf 10537361555) (lf 10537361555)) (lf 6241787973) (lf 1135043461982748884) (lf 8265105211006091182126)) (node (node (lf 100617059360903) (lf 1098992666072973348) (lf 100617059360903) (lf 100617059360903)) (lf 6241820741) (lf 3326245) (lf 666607514862911496))) (node (node (node (lf 13355901063) (lf 882782497342259212) (lf 13355901063) (lf 13355901063)) (node (lf 7852154917) (lf 8560136024794692288562) (lf 7852154917) (lf 7852154917)) (lf 12986944728738600452128) (lf 95667175669776)) (node (node (lf 7674566190327676371080) (lf 936830091722620948) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 532543) (lf 8117477227315245695044) (lf 532543) (lf 532543)) (lf 15906726091) (lf 123156577386536)) (node (node (lf 86322065875085) (lf 801734195516096548) (lf 86322065875085) (lf 86322065875085)) (lf 936862535504150670) (lf 14020088513050675216444) (lf 136352327729216)) (node (node (lf 57728185999399) (lf 8560199068592405823526) (lf 57728185999399) (lf 57728185999399)) (lf 134705007206597) (lf 3350935) (lf 891787497707962376))) (node (node (node (lf 2885902347) (lf 6936804511016068513804) (lf 2885902347) (lf 2885902347)) (node (lf 101717107859607) (lf 9002956961756329164850) (lf 101717107859607) (lf 101717107859607)) (lf 133056612319460) (lf 8265006115321614434320)) (node (node (lf 12013723795) (lf 7231952420594004721684) (lf 12013723795) (lf 12013723795)) (node (lf 125358554259588) (lf 9003002015344788996178) (lf 125358554259588) (lf 125358554259588)) (lf 62129856946281) (lf 136352327729216)) (node (node (lf 8117414157133615890572) (lf 909824986230177828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 123159329751184) (lf 2072825) (lf 123159664394326)) (node (node (lf 101166412513416) (lf 909828284765110320) (lf 101166412513416) (lf 101166412513416)) (lf 14430027926) (lf 3342663) (lf 990866690986606600)))) (node (node (node (node (lf 80273610948740) (lf 8707745983091911983112) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745411214) (lf 1062958370958917680) (lf 11745411214) (lf 11745411214)) (lf 68725987057755) (lf 3260771)) (node (node (lf 85771370446980) (lf 8560226075896518934540) (lf 85771370446980) (lf 85771370446980)) (node (lf 105565532897448) (lf 8117477220718175928376) (lf 105565532897448) (lf 105565532897448)) (lf 7047274567) (lf 117658213859356)) (node (node (lf 14429642899) (lf 8117450179329202356244) (lf 14429642899) (lf 14429642899)) (lf 128656686538890) (lf 2007157) (lf 7084369475098456277038)) (node (node (lf 12953329809) (lf 1062952873400696868) (lf 12953329809) (lf 12953329809)) (lf 1089990970954113170) (lf 3293449) (lf 882803388063408178))) (node (node (node (lf 882786900221427845) (lf 6936642381429482881036) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 133053390700723) (lf 1098999263142838320) (lf 133053390700723) (lf 133053390700723)) (lf 139103322218709) (lf 3187075)) (node (node (lf 26939175837705) (lf 6936723450620822208532) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124061) (lf 9002893916859104002108) (lf 4094124061) (lf 4094124061)) (lf 136904835899561) (lf 7084333443002902364200)) (node (node (lf 12550627475) (lf 9003001981259928535060) (lf 12550627475) (lf 12550627475)) (lf 6241787917) (lf 8121131113) (lf 9150593962542034059310)) (node (node (lf 1035923583082487942) (lf 1099005860212703268) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5704818709) (lf 3326247) (lf 7305577260705321746440))) (node (node (node (lf 9740061023700435124228) (lf 8560036924712169029644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852236857) (lf 7674728338052042227762) (lf 7852236857) (lf 7852236857)) (lf 843877) (lf 123154966773776)) (node (node (lf 936836693155217544) (lf 6789203541226405904404) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11806208975238779568160) (lf 8707800059272789360708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68727060930667) (lf 8855446054063609479208)) (node (node (lf 121506572230797) (lf 103358119936036) (lf 121506572230797) (lf 121506572230797)) (lf 1712209) (lf 16980549853) (lf 117661569302606)) (node (node (lf 57727649128485) (lf 7231925411090868355114) (lf 57727649128485) (lf 57727649128485)) (lf 1098999269653364932) (lf 3506497) (lf 1044909887320260616))) (node (node (node (lf 11476770955) (lf 8117396131735627300876) (lf 11476770955) (lf 11476770955)) (node (lf 100617260679318) (lf 9003074055346641010738) (lf 100617260679318) (lf 100617260679318)) (lf 7047258181) (lf 131951059927056)) (node (node (lf 14161436819) (lf 7748461254658811691028) (lf 14161436819) (lf 14161436819)) (lf 1468229558850871302) (lf 62129454063665) (lf 1753174)) (node (node (lf 1319067) (lf 1044932977064558628) (lf 1319067) (lf 1319067)) (lf 131956429430928) (lf 2040049) (lf 131956428636256)) (node (node (lf 1342130966160039946) (lf 1062950674377408560) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 794711) (lf 3195219) (lf 6789203534629336137736)))) (node (node (node (node (lf 2483101701) (lf 8560226073697495678984) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622097) (lf 1062960569982206000) (lf 35737416622097) (lf 35737416622097)) (lf 8389402717) (lf 3211625)) (node (node (lf 9731956871) (lf 81367081975828) (lf 9731956871) (lf 9731956871)) (node (lf 136352328261800) (lf 8560226100085774745656) (lf 136352328261800) (lf 136352328261800)) (lf 15638257863) (lf 7896161312436369653788)) (node (node (lf 963870385950048390) (lf 8560181044298291658772) (lf 963870385950048390) (lf 963870385950048390)) (lf 7315529803) (lf 136905641320661) (lf 7600923345159537033262)) (node (node (lf 56627600613383) (lf 1098986069003108388) (lf 56627600613383) (lf 56627600613383)) (lf 7852433491) (lf 3522845) (lf 6789032397843495747592))) (node (node (node (lf 4765048839) (lf 8707529812508821061644) (lf 4765048839) (lf 4765048839)) (node (lf 4094107699) (lf 6936804531906789441586) (lf 4094107699) (lf 4094107699)) (lf 1008927827197329564) (lf 3539325)) (node (node (lf 79724190736521) (lf 6936741465019331723284) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723839311901) (lf 8560226102284798001212) (lf 68723839311901) (lf 68723839311901)) (lf 1080992019110461608) (lf 7822239234749645635624)) (node (node (lf 14698373275) (lf 91262686642212) (lf 14698373275) (lf 14698373275)) (lf 7315431437) (lf 16712114361) (lf 9150449851752004452406)) (node (node (lf 26940786663461) (lf 1044926379994775590) (lf 26940786663461) (lf 26940786663461)) (lf 64327672045589) (lf 3309867) (lf 8707529810309797806088))) (node (node (node (lf 79174032212100) (lf 909804095509233676) (lf 79174032212100) (lf 79174032212100)) (node (lf 4093943829) (lf 9002893911361545863218) (lf 4093943829) (lf 4093943829)) (lf 942187) (lf 7084333429808762830864)) (node (node (lf 5570224147) (lf 7453286327881157722132) (lf 5570224147) (lf 5570224147)) (node (lf 106115490054304) (lf 8707854102468317904964) (lf 106115490054304) (lf 106115490054304)) (lf 131957302051044) (lf 131953073193006)) (node (node (lf 121506572181645) (lf 120952453464100) (lf 121506572181645) (lf 121506572181645)) (lf 62128917192783) (lf 16980353213) (lf 136353267253326)) (node (node (lf 31339370061833) (lf 846774590507466800) (lf 31339370061833) (lf 31339370061833)) (lf 9003002017000365523092) (lf 3195205) (lf 6789149491433807593480))) (node (node (node (lf 11476885643) (lf 7231970430594467725324) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 8117414170323392626744) (lf 66524816023607) (lf 66524816023607)) (lf 7315693605) (lf 8855401004873196158992)) (node (node (lf 5704491029) (lf 9002839851673342902292) (lf 5704491029) (lf 5704491029)) (lf 126458200178887) (lf 16175177961) (lf 2031736)) (node (node (lf 1269903) (lf 882806686598234148) (lf 1269903) (lf 1269903)) (lf 12470512451469814947858) (lf 1974465) (lf 138555109113976)) (node (node (lf 102266259726474) (lf 936852081955274800) (lf 102266259726474) (lf 102266259726474)) (lf 991329) (lf 3178841) (lf 8117369107938839773192))))))
set_option maxRecDepth 524288 in
private def p19294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd541b64bcb87f61daa352c41f084210743524bc98016004404b4bc783160af414282d6978b04cc0c14bc382660aba5e0c0ad06a52efe03b8bbd89a2080a339c35906c619ca5ddc1330559130e26184630989023e015808e97730e141f64bb7807606925dac12f0206059a5d9c0eb04692ec608e83ee975f08a435a41af842e06a40d7829a975b02b410b45f38026041a0bac1750be52eae0568214975316242ef4ba7805a18a400b4ba582fe03525d1c02f05d12b5e56b8a0a8fc3207c3e981c50fc12d5e5ab82e2826304bc098852e969f02345a74ba1825e04c400b4b9f825e040c0b44b9d864e28425cdc4eb068d2e662578b978b12169a5cac04700bd2e4e21182d09723124417742d985b215462a88b7f8c2e174a5afc03305d12d5e2d785e4880b15241848404968f045413a4b41834e1cfa320c467047118fe018809089d313a4110864109f718ac27d459f8b3e18fa59ac0a301a92c9602281b68c1318241684af3894206da575c48f05cd197e25183048c87151c2024641830e0b6230cc0a10429182e30582d089fb186427e463d80f2025a31dc33110b918ae2ec862a8c7318a4030463789160b9a304c5510c2e182231ac1d112c118c62e085988c53010402181828c4f004402e462581ee144c11d461b803e2cd2306c73916fd0b3e1678b408c0f2d1c5754605865a2d7a2edc02116d1113e114865e888b13345ab42db88f22c92169c2cf05b50b46222844e84d30b44134420d85a60832223c2cf15e50b5e16782d6880b111c202434788920d1a0bac5db02e917662ed85d88b3b18342ce45f18c1a17c22e7c60d0c0900262e780088b5f173c2d7458d8c0e16322fdc6070bf51866314862681cb18f407246178c7a18ea301c63d0c05172e32085ca8c2b189431846018c4a18022e3c6350b8d171631c85c48b4718dc2d145858c6e16122fac6370be915b6321856c88c3185c23046138c2a1182308c61308c1168e30884608b33186c230458f8c3211820bac5a302e903962cc80e48013163c004458d8b1a00222c2c58500112e3e01a83d105dd01c6266807096bb065c5ae4b8d80662c4a1eac03507a92e2e2448526821b03b408645a18b4205d25c4c489097a2e1e2358526970b123c177430780a2128c18340a58152029400b4a0191a228040a088628e730e7c1dc83b512291af639c828b04fa1af239cc73905021b025c1c0a1042d2b661d68ad88b3f176c2cf42ed805e0bb25c0c4a109812dfe48d83a115b92bbe49b8ae107562bba5bec4cb00d611840fb861b0b83173c2e04b7b81da0e525bcc01300b92dde02281b88c4318842cbc6070b2d06d625081b496eb11840d285910c352dce26980830409146e28d854e96e3064c16f4b6f88ee12ba5b6c06b03f12dae37b83f90dfd2d9e1fc83f70ef12d965b28b6711120c9444d4b6796ca2d9c191888c96d311dc1714b6786522d964498891067622125b1c33706660c845674b61918a04843f44b5f86560c9c56f407180e207e22f1c6070bc52c3e2518b0e96bb02840694b5b8b7216925acc19901312d5e03881f681af136c38740d181ae05ec068465f843a089c32f40cf8146033a5aac5950bbd2d4e03c831496a304d40988314969f138400b812f0305166e304863d0b352d360cb80998142035204ac095001a0262573c079062d2b5e51483251431226644c8ad7169a2b3244ccae7064e0c9444c4ae795ce0cfc4474b4d865a0c944434b4b815a0d425a4c07906310e2e1c5840e968f2d1c56b833d11312d1e19d8341110d2bae44a8aeb067e2b4a5a2c487099e137a5a0c445031e2d04227860b8bae18343054b43832e03525a0c18f05b52cfe01885ed002d2cf601a82ea9677144c07b8238967302840b7c197019905b60b6817702dd2cde24e803f05f12cd60e18b3383362cc602b85a70b2b18e42ca4b2f8062041a596c0c701212cae0758b29806205740834b2783ba066a592c1d703352c7e0158b1e964704741394b218022003402f4b1f818e017a087c11d07d9042601982ea80cf043c007810880cb019c0058064963b12840f4826f009a06e258dc5ed020d2c662698083062d17b607480e7030516de24782ea8b2316442db45e78c0e17b22c3c5870bcd2c5e0008b158932068a2dcc6370b7117e61948a0e8b17162c2fc461f892e0bda2c4c5890c3d17a62c485e88b6718e42d943d589220f52589c48b05d50f561ea82ec8b6318dc2d845bd8c6a16f2272c499095d138608b811b002d0466272846509c1045608c8115002d2c4609a840e961f01440dc42d9859e0b62586c0eb047114be02c805b002d14a629784670a511cfe144828504f61cfa585c0eb1613144411c4a9796122a2c1938a9696130cac19e8a84960f2c1c54c833f15092c1e1968327151d2bf619f8ab093132aa41308988947f09ac14c4245960e091451f423f95fa2c2411f825312e12c26525824113210916122899904822942583cb0704ae08fc129897a848b091412d8968947f28fc583cb07049609844b34b07931e091c5244a3f92fa28fc1278a82960b2c1427a84f114052c1650284f715912c0e57f8b018eee0d8c33b4aff86c20d6c3ad4afd948626141238a7a95f70124026818295f300cc1774af78062043257acaf515ee006c00f882c95ef2bd43d480250f352bd600e8023004e1e72579c18f05ad) (ReplayFast.packedGroup 6 0x11ac0dc479b899e0c5a318c51d09b612a226cc469036d0c362698318847b11cc61180e1972e066a038c033005e00d400c800d0016124424782e5091601c41d0823d187101a607080690b0908f611e839f0f8108f6232847108c608f418684d9073e22cc49481dd062e066c1a185a50b0e213449183490b230ce449644d9927622c4493850b03ba2c9c18c83170b4a16b420183430b0e17d42cb884d12420c141a483e312560e0c05c800500ad0c36196839f12750c2e12788e8847b0e7c420407188ce119423884630032003c006800b06f2247c2c88631061620fc41688410a160c342d285b90b0e17d4130883709b220f426485a3092e20ec182824f10661e6c4178071021e0a8411e479b88ce003c151810f0479136618c831708060d0c1bd884d07c60c1441d430d83ba11c40cd430b88ce1194238846309b224ec458850b03ba0c34490830b0b4a066a185c4970b0e168c426830b06860c5c493430d83ba142c18283e3049e23a40cd830d0b4a249c2fa879b06310c360ee850b033616942fa837b061a168c24c88b904b608e413588fc8f3b0a8c11d44d988ce1194238846306721e7426c88b3115a1e9c4548c37065a22aa3d3c50b065a22ac18c831708060d0c42685eb0b160f941bd44d9867207740cd85a50b0e1364496832d12520c5c1a48343109a248a26cc1dd0336169c2c485a50a161e9c19684d906f22474182810f04711e9e28581dd033616b42cb85a50bea161c18c831708060d0c1c0837b000a0f8c182861f00ae02dc465479d88ca11c43ce85a5164e0ce445688a1065a22ac18c83170692100c1a188a90a1a125c01e85f70bd20bda3cec46508c617d43ce88b31142142c071850d06fe100c1f18319060a22ac454806d007a16123cec5f508ca1e74475850d065a100c18c89288f3b11c40ee819b0b4e162419c850b049e23843ce88dd09b3125c2d184d909591e7661b832d11bd1e6e201837a8c631efc3d487c10f36142c318464184760a8415188490f5918c62338471049e098412d87b10f6a1ecc11c823b04d60a8415187ab0f5a12642658631109116462338465001e003400580dd0f4e142c2c882650fb21e7413187cd0c8217f42e082510f9208ec422c2a1054621243e246418702100c18c832d0fa116462338471108a1644132850b01ba1664128833908ca25c432085f70bd20cb44b7831706920d0c4b6884d892e00f417b46418702100c18c832d12dd166612889788b23118c1328591037a07940e88599131a21544a645998a160374233846508c6098c320823b03a207942cc893d0b7e17ec1bf838107c6100c1828319109924f649e826b0a61166601e832d0b320c6418b840306860e04342861e8b33260c13589468b23118c23882650a160374233846504c6097411c823b0b2217bc2fe862306fe0e041f18403060a0c644268497007a0bdc25683090b3213644d4484d93460cb44d045918542099c2e08591109a24f4135898d12fa21241518950927b0a844a6884912860a8c49e484989962db2422c8490a16211242ac26b0371213624c8bb6908b0994131825d047208ec42a884d1096099c13582a31086211424c81d10076132c5ba484984a2099442447a796b604843d34c45892e12ba621c36906052d6e5ad812110552d6e23384710032003c09087db049a097c4008813188208ec3f282a1054607145ad87e69883096411c826b101930f661e82f2987f187c61ec68506f930ee1358238923f119c231800f001630ec49c88af187a0f8c18283e5123d30f661e876296b7132c0cd8b5b16d930f61bc810f049e08e44734c3b824220a413287d698730e841cf8938986f11942318349060630d600883169867005404b4b5796ae30c62428029033530be0df819a985b101c5bd4af180522bc2286c0e30a1a0e025f4c48d17d130ae2d881a2985300440494c0180563002613c00f002a0242612c56709c530662438c189847125c27884ac984313dc2564c1f892e12b260ec15d012d306e26784870a02137a5aac02105c62d5402b4c198a0212ea60bc4cd0c6201c260ac46909b9149624685610a49304e26e8c1188da149a607c237046a11ac00981ba840f134c0418206981b13cc2564c0b972e12b2604c469062d1a162c585ea8cfb0fe41ff867c8d031a041fb86848eb716942c3861e8ce719cc3ad835d0ce9301e2518051037530162678b489807122c59e4c0180be2ffe008809097fb122c5c74bfb86922c625fcc40716912fde023830497e712445f94bf58a1e14925f9c3cf15f12fc626784dc97df122c5ed454b8a9613725f6c15f00cd2fae1cc863695ef057c57b4be98a1e15842964be7892e00f417c4be5892e2dba5f1c49f06092f8628680e306fd2f7e01683cd17bb03b40854bdb805e0baa5ecc50f16f5174615e82d68b97172c2e84bd791ea2a8c132898497ab12440844b9b81362e6a5e9c13f081d2d9e04e809f002d209e51c882703aa26d259fc1d912c12bc624282e28a6314c4578898b03aa27d2578c1e303ba2552298c7e91012075c3e5428389c20fba134c077167d035e06b870a82230a0c088853104d12ba65748aab0a722bc2574c5370a762aba567cb670edd1a9e1fb86cc8c13151c30440f596ca1814567833f15d103c607a80f10305105620f8421082a1a9a5e8c02f00c52f3e1c283e8979b)) (q (ReplayFast.packedGroup 6 0xfce1fe83f292f300940cd440587fe2f2a096c12d08090f161e28be88d03007c34042c989220b220c4c189172525461e68bd8928705dc0bf80d292570b1c1668133056118f6019863c923f14c40e981e10fad247603584cb03ed23a61db82e28903120417148cd880e0c6242ac43310a922ae03b8073042921561c28b10908b005400780c902b6024241dc19508a920ce0f68064905f012c0c1482b83be079459f48298322027c0c1482584561ba2410c821049a09945354821925a093c470481d903a093c1268922903b23741328a629033206453a826511cd2066127824d1271204e05181828feb14cc567478d8f1a0cec1928aba8f1b2acc1948ab087e70fec1f9878c8fcf020420583188fcb01dc10247d187ca2f823b7c3fb07e61dba3e7c04500bd1f1628885268f7f12441e782ee8f7b179c2d647b982ba18fa3dbc02b00ee2cb23d6c07704051eae247810889af11e40eb8c208953135c25447a997522dba3d3c54d0a391e7600a81068c3700ec30d46a78d4e1ac23c1c0eb020d0b6e01282da8ee72e640cd4763868a152a0d1c499007607440d1468188f22c9a33ec4790335197e2b2852c8c831de41fb877282eb05d41a3461388ee077425745fb805a079c2eac04500c5174628885bd81d608ea2d5c26b1615163e288879c8a9f12445ed454b807e127417b44fd8ec60fdc3b344cd87fe1e0a263c48f171d1316236839689570b4c27e85d48907063c2a38417057a17445bf854e88bf082c0d1445b899e0c4a178c831119a0c9c46442ed80a2197a164c3c905d9068629d81cf095d01b60f18c0c801301b401780350f52116c419800904ba1f2c13187cd0a1a0374285839900e200341bc83db03421f4418c8403086610c41c085fd0b820b2442284e30fb10b2616e82c8834300bc01a87a904c61f340388c25065a1f620cfc67d0d0101b622d826500d9038e01f81a280db116c01780350a1a116c017803500da096c3d9406d806a00bc00480e308b6120c2858833073201c400c800f001601b40cd85a50b56169c2dc85f50c2a16241bf83e307ca1edc182846b092a127c0cf87bd0f7e14dc255851d09da152a036c1bd0342215403641a188d608e4135806d80da1eaa071c45b005e00d400c800b01c603743d881a10b4a120c12d87b3033606f43d782db037e1ef43d581fb894221520d0c00d006a00bc00480dd01c61ec422d8833001e16e42fa82610f6a06843df864108d607ec18c832d0f7107ee2858399005e00d4005840306f60f8c18288aa8343037401a802f08b620cc00482610f6a0de40d0856707b5068603884e2833f098432087b48013116c01780350032003c263846d0012038c06e87b10f52067c2d285b904c208ec3da82a105462db43d6419f890611b412d82390f6609ac3d5819b00db06fc3d740099066116c22f846d098e142c1cc802f006a0064007800b00121ea43dc848300da06842d2850d04c2096c11d82390f6a1ecc15082a304d61eb43d58b6d0336305c2df819f0b19068623484c70bea168c2c2837f07c60bc447440099066116c1288265005e131422f8469098e142c0388019001e1f643e887c909a201b43e284cd0bfa17ec2e080090b7a163c0d0825d0f95068623684c7047608e4150826b03f606843e145bd88d211d43eb81230f96150c27f84ba899b0e64017800b099a0dfa262c4c504c611b4017800f04ca1f143e4879d0f991316035801908f611b4263850b073200bc007800b04ca1f242de84c488bf002c0078019006a00bc038839908bd13361f183e5099916f623484c70b7e16f42fd858d0c260dfc1f182f10999117e22f850d8a1a093c12887a88a1b1ec413287c888bf134c267846d08d2142c11d82390542117c3d487d90f8a037412e806b10921f2c2df826b0bf616343e1837f007e0f8c266c3050f9d117e26984cf08d2131c132848304b61efc3d687b3109209ac2dc85bd0f561694309819b093206f441087bc88b701c401780350032003c00587c10fb6116c415847f08be16940cd87a704b220a440681bd0a862e043f281bf0fe9117e01780350f8203743ed88330732116c415825f1026133440e800f001a16e42fa824d1002117c18c84030702142448f445f88da134c11d87e70542212222dc02f099a20743ed80350f820374419839900e2003c0068379099e0c64201845b0b7217d41c0850d08be1424400825f102620ec3f384c596da0a8411d445b9066003401784cd103a133c18c84030fb600d43e080dd073201c400c800f00160de42d2824d04be09644008813101a20ec3d3892b0fce20a422c845b00d60e042fe85c100122db440c82a1046a13fc2628293097520862a184c0899b00bc196882b00da1f6c01a87c101ba01c400c800f0016093412f82591002204c406832b064220944108567105e1f9c266893d105211e43d385a50b722db4150823b046a1424135891d0fc924f628084dd08d2150c60c492b84b220343d3819b105206f427f84c49033128424f87e5007e2062262c5430989247e11d82a10546247a490c49f0605247e42487e6923b13342dc85850b46068422248e9860a1eda465c2a304d608d245cc68506f522ae1f287b6907713444178bd3040920be2b3882e906701c4173482f89a2138a416c4d109bd1e9e23c819b049a09640de81c5100220343f2826b1882) (q (ReplayFast.packedGroup 6 0xfdc3c047c391de23fc1d488f68ebb07643ee47538eba1d4c3eb87c3039e1f2a3a9c75303b607043f147538ea620223aec75d03ca07340ec894a8ebb1d744a081d113151d760ee81c313911d4e0e287de8ea31d441e083ab15491d4654883ad15111cce50983b91191043601883c7021918d631a87f10e661f1a31ac7510c6a24fa3a8c1dd038626fa39ec7f103b61f1a39bc00f18651cce0ee81c50fb91c8e3a9821d0e451ae636b82210d711cc65bf841b01aa204c02546cd8da20d6c36443f58da61b3c1fa86cc8e3b1c743f0472186b21d7238ec71d03a207744a4471d9356070c4e84719863e0cc4504439381e20e4a38bcaff0eed1b7e49783a9122d19a609088ec8cbb2ee42204605901a02dc43e40f596ca03d43028341067a2b420d2c03f03490b06334865c82530b04094468383ea09bc0f9466f84be24b2334c669045619ba33fcc27165d19a633f873c8ccf00ac02f465d8cce1974334467f84461c5a337c21f0e311976110865c8cdb1c7436f46618cfe19b433046638cde198a33fc67f0446087c3a8466f8e6608ac337467f8e4208ac39846638cc61a0a336c66d044219fa399c753043e1cd2337c2230e45198e33182210cdd1c7611582230e391cbe397873707ee1cca397c3ff07f21cba644c48d09b92aae5558879067e2a32643c19901460da40694c85823a1902525ca6b048e26ba3c7c9911496093c561478b8f1e0ffc1fc878a95832b042798abe990709ac0f94c81864e2462304c4db0c1116662cc88b0869f028c1a74c21892e01b2599c01f16652ebe0bc8c2085070a0c3204b7f82f22dfa3c3c3ef0c8110161f984050f0d14663a683610e95061e0c38518974b028c1b6471f80ea01cc0c1404b80960c0a32dc075175d167e05081708adb01fc0c14549829e025a20dc17717490f661ec83e10a1e149a0a4c1790cb504a62a3841b0252052228dc35f0e3d138e2b084e2825b112409685490ad905260a4859f0a352dfe0c080d48cb7060406946038cb61bba2b6c6030ad91a2611086889663007c598868091072af44418ab4926324c41ce89188def0b0434543f18dee1bfc1f886f48a33109c28c84db057e154c5bf82d698ff1bfc1fe86f498fb1bec1fb86f6975f055c04b491f8056018a1c3c38707d11b865d7871083bf247c0ef85308cb7196c10f86e08843063c15d842098f701ec1014779880a1d9c1fe877898f304740dd4c7783ae06fc3f14c758df60d643794c258dd2086436e49b7936e26ac0df89d0936f075c0e589489043078c0e481d51295182e0c5841f0c162f1a0a5c0ff029508061518200831303f40c44819823a09da0c4c2c103111a8e07e81010d451a3e07e868e8ddb20643768c25136d1f6e41089af115a09444b8414d829a1f6a612c25104ca25da454c5750231207e0c88812903b15cc08c47d3903a078c0eb87d2903b26ac0ea881e88431084223c60b088d1bb640c88ae8dcf207445446518ca2196436fc6e70dd905c60b88c250dda086436f4be197c21bf2310c621183d31ce15481828e0f107c3834c7196322c1e583887b10e20c944394c6d98da1bea637c0dd06fd31b61ff86fe98d7007c340803d166131a630e85b101c5274e10589d298af047413a4c2b98561692626c01300bd038e24e80e2904b209437e4be997d21ad2152c0f305492ac62e285a70335220662686fc8a1b033462b80d082e33094359414d8a1a1f0412688008297052c0b8814c8b37009c0cd4189884606242cd814c8bcf179c359865904361b7a3c8c8810d662ac432c478f8f220fdc3c74c6782c60b320f0c1e1038e252a335c28904f619aa3a0c28904f61d024d2c1df038e1f0a454c9a5115209444b64c6580f2024a631c02f00bd31862c08b0298bf1dc41fb877698bb0fdc3b84c538066314a62dc051036d1fd63e181cb0fad1f6e28687da8b97062c2e542a5854a08ea395c3ff0ef91ca639483ff0e551e1e3fa878698b306441b680d498af06641b64c55801a00440314c51808a010c13b4bff80162ffa142c2850d59193e14286e88c8b2ec4320c64107fe1fd22f3c645043a08a432745b58b6a179c59b4b7d84162df24d6c0fd0d19191632282230d5513d64d684f518a126b64da84f71359314e03a8155012d2096412865298a313cc4d54c4f8dfe0a3437445cb8222172c16b4c4d8d5e089c3744c4b8b0e0be2624c0bd16a9311e2c08c17982e1c42620c2230db930e60b08066975f2ebc32d4c25984a088411386aa984b1ab410e86da984712642564c218302033260bc3ff0e1518863108056981b088436e4be987fe1ac25f0c6dd04421ba25ecc115053119465ec8223044219425ecc6db0456193a5e9c16301291a3e080868e9797011c4904bb78dfa136c38048819102194411386448caf0ffc32b4881845208ac356421181420842373c21f0dbd0ae615c82bd056a1b9a15cc6e505721bc243fc881064a21fa4cdc0a103220352427c3310672213a428c99b067e21425ccc4f30df9220e193888297270fe417c4b8f89ee1bf25bac07701252d6e0bb817f01992cfe077823882770abc5e1813b012d2cb60638b278056024a567c19102c92aee0238302956706440664ab1844a1bb24d4c2230959268e00882029343087437e41af815206ba11ec02504791e9e23d87a680db11cc0364609882e1822240c3b50901) (ReplayFast.packedGroup 6 0x125c23d83e50a6e0dfc2fb85f50b1218b4318409b813611ec6598381078600241cc832d12e625bc06e850b07ca0484041837f0f92253c2c58bef0996118424b8976825b099404dccb307020f0c1e7800907320cb41a08a670f3229bc04180dd07ca04844ec880117de2f6c53a8471092e25ec04d838d1296307c25785a509de14d42dc85870bea2124179812d06f90e360eb89e68137125c19c832d0c3a188c2dc85870b5e247459b82f305b6026a1c0c009001a0d041c08a7309220baa1c0c34104ca25d2172c349060500260908cb306820b94232838107860f3c5ed87fd00120baa1c0cbdb0ffd0b96659834105ca0e045ed81210ffe0f0c3fe438185ca32cc1cc8339065a0d0406e838d14ca29a418c831717b6100c1a183490ffe298401e83e507010e3665983cf05ca0bac090800887031a141be42e599660e6419c832d0682124424582e5071a005c01c838114ce29ac53a8cb906320c5c61b8a6f08060d0c53180dd07ca30fa1c0c32d06820e041328cb712e50e06245849101f60ce4196837904ca25bc4b88319062e30dc201834307010e36659848b0922118c1cc832d06820e343fd896d92de099453347fb8026036407d8319062e100c09c8343022e0c141c0826514de29d4531849707ca30f21c0c97712da25cc1c0849707ca1fec2fb438d87860e3418c8a649973299c4668a72996f25d4466896e996704846594cb586862132659c32d068201c23fdc5e905e50ba6203839480e30b9c5d182e908ca1ffc3fd800d00e223343fe4cb18912122c52f4caf849e098413288d894a332bc126825f14a132be488824711d532b60d3821698d707746354cab84162472654c4870a0213724a8c40712a1329e23384dc994b0f8446683dc994704745918277034e0a7a576c19102d118261b0860895c70a7c13a45f9864a17e24ddc8c917611fa612889648adb11dc5aa41ff88c611ac296407b83fe01ec2b647c38382070c3f4475d8eba26ea3a8c7510f85223619b833511192b5656a8333067e2bb256acae306722b523dec7bd0a9532862678318993712d425b846e91370cc444d4bf7977620ec21c819517ee326c2be8573194632840a44ca382322e8c1f780471742060c409809d017e0c543f84ca1817e022c0ab8629169d327e4538a5f049a246a25ec46908ca12f264ec46908ca12ea5fbc08d190e2eec41d8439011a326c64e800f157611ac1ca8bf6993b05241f74c9b8af220ec21c83f099332ec449e8c5682cb2e840b24adb86922f2a498cb210f35226e170860706660cbc44d483192620edc1d08ada8d6b1ad4418814510b5325e0358584858309ec1604c95816e0d1a60ec3e517cd0eb60188c1c870322844bd897301ba0eb4285838087570eac47583a911c50eae1e083ab14dd324e2478bf0827304e407c4b9788f207743408b97188930ae615819a992324f405688c88a4704d40ca842f02d1147e291851f08dd1e761e78c8c827b04f43ce4b9b80562e6a16fc19705bd323e0cc845497ef05241f6441188de0c3c208413f827e0ab236bc49f17ed192e32583650dad323624882e6985f1234617479d8272005a2a8c00d0f390b5e2a882d69917028c1a94c77806a0bba342c68505e9316e0408318986700cc03c8090985f133c2374c1588d2137a5ddc42f10752ee60628812973701e400b4b818bea17fa5b2c07300f20d420fcc48f167904ae1e889be80df16e403781f902561612568c485185d2ac600d80569477169434044478bde08362d786808137026c106418f831e111a186c08306190f9e1f3881291930144464491995f606ea453c8a704ca093c46d48c989460c0a453c8a704a225aa44cc46908ca1302363c93512320c8c49346bb87862baa116cab104591ade0f48b808c93040c08280a48443121c25d421f84421aec326821f0d8d073e44c88c903b6073c49f46479476130a110c6490456088432346498d6e088c3244a8585da085a4e4c017014a011410b45c3837e074c4e4420d89d62e6c2e1820c947707bc25084ba91a31ba415e87008e5b1cb45078a37078223424e8c463182901860308041008e0d4a44cc9f5113225524dfc03505d126ae58289fe8b8717c42e14979805e17524b0c49f097d23a624384690a8612f2310c1d512950d1e01e84f308e6078c310417382e60d1a06dc0dd01b6296235ac143028e231a28dc21d0a351ab635a86ac803b0074474410d82be0432240c0210901252e23f8978927b128c62d444985862eea0bac44902e924be243893c919326fc0e08960913307144dd489393ee27ac19f88588fe322643f8833106720c7c4424875912621d4198833910e121d643a833f150d224e5508a8f066621ea447c31f1509208619e832f10e914e629c853b14752026007801300c51fd6197831d14111cce39983b5076e23523f8c7f106420ccc56847f1911a0c6c44947398da20d843674723936e1c8a306c60d0e720edc1ce89328fc7121c26f47d7891e2f6a39ac323111d1cb639688d507762322396c3bf077a284a391c95d144e07144de46c584321cb234ac69506b61a6a067c19906d2033a35cc0a1019913e627c82d28d6b1c8c10c82270e6918d63eb86348d5b1ae436244fb89f60b4a146c6ad051a1ad23f0c8270fbb1fcc0ee89628c571b24367835f0da113e631584f88faf208463b87f48f03)))) (q (q (ReplayFast.packedGroup 6 0x4e62c284c30afa15fc6128be8825b04b40f081388b1b315418b458b808e2f4210cc58b037e08622c5c85703ae210a2c2c5770af605c2034c8a700d114d629a81708aaf15d42bf811888f7121423d453597061e42296c48d0a1e14b2237c46f09a2085228ec27118e513be268861889b3057c41d449b975a126a257c465182112a61928a9489372c6410943898712045e08b83ec81f3029c07c447b80522d5a238c19901a5118633183f70cc1113e13d871a888f111c48083b51221111e1db83b9156d10f65d68b18871b2c14560438187120f721beca89073e2a421bcc91b0762245a1b7c20b09962c5400181f686d72b5444e8ad5112e2b54198888a86230c440e581d712990c464da81bf13a90c0e2218441080e0f7217dc3d318710bce457824912ed0896112894503962672112c1d7037e273210dc21b03ae06fc4e7421b934e072c4a342198396214a0dbc44f036e086c10c8670836f19941128724836b028c04e831683432a7c199887882eb212c1998984827304b44a081cb131504b60eb85c2824b22ac04b40f986220d4206dc561191102ce51583b5141501f626887e480ab1abc02a865280df279c12688d480d3327c4cf402389320682004c009067e278403489c3004601bc16d896a80df008c0e584f3093211cc6054069804611cc196833f0012295419c8a5713c213cc4b589e105b6075c034406b863201bc26c4069816a294c025c4971815006e00d8c948047002419f832d14aa0ce452b802313860d0452d8a5d00d2012c25088db016601ac0088083042a06da035c33f0012297403488db0046270c1968a550672295c059834114b6012c043807d008a013403580cd032e036c2a18a4104e61af206dc89909860dac18b407d867e002452e806911b6008c4e1832d14aa0ce452b80b30682296c02584a1010e06dc0378407081601ac03e8b1d0272060c00b80cb006d01f603e88da816b0d2446440b383d201f64b58259148101be1868bab062901ae19f80090682296c19c8a5714ba114428283768097236c043817f0302012403e834b022624842038a5314b203e400b804b06de10b421783eb07ca0e8434f80890cf5012e06180368047002419f806911b6008c19c8a570682296c1968a5500de01f41a58113062e2c64203846913ae036c025806b14a600fc2c685bf016501be19f8009033a01bc4eb832d14aa134c0418217040501be19f83390012295c52e8505067e00240378a5314ba2784655820b0b7616cc07181bd038e130c2a18a4080df002419f8a5d0672295c1a08a5b065a29541a489210022013c18a840b0306114c05a4069867e002452e806f00d1044e03e834b062901a60348341067e002452d833908a2295a059ccab13c101a6004833f13860ce452b834114b60cb452a80b30806101c52c80690a7a297c285839f022615dc1b6411386860d24529849d007e0f9445c82fa80d301a43bc40b5867e0ce40048a57065a295458c836d06de275c27680b113c2082c65585bb0b8a08bc0df896a816701a419f83390012295c1a08a5b065a2954186843d13ae132c05985050aae0db452f8343069211ec529849d007e02d452c8c2d01cb11ac23384ba816b294c285861107ca17a417d40b386820cfc0048a5b00d202ca037c33f00122974034833914ae0d0452d832d14aa12840378a59080e30b4233850508a212ec059c56f087901be19f800914ba02cc037833f016a0e7c65840b5867e002425080e5097614f405a40e5867e002419c850514ad02d61cf8a5e80df0de4004833f0ff201bc0f48127148101be250833f0672002452b806f0a0a12fa038c1b9036a012410a406f80120cfc3fc806f196101a619f83390012295c1a08a5b065a29541cc83d3078e297c52c847b0a1601a43fc8adb14a60f944f080710166270a038c49d065a0cfc0048a5500e20d0c58c8b7d13ad02ce016804503d6018a038c32d067e002452a849d007e0bec2f785eb0b82162c655837b13ae100c1864069867e00241a08a5b078e29641e98a5f0a160e6419c8a57065a29540348a5317f60d2424f89d71242232417f801113860f8c18a840306f617f44f085c1195501a61cc8341067e002452d83c707a6297c52c850b12d60cfc004879700d101be19f800914b2142c3cb833914ae0cb452a8c3712d6294c034c06903aa2782004c34100de002405989be80130d04196800900de01c4179879311ce23944508637079e0f0c1cc88eb11c6142c03481d5118501c603880b311ce2fbc3d840b3967a0f442458a7080df0bcc004832d068201bc03880b308e623941e783c311d60374471406f86820cb4004812d05e602cc450806f0606238a059c47307aa26fc1e883cb14e60374536406f85e600f400d8009068223943ca879306f2101c18688a1117a01ac2658c6b1476111c2c280b5016601bc5f3811301ca168206fc34308060c4a034c3e5007a009419c832d129616942d685870bea01a42cb82f905ea0dfc02b849b01be049405981748607111c60e40dd87ca125c29b839f0a16037400282f90bd6161c2f486150c3a1844254851c85e7002419c832d068204b4179809b14d204ac47042f391ba04ac530412d94ca04ac46f409b986e0d24175800b001a30241814009865a0ce4004800d013603ec175849112da1b9c61b87da813704b404d40dd8a16) (ReplayFast.packedGroup 6 0x105620a860e8f5f048c09387ae91432514450825b1259113e322829885130a2422749cf939e07ba4eec115052d275e08a829a93ab057439b49d3877224da4e7c4a112312736110855d13a101d60188074938f127c1f748918636224209bc13716cd270e0458b4e936b123460949a78e3e025a4cfc91903e526761488c0703e504a607e8128933300cc4cbc46505d5004e0bd801292cf03240608182802731ec2348918802300440094251931e259c12888a2837302340dc49778c52018a4b5c98d12d623f239bc737165d249e2f68ba6907f2cec1f4483d877a1b7a1e0c6df07822bba009c00b0025081623682049073320449342cb907220fc192883c854f0a9c0aa82ca92e725cc1de83bf152125ce54583c1155125be1dd88f887730edc1dc83b315c125b631682cc92d70934523496980b6025a3f4c0ad06e51d2e3f4874a810b14bc5b38084929f2d6c567494996321fc2334c6691005251e0c18115123106e60dc8ba1022a060a009c013139105a60bf817b02d1056e0ad81570305251645088ac927f2eac1b9491588961002271c48d09c52396541826511d9225e44b8ac291c72c8459648e1832e034a46fc57f0af612ea46ec02b16e9097612e899891b7121c60a84ba8cc703ac00b406f80de198a46bc9d3145122f60c8813302cd22e612c825d12c922be09e840e914f03bc08f48a184b209744d7406f84ca01ba44ec4e107d5226e4c289f1037e271a44cc1c703a6252244bc265120d222e12f826111a921e643c82590482238243cc8f5049a290a1e4c3c91919215e4148bc890a72174505832114111c6656b8719143e0c6c508467b83222f122ddc5bb0cf62292030cc8b00c12146247846e909f121c4b0430786920c1a272c17f06a62d4207bc0f70a2630ea23ac47509c921260eb86ae90870f4c57b483b805a2c6a36fc6df107624cc1dd891490770e8c1d2891a8dbf1b7c49b482f927a301c1498b229057103c18a47ff819209a23fec18317422c6a39ec0c5017e1fec0c141df84f220ac0ef873c8ff7053c58d47f9808a07ac579418f857e063a06ec47501b91fd62358467097d1fa61fb87488a5711ac29547e58386066a106c20d0c451f261ce847a83f707a40fd47c783aa11ea2f9c00b0be51f160e48c48850b0a1c14247c3805a041a3bdc4a1097d1dd63ba877a8f6311a4592479987ca2cda3bac3f70ee91e5e236846709bd1e560058c288b33161c60e430b8b3209941854627801a189a20fc41f031d13361fb84cc8f2712242a087c48f1b0d04508476f84ca235a3aec81905311d364f18a2b049e25723a1c9f912aa093c4ee44fb89b613ea2b2c56505991cae1c283ea8e4b2354461824f113d1c6e3b784fc8d6b013c41746b1974e059a34fcba102cd1a1604184d3040519ee4cc825112d102ae05580168ce324f45a588c88ccb123c24f84ff097615bc64945b589120f3428785410a551526573846515f22d4c03c80330c7a024c5a8843315da0f2c588407580ea15220b9c41909ce05ca259c03501da0f2c08544b18b6a069222bc4b308ae12c2331c7e912a50f9e1f3892082730acc09c466186ae226a32ec1bf0f8508ce0148ad0826f04dc119464383ba2cc20c4c1850311172e13e85ca839b17bc49f8955039a1f1a31fc0a306a10ac615882c4848725c44c28243115912ae0c5828b095518e65638993049e2932318c631073a0e84477463191ee0edc544462d832a10e40b3423384660ac230ac4a103d62dda308c15f00f218fa1e7c3cf1709183e3bd842b0d3117f62fe87f514360c6c50745fd943228941918a0a843f1ad450041b7836e087a2fbc85f14120cfc50f45f1890e13722f7c7c30eb917ae54b88768bd328d42fc8a1a8b9f1e3455e8ab506462b12184c0a1195905ce2f885cf06b60c240b986428bb310e404845c5863627ba1bec37d076a0e7455245c397020dfa2e0c36d06ee16fe0518354834b12740d241cf825a073a2ddccaf14a116160be817902d114d6056835480d701ac28ec57709eb15f4636438f921a093452742d1909e214215acaa3135e094c561406b80d6130c2bd888084e7243c4cb8265159501ae03586ae827304e41308a50827304e4459824b114104e6124826312f501ae02385351192019448f8c870b0a01ac2b78c1702722324587856f05da04741f68bab192209cc15a857519450ad628e862484e7011c031802f123e019406584f503ae0daa035c53500ca011c48f806b1192321c37d822707fe1ba42bd86fe80d714d4464804700d6019448f8c870e1501ae2c2853505da2c3c08e83ed11920194023891f190e018c0178c550272128c64882731286034c1a88b5d03221684035838f0822124c14385830a7e21d2139c8c9190e0bb408e8357016a032c2d982ed023a2f1407a82ed023a0fb4312827304f2063420982d10c1e176415a857b0e5516ce2d080f4856b1d340c78bc7056a1d0a2c2c119027214d464884a305da2c3c08e83ed0b0a23240328047123e321c031802f005a15bc2ad83e10ef1168632e84428b0b143c246846e8a6b04e45d6821702fe05ec0508639005600bc10c822506e20ccc39141398a6a112c2c28be9008e018c017891f027224f410c82250b420cfc18845a18b0a24f409c812d0aae0a7a29ac5350df615f44d086dc8a6b1ac449e857d0b0214d20f0c1b50fe1)) (q (ReplayFast.packedGroup 6 0x4b42c08b5d11c21a840da87b10cb104b628e834f0b1a05d45f7802f032601742cf851d069e16340ba858b17de00bc0c9805d191614741a7858d02ea2fbc017819300ba2c6430c851880bb0174022812d09360d8c2c081b6832705d4017858d0a3a06844a181cf03260a1435082870c55073e017885912aa0cdc19c89f313ee131c1e7883d118906860ba802f0b162fbc2c6834f0a3a017402281cf06c61604142823d0ae6324a0c9c19912ed05d628e81750f0a068431d8193108e074e2bd84bd03c1064e0d0863b0a3a0d3c2c6817503261e143c8858106c62c0c0e381d317820b443fc894c834314741a78b4502e9064e5a2887482eb1474032819302ea16042cf4175832601ac0328c8b02ea1474112828a82eb064c2c6851d02ea068427b81d70da1064e032858d069e18ec26781b511c20a1421541518f86064c0a88b708cb3073c31544d389a619321aec79b069d08961a7851d06ba2d74470809d036a1e6c234863b06d62c9427b82250d650d761a7851d0c4e1e6c31d836b09ee19641ae87028b1b0d3c28e806512860524390870b0b162f6c2328c8b0b191c862c0819710261c5e57f87210e2d1e160358961090e18ea385c51d069e3154032829f0af21c2c645851d053e01ac3c0863a8e172c643cd86190a3218ea358c521191105460a886b08d43028c470464d8c3205c2325c88706562b321b1c64b06c60d8432645fb9172227c12d88d486bf098c4b24011802205c2125c24b04c225c2070c47901c109de2fd878504ed0d3e032834f08e21604050835f0a3a05c21afc4ef0a3a20741a7c35f0af60d7c2b7894112f201940a4881b0b160fbc1a78bef0a3a05c405080d30cf6064435381e5071a1a841acc3590e1525e64a084ee928b065c4bb49418fae206e40d806b00ca05241f7851d10ca2d744a048658d4e1d2c1138c5e8f0b00b44a287828ce327844ab435f8ce221941af806b17de1e12432c35f00d614743388785097a217e3f187f08f0b2fa4322829b02590d7e3c280651036162c1a78bef029214741f7835e8f0b25e440d467180ca052433887868e4b15844da406f80de1c923c0c56f023113be3c0878509de219a3c2c339063e217a3c0c86114320cb451444ef8642287a1fac46909de2c921acc3590f010d7e1fa878b0e4621941af835b094e1e12432c865064228724baca9710e1256e1f78c7c92b319145d88c8707e20c5421683e091af0d246048aba908f05c44238618851b05c41468c710429211e5e089488d8b211c4ac832712b507860f088e0840f126c10346ad91ae276a112c311044a0cfc10c451b8a362e74433451b864a25d228cc6ad0c56146428d83590d8925d6196885c8e772eac5b985348b3f167c238423d93ee21644f889f513da08f44aa45e79392179a32bc46908ca12fa145c519051618aa103c30d027e081a140cb6711c108a660b82290cad09f613e828b05021cea4a2c191174d133647487e286bf0d7c26649418dba268435745398a7227d429b89f891cf118c60a45c593e217144f548a188da329a44dc00f16f10e3e1c7825f048e239a434ca1314420c9c434422d88f2075c11647ff93de216419389ea8f8b03043ff431d80761f12107c3570639004e10780129133101c1e18465063200542338394912b133c652451b844e146a448c51d18b1143628e850c90a723144aa883d84ca27e240dc94510a62864193886083430684546480584be098447f46cf93d2255412f88c4851f02bc0c1428d851e0a321c3c641070e1de2254c6cf066212a2367ca9906362a821dcc3af10090de61dc837888831104367480b9382285c3cc8a2e900b0ed44e9418591422f5a094c18502511afe62886be8fbf09841258974868b27ec1a289fe8f4b0cec51246a193fe26440eb8abe89eb0c745728895064e2b4a18ec31d09e90e9e1d3883d15b918ee35088670c762182350c6a114160cfc51446a186720ccc50844418d420cbc19a8a8e82eb05d44bf44098886110420483dc8f47043c32046a9971a07d2350caa1150e0cec54e44279042109c19b887085af0b5c35484250d411b3e5538a8b06622a72210c6870d9e10843604789900a0cfc40546f780c6011c500442b93d60ccc42c442790422a2a16bc42708561e2215ec2bd05ad1b0e36187a3064a1e92361c33f064e206a1e0caef07822b6436f465d83aa26c227ac6c316c6224225cc0cb0186060a20fc6fb0e021ba4468841e81f712e427a406f81f601ba0f2c1e50dee1bc2305c6e90c1615bc38041c98bde25543e581c9128117be2f7865d03aa074c3ef408181020c520e0c89b1132070245ec08b011a005a442c41d0e09203e0468ba08cf70b3433d82c68f9b2ec463e413798f604da377c57718d91a4e37a83fb0df5079615e82bb0d25076e37781db132a076440741db83b607943e646ef950225f40ee8802851f0a3c14586ee8e8f21f41a08aa88e0f22f4163441d883a1c1a361cad316c622221a2c34513f91afe08a8017030603cc13b413d827a316a298c7670eda107c3a3427d8d8609f435f431d866e0c74197888483bf077c298482190422a74199887694830a740e741c192ba26f40e089f0943717b407883dc940f045414e4a0198aa0a0a4ddc07908160c5243fc87f065a2bf240cc9bb103127864638265140d251642983330636217a307cb671565) (q (ReplayFast.packedGroup 6 0x1e243cf436b86d60e9c19e833f154d0e9e43d833b10ed0e5e4538c7286f3040c0a786b5002d0dae5478a8b068221c21b1c1b30d4d0d662458c7683bf12a4547888f150d015602a81df0d5d01561ac828d00a90d662be8054850f201c09088f4844f1ebc5b041db8646287a0e6c0ef047107261828a85134506ce0e681c90bde2692038c4a100e106361308a7a80ab31b435780550aee0a1c37d84130dfa15ec374822706c20b3a02acc6d00aa145c1ac86af0df606cc63e86930a421c042bd86e911a2120c0ed818d0df106ce29e8054823732640d9893d02360fba02ac05518d9063642a82cc80ab14742b78055056631f4349857b059a215437d86fd0df21c040c6860886bf122c4b043598af60a12079c0f3055d0d56472897c80ab0154636434f81de08ea02ac0550a8a2e342bd82850a3a195c3f1856908820a1413ac357083d015602a851d18da151432b87e30ad215ec13a834f09162cf40b681e50cd10d3e2a286570fc61fd463e8693048a0e2411c87cd18ae21d405a82f084eb15ec28e86570fc61af41a7848b097e12845d78274869f03d4107836d06921f3202ac0550af631b2188c42710422a1a02ac28500aa1f2c401826110190b7e1dc837885070f94258422584c219ba10dc8971321083e3038661111a2b7c19c888880bb083c27a805d0c95078637582cf0e0904e609c85ba82af0edc1ce890880c30e3c4ca405d867a1cd2008c05d123e010c032802b0e7a07842bc805d123e011c0088bef00860194063851d005617541f786a700c21c8c57f8358802300442bd81e08023017448f804700ca147400880c7018a18a45e4815709ca17f20f0c1e100ba247c023802b18aa160414141e183c2017428e8011123d078602e891f008600ac2ea81e117aa2b8c14e828a83c3019402e80c5123e18a402380c70056175414281e108aa01844dd829f0b89078628e84c30c8a29045f4417188c62e1a0a9c35f113d018e28e811880bb0784035817100c601745e884b3008616041f581518af6190202ec06302e200b402e806518aa20242ea80c3019605445d387c30216054c099857b05361afc2e88224843317b4085419384de1ff2031c1e102e200b40c9806282e301740b8806518aa00bc2ea87d703c22fbc16f836917b6119418b86af04360c44196821885bf05c45e8804303c201ac4ad41938a3a00420b8c1930a3a05c4146c579098508f61e086df077e0e9a0b8c19302e208f42bc85730a5108f60c98581032605c410b854518fd085e2bc829e83271a4c0b8c28d0af20a3402e80650186078428e857b069e05c430a835482e30a342bd81e10a3a05c428e81e1051a064c2bd8363069e202458482170d7a0b7c5cc896a842f1474146806506c60174061823d042d0d8e146857b03c214740b8834f06c6185402e851d175a0db21b1c28d032615121aac21702e10d3e0f0806b0f99064e146857b101231540f0806b052e2ec428e828d00ba0194061836d06aa14fc0c942f1952e17ac4ba832310e50a36178805d0a3a019406181e118da0da42c0857302320a32178c29b03c201ac174cbb116d50b7e47d898b049a2912114cbe904521b82165c2cb10720cb419f891284fb11e43b9427783ae11ea0f0cc5503c108f61fa86b083c307844048065047a09dc0a8c7c305be05840a84277847a078440487c300ba0194065802d00c60a1442c862902a627cc19e834113d61f5c4fb423d83c200b411e85810af61bda11ec1e110121f0c02e80650186032c016806300862f14085829718a209dc2e885bd0c4a054c2338bdb07ad078611e858b03c22f4402183ef0af231f211ec1e10af608f41a7827d0a7e0782168c8cd08da0ba213ec2d105e2078439983630af609f4429436385a20d740f042d18e66078411e82f100ba15e41688bb109f90d762bd829685e30bc41ae853d03c10d7628e82f10cae08f4652817485e30bc411e81e10a7e15ec1a7c28511250bc611e880905e205d41ee83e1194a101c26242f183c2151411e805d0af60a5c5d882d191ae05d212fc55b13a108f609681e1847a2e8c11e81e10a5215cc3bc41e180ba0784032828b04be0a6a0f0c23d00ba01943bc83690f36078211ec23d0a9e147402e8065047a0b4463683690ae612bc18b817485a31c9424683d90ac615d414f82850d9d0a0658480ef81e603bc0c1423d847a0a6c145423d847a162c145829f0b02191211ec23d05010a2e2fd885285030f7459d806e847b0174032823d04bf05d446b8958847b22540f042258c4a0f5a0d0c25f03410786178886904ca1b120e9c1d310ba1e3450741d383a60cec19e886683a728d419f8862834309344ef4193994a0f74236830f072d05d628d85f680bb14741a78175005e01740c981a1002a020c140864c834306840ba802f0326250c4a241a18a3a0d3c0ba805d0326134c2c58c8b062d064e0ba851d00ba226c313802f0bcd01760c9805d145205d42c58bef144e2854430802f069e0d0451287bf1456037451183c311320bba0c9c7d702eb017428e81750342064c0328b5d0d4207844a48469164a074c1b589b70d661aac27986ac839f150c25e41a18c76064e032817511c20274350835c82eb05d4035851d02e20194050814908e20fbc4324175850a01744f8863b053e04b628e878080bb0d3c28e858d02ea2fbc017819300ba) (ReplayFast.packedGroup 6 0x319c1f08163053212d40998b7f0e620fbc38d4133859a022c0468b8d18ce0f84163813312ce138438d41638ae60b1c63382cd0266323c2bc808d01162f644b3413b8a3a122c25d89c716d503de0cc80a306d20352054c56f0ef101a605480d1015204ec0348573032214740f9841b16fe266c40980f70a3a193207bc5730586146c32540698a3a04ec0c880a903e6266c06a806901ee0ab46038469036a05542bd8be111a20d120aac169053103de03482bb03e501a6054813b0322266c0f9851d023202c40b182af052614840aa810900d203dc11e83df0de90abe16e851d0276058c0548c8f0b0504ee09d856f055e04ec0f985750ca90abe09d856f03e602a420d813b0a3a0a9c148826b034e0ac4342863f0ae6192a153c2dd053104ee05482c5054e04ec1488b4d168607cc20d8c0f00260aba09dc2a7058a02a40f9826b01ee079428e811902760e341ee860d0ed10b161538138827700cc04b812500ee04ea153c0a9059a15ec5a6858116fe26743c3411f8dfa0d8437d404f809e047a054c2a7190602a42ab812d05310a9e1538138857709ac09c42a7815214742ae811880ff09b403f8182815302a40d5c57b02d31604636414d8c12229a034c14d00de01a401082ba82ab118c2498c53123104fe37f86e30b961ba2054c0a90af202a416280c903e60a6434181ab12ce1c7c40781f3147e0da4464809700320d1a054c2c5019203040f982790a3a055415382930ade04fc02885210152270c0f28bb704e504fe2b780c9018207cc1ab851d06da1634179808d06162eac0b4813e86171a1409d42f383ca18f4181844707c214c209dc13b181e04e2153c1550cb105a617981690c122bec1cb4155858a032406081f302aa014417689c3059a15bc0f98a3f0615055616280c9018207cc2278155035218642b782cd18ce0a9c44888bd061a03c42074155819203042b782cd0cf6055434184bf08d211ac2b787ad167e24aa162c2c503e619742bc86548cbb0b140f98baf12b60bb41f680f7027119660f98655947e04e2274c4f3045d10761f78b6a858b107427480a115660b14151861889d310740f98a3f0af207cc20e8a3f0a422ebc4ad441d975e107427480a10ade19ea274c41d0a4213a220ecaf503e60c2c1b488c9068f0d1c20e430b883a195437684f3061513a60378af5068f02c415dc14d0dda1b9c6358347024222c215bc43f055e0adc15d86e4887f13a434542cb887e048416546558a3a305a326c7170435192e38b87da855b106c4cf407b855a01ea1c6c38d1355183e5db8a04887f1b0c3074225887e089410746398d0e1a74253869a8ba31744365462b8a3a0db2295c9cf03e913a63448690881b303437e430b861629dc4dc824d1275102e0288016871f124463b434f8dfa1a3437486dd03ca2edc27442a9881a2212102c4630a5501fe03f82a9040a0d3a17ec2fd17610bce1548168848721e41214061871e0bcc0304081881602022fdc87f1105073628e81cd01a115f62be85fa839b2e9406640f3839a31ec07946278df210643804625865e284230ac33b064a2492307c817102a0cb43d04609976220fa212c2471185107651f806e8343231c0d08956881b1074212870e877720ac20643a387760e8c518460780e602ba2feca0b076e233a2fdc65d104517de51683a9146d09763da890d03ba229212bc5f704ba095c12989b2883f107c48045c590ae1e521b7c1cb06dd0f9e5ff85c4802705fc00941b9832206e2042c05b010905de1f38be2828f05dc3fd41458286051c0a288348be32e840b54103820a040c00b414391da29fc0a1886e82cb06540b2443d85121d04111866a8113022432a413f861a04fc39d43558426194211bc123024e1eea079c23901e608da15ac43d0d09098e052821484bb264c12d8ac684ab098c2f8825504ba229212ac25704aa22ca131c355100a263c13188a2831b063415a825704b626420c6c2b5031a26122fbc98914fd17c612c825304b624422f7c929064221020b4c0ef04690246455821502d202421fbc69907ee1a5a27ac26512b90d161a284f48bd703b444e45e783da00422eac00f1899067e397819f04461e2a2e8c769094e1daa21ac435180917166138b9a8b7b079c00845bb808e199a269c4d3180d0c060f4877a81532a1405480ad0601167e494832710810de60ac83788b1b03045e6458b93fe28ac130895c8afb078c0eb87d486cb2c041b283610ce90e965068a13074a283a29acbad17060dc2186cbab061a14d2258cb5b09622b3a20bc4170ed914860f98293180d146e1358c0e849309240d089528a332cbc074c67f01ce03a44b344218e72108227ec2ed021e301a27ac95714061fac4fd8681007a1d6a147cafb04de0a3a269cbab1192084a262c1a703e512fe0f98293123112f60f9829e8963040c082860e895f1f4c4ae8a2703ba1fb2055c95f146607743f740a7814e02aa254ca6709070c9c436424b84961e3a22ac499185511062b9837688572f0c5d94417882e1d9214ec29d080b043c2024427826a10321e7c3cf0c71107e41b832712090fd6193892887b323a42f8424b8496292a1e7c7df1366091c5394225994210fc02e421b843608944d78263115909fe36d827f0db10bfe17f830108d230d21e0c9eb10b20cf44f943bf8e7e315c5b543b992e623bc4b788fe874f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e425088c9060a1abc0f48a491646301c26980ad00ee096447587b904d2065c32740f981f204e215bc97b090a007207cc0f905632004157c1eb002103e607c8a770f56297c1578a6b0a02121c1808244855f25ec4f381d508f60ab6197839917da29ca07cc0f9054f2e3452f429d88f207740258680852311e4025859a840f081c53340638ace018a13fc27f0c0503e60048331067621b453580f914e5090e5f78a5e847f090c032883312f6079c53a823f13ce271431185af04660b6c52f82738f5621b2121c2730486279a139ca6b012e29d428e8b8f13cd090e00881e7138a031c3eb8a5f17061b74254820b0d0a276211fc9e703ae08fc4e281e70d5d08fe4f38499047e135c535423f93ce12640ce81d708f212b427683710ca62eb462041478be60104005814702b218a211ec84d09da0d0c1b841538ce2222c0a9422589161dea10fc6c70c2a245c194891284230e941d185f6841f313c1b541df83e200420c6c21f0d1905ae0b58503103905ae0ef80698a0601a42ad811880d305ac2bd806882d705a4034c06902d6140c24680130f020a7a034c069091e123406580c310760f8416f86f482d701a4247848d090e15140bd80cb018620ec09940698a0601a408c40a98ade0a7a034c069031a083c03480a9031a06442ae816a825f1514636406984220634281848d090e0464063808d011605ec03480750ade031c0098a0712cd01a6243818d018e05ec28181190ae602a4108848f091a119c1f08069044a04d409783950ade0a72112c08b011a27744b340a98a06046421d85730151084628188a8841f2d6c098801083c3078420b876683bf140c1bb418d831a140c220418d8a0604620c2c0110f9e07c20bdc1f500a905262bb8650825b139c1ad84fa81ab004406a40f982be1462062c0c1028e259a04bc01100b604b425b82eb012e04b42bd864e812f031404b801103d62eb40f6812d018e15ec28e80f917c2224a07cc0630ade04b204bc0c5012e18aa02ecb4500b9031606280f9012e2f2c0a4895a818b04b429e80c501f2004404b81ed0a3a05ec2a88717030905ee4b48010818b03e4008809703da147438b80c5031a147438b808b075a0612062c0f9012e00440f581ed0a3a02fc045801100b62d1c38b80c5050208fc1d6824281f3004407c817b16ca14ba0bdc0a301f203140788c8b022e1b5a07cc011025a03e400a809719161b5c1c4817b0722045a0bdc63f0146034c0c88c9b061e089207cc12d0ade00440f68097025a12d405180d30a5e03e40bd819103be147c221820e83bf004429780a301a606442bd8551039b0b3412a417b81f214743f1416f84b628aa0b1c51d176d04b66368097802207ac0f6851d0b02025c0638bef0af232743f1812d077e0daa096c51d193a1f8c1b48c4f160e04b4189413b8dd2147420641378b02193c44940978af2025c2388bef0a3a32740da885e812f15e404b801117de01e40f685810a3a32743f18c4f03bd025e008805b17ee025a096c42d18fd04962b7822081db127c17240af808202ba072c60d0de9027640e8376806f00cc0924013802604b40098543013a0344072809d006e022c0a78b7f0b8a1364081869281cb027401b873701a1027604e80130af206440e6809d032200dc01880c1028e022c2f68017013f2bec0f9409d802615ec01b81bd0a3215e404e809e819f0e1420a409f80ce0e6428e80b10ade079404f8bb715922ad4408856d007600f44e58ab9016a17ea04fc5f300ce12cc01a83d10f0622bc20a83ce813b004c2bd856f0599004e28e801311b600dc0728baf16b6033c0cb8183013a027c09b858101d904de072801316b62ebc06781970306027c04e8813006e019c601851d193a248418b80f5078e0fac5b540cf802603945d78b5b053204dc0c88829019e073209bc299006e004c07285f318da033e067892105d1004e07280d118da147440e8c7f18da160400980e503321ae41ab851d096215cc1a7401381ca2ebc5ad8037002620a409b8ab2802707cc07280370276058c0bd8013098a1a142af80f480270a64009816e82f7154416e8299098a080c2328b3c82c703940f98b5b054e0a4413582b0827703941668b39133a2ebc20e4137813a040a072c0370a3a04dc072873700ea0464045857316fe1714076c1030ef1039609b80e5006e1cdc0af808b032201d40188b7f01aa17144098b670cc603b41dd85690c4e0f3a09bc037006203040648519028e060c045811509c20a642c0864081cb275401bc0690a8601a428e88db18da01a401b80e5175e2d6c4a7851d033216040c186b9193a02740da8203026e04ec2b4843718fd04ee0f2885b140a0cb44fe41378a3a10fc15b80fd04e620dc079c32d1209039601b806903d214740728c9d01e631b409b80690a3a327401b81e903320a6409d87ad014201fc09c413b8a3a32743f180f715ce2e34108845117c21c62079c19705222e0c0798138826f01a45c6813387c231fa01bc03700d215cc2a18c6c806f01a40998137032e15ec066813b006e2d9c5b5838118fd04ee5d7813a826f01a409980d1125e2ebc5ad867b059a05ec04e80a302ce07342178439062a18dc165413385ba01a42a180690266058c5c687790abe0f82099c0690a3a0b1c166808d011604cc1498c9d022a19ec050813682670b340c88069171a) (ReplayFast.packedGroup 6 0x299c1a18079186602bc2728159124d02d603e89c5000e29d424c897b038a000c0568a6a801302d40048a5e816b01f44e2800714ea12644bd81c5000629ac01480ac801301f44e2800714ea12644bd81c5000629ac00488eb004e02b64f3808381c2135a004c9bf0a3a001c53a800314d60f445398c8f089a1ddc27b89e6800f02b400480b1000e2c4c52f400792f601f44e2800314d6020c400833310da121401d81c3000e0ab45aa40ad800e000c5358031006a21b41998a5e8013001c056800914bd02b660180068107090c00380970013000c535832f06360ccc5398a670c2221b2003c007073223ac0048a670106297c24582ef001a003c1d983a114e60b44537408391d6000c53583ab077a29cc1988333080e29dc602886c8013000c53580090636297a004cbeb000f279c003800314d601f44e2897b0012297c242831d0666200443680970b7500260038bef0012299c245800314d60424190886c801301f44e288010076000c53580bd12f606fc3328a7708fe2cca003c97b11d6009c0018a6b00fa2714531849d007e279c0df847b14be001c23f8a7717de200405e80570b26161c2d8876308be299c04189d8800f25ec0018a6b14c6279c03e89c5037e11ec52f803f000e2fbc4004007817a2cca001c9e700fa27144bd81bf015a29dc23f80b514ce000c2d2861d0466252c52f886d171a026c53a8a6309e6307a001c0b514ce00244bd80ad14ee11fc03e89c5037e16e42d885f501c6298c04d8bfb0692297c4ec8029099624740fb886d0006001c5a98c2b08060bfc22e83e3070629bc203833b14e502d6004897b015a29dc03e89c5037e02d4436832514be2e340198a75017616942d485b10b8e2c540d184e900722004058805e817702b453b832514be0ca4539897b08fe01f44e281bf0b3604ac47540b5815a0cb453b4009815a29dc05a800910d902d603e89c50416276410480b50d0a299a05ac0ad14ee02d453a84f300fa271424c820b13b225ec23f81bf064a297c605807712f602b453b847f00fa27140df86810b3620044758ba30f6e051c08140b580fa271410589d900ee02d45968800816b01f44e28b8d14be082c4ec80ad14ee0c9415b8206815b01f44e280ad016a08241058bbf13b102d603e89c501f202ec280897b016a297c11985a50b6206fc0718a63109e07bc009809c81f302ec4bd807d138a02d452f82330b4a16c42dc80ad037e031c0158b7513b2082c071844514c62b6c53340bb92f601f44e280b514be08cc2d285b1015a06fc53a80bb1002031c015823f16ea07c44ec806b0416038c53140bb893208cc2d385890b4a16c424281bf034626a430d40b58f5602b605a80ad14bd02d603e89c512f606fc11984a90b4e162460d8a7509322dbc1fe827681072c640418bad177902b60fc87d710020484475407d817602b453a89e7016a13cc53b84f714d603e403e886d016e20043eb8a5f12f608fc52482db0b4e162427680b103ae0ddc2c0822b045e298c5fd84a8845f2f943c88533168108ae0568a7513ce02d407c80b109ee29ac27683770b0219b205dc0ad14ea279c05a84f714d603e427680b106ee0dc42c08bab0ca101f64f380ad14ea02d427b8a6b09e629dc07c822b044613b4058807d023215d42b9893f0db501f603e80950892046205ac0f9016225ec4f380ad14ea08bc53b827314be02d453580bb10da09dc197831b14e6299c30884cf17f20eaa05ac0ad14ea25ec23c89e703ae09cc52f8c310b4e162460f8a63045e29dc07c80b1054e08fc1768b23016a134c53388dd09050a9e0568a7512f611e44f381d704e6297c61885a70b12307c53185ad0bc603e40588801016e176c4368399016a299c1918a7317a62fb409c4273845e29dc07c89e70fae200405b8272845f08bc4bd80ad14ea0a9c531829d100200bc07c80b10f9d0a9e11780f912f6279c0568a7503ae11e42518051054e299c18283e30562200434080b70b4a169c43683290bea16245af8a73073212b409583c308ba23ac6378a6e856308bc02880f90162318a153c05101f202c44f3809b14d602ec05e886d100200cc02f422f81f202c44bd89e7015a29d40eb847914be30c42d38589064a307c5338a6304ee0cfc198833b10da29ac53983490c222d4c203860c81f308bc53b80f9100201141538009163e21b2153c0ad14ea279c1178a6b0a0e2e3a117c0f9100208fc3eb8a5f12f6279c0568a7503ae30c42d38589149203e440085450a7619e422b8b6f17ca09dc27b849514c60e645358abb06d21de207cc05301f202b40fa80130ca503e64bd89e7015a212453a40ad855e2004056886d13ce25ec0ea80f90b920a9c52f848b016e2c4c59e800b11d6096452481e906022bcc2768209045d03e64f380ad10da0abc40080b712f607542cb82b101f2298a158c2a714be02b443682b114d60c845338665001229da158c05109420a9c52f8305119202b4436809b069a299c1968a7706563064539882f0d76145442842a793ce02b443682af100202dc4bd81d5186216b42cb84a9066629ac07c8a6300a203b207cc03d156102b615880f913ce02b41538a62856f25ec0ea801f08fe066c2d685e3171a297c23d82b706760e644758c3914e50a9e01e82a712f607542428c31166616b405885e3012a0adc0ae88ea815b01444bd89e703aa)) (q (ReplayFast.packedGroup 6 0x32a4483404181721ed404b804082af02e43da88c7121a055c27684f713a22284483803b002b231c0eb80b90f6a1f5c20f8c2f002a000a0abc90d01721ed43eb88c7038a231c48081d71862169c2c4827708ae111c0ab8533091a2fd20e2c90d12020e6413b40b9918e02e43d58837016e194c28e80090c3204642ba813a8173231c48080b90f8e229205cc9010732111c0ab83af017214b200ac90108f6107c1cc83a9002a24220e1c0350f050226044868c834b074423a418d920a2c6445f41778a22197a007c89907860bbc006800f05a105ae0758035021503a60af80e91085056e1e18b5e828b11dc60f414396ea002628e800882830b8438c412f80620de2092c1911385044e35a817681a70acc12440b98ac6158448540958532131414f4009903a0464092857500121e0414c400989a2002405c8113023204942ba812f177e239c08f8011025e31ec06981910406154414981e70c8a072404a821a825f00440f38b82824b044c04b8009025d044e05c84d10fc6046400480d1004a05ec5df8b4d015102e60b5882c812b08043ae4065828a050c43b814111f10026246882c8007000c48d80091276019419f884080cb019449c88d5001224ec001891b116609dc19882df125a0c9405c892880cb01943e08095116502e61cc80690c19025646a80091276000c48d833103aa24b419f847b10820c941cc860d05be24a4034cbf9080e11b40898395108a03c201dc0c70081002628e8009034a24b40368841007601a404e406d818e0272004c00911fe049c3e040098a3a235400488b3099a212449c400991aa000c48d88b3090a00a428e81bd033616942c385b10012004c0f381a5117624b40638841064e239c4948057124600fc092405786922aea004c51d00120274496403b8006246c28e84df099e0fd2004c00312361474199831b065e04644208929126e10d404a400380da000a003c38b0821000e00180650f8222cc02b851d000e00ec45d80090319015e00180650f82122c28e81bd03861dec45d4007800601943e08b8d108202e424582eb001e22cc57a851d00ae164c2ca85b90b4e252c49d800708b2056c4608c9716da08c415080010f2e08ea0adc003091614744164007800601943e0800711a902e628e80b101720ddc496406d9166006c49d8003171a21040ad81bd129616942c3848b05d6003400582e700da24a400180650f820ce41a0892d126e03b41e1842d124624cc18a803d07ca0d0c17a415b80061474146406d803624ec0018b8d065a210200dc51d1039000e00187c10036210403680c711c502f60178b9480db24b400d88410f5624ec036831f125101b649c801b10821eac49d80030f8200bc0848ba308ca2b9c5a4807909e2147419a893708661f9c21683e70eee2ee42708c5c8037006c49680030f821f5c19c893a8037000c3e088b30fae24ec00d894b0b4e16240e28923127624e44598479183e13cc46a401b8006056c3e0400391aa006c420806d017a24b405889390f5624ec279803303c6014c28e8b5f06ee22cc00f829d1246026c36889290d52000c1948651126e22ac2ec406d9272006c42087ab127613cc0f180530a3a01b436880130d5101b628e8676803724e400d893b091e02dc04381db125217bc195892d126e081c4918aeb0d7622cc1cc893305b6190c03685a5000a128c46482ed09fa17d41a683e308de14241bf4207816e081a0edc939016e021c0ed809b1246081e63588b283b7014c28e892d01a213dc33b401b8036076c49141f7807a001a0edc32d1252026c2c84125893a152c22f8124809700a423c81d7009619f20d2c06512722e3c46a41a38a8601520adc1bd002104961a1815a80cb22cc0088bef1236019449681bd03d6235445d82330b4a161c2d881251796248c01f849d0ec6117c494815b96322302092cbef123623540f588bb046616942d885b9037a2eb40ad893b09fe068c4208bbf1182082c0718445124624a424f84cf0249068e5f7891b00ca0ccc496415b97de246c0328331125901960328bef12350196282809700ca06f40f581ed1166235445d88ff046616942d8815b1246038c0d2820904ce10f42bd82c082b7025c0238adb0cce167a092c487024a1372032c09700c9020e3de823280db22ec041884102b6246c3d5893b03a2126400f867d0b4e162403688d482b7007c0e8867d0b4e162424c847b07fa184a041c8bb0346020c0ad893b038a0cfc48d41c581360cb449441a383a2126401d801f0cfa16942c3892317262e5a0adc8bb010611e40ad4083803e24b445d81d10932020c46a418d824e23fa0adc01f0386066c2d385890076049c30d88ff0162056c49c8c2308aa088c46a415b8a0211044974015899e101c4668015072a119c2ad850317e1010e243825f097501063338c010082010c0ad414782da063207cc0310125038619d81da8177199c02281de816b028406a40af80663192056c013053d01f6406824f0fed009600981f480331c7c03b826d085500260f48224800f0754599400385aa2674104822c800325ec03e89c5000629ac0038a75038a12640008801003e02b2000c00700fa000453b823f03bd00064bd80b5004a21b401388eb0052297c0008019001201f44e2800714ea12640e28479000629ac27884ad0c3a161c2d88b1704122e54531876305ee) (q (ReplayFast.packedGroup 6 0x2d603188f5171a23ec47c8b5f17aa1eac00188fd0a9a00cc1c285450a6e1dfc2b9864080c7018c47780b501b22e3441a40b580c623bc05a848f021102d647d80d9106a018c477835711fa0cd447c8bf3016a000a084c0d9106a018c08488ee81b3065c19c88fc80c7018c19888fc80c70c6c19788f311f2133c03184e304a900ce28b88fd00661ecc5d1803b07b500ce47b8003035e23c44518a3b013623cc2648b5f073223dc285803308e617d42d18499116a0bb41f1837f01b204d20d7c5990c3a308446241978a3a050c08c418991f62f6c248813980060cb419f8339068223cc47788f511f2003c04d88f701ba23c205ac545094a14dc47a84f109aa141c3be4069816a0e6409c88ef067e0c9419d8331106a23cc47c88f500d218c209ccc8d000502d61cc8517016a0e7c47b83b111f2003c479832d16be20d205ac39911de1d441dc833f064a0cc441a88f300d223d203fc0b7065a07dc47988f101360ce447a406183b615ec10084ed040608a400880550022076c0cb8203040213b41048575040e186405080b517062ce414d81af00ee01fc1ab87c5010e06c40dc868d17d2062438684a702722e24030418987fe062438a420985ba076a103c20317d20804101821d0e51080e2c081da840308042bf81da8403076c2bd8c4683f7147437e41db8a3a22020eac51d0232183a0e8c55d07b1072e07d8054839306445cf88bd02da04142f841c781ee1a520e2ca110bf228220dfc0090c31068607588ca832b03ec0f9409180ce0644048418f80662e345c8854480930124303411b82361d4a0a3c2cd028d06360188bb1037622ac2f5801682cf28fc25e415793ca258c12688d281a706840698425113d05260a48a290c4a28d20a4c14914160cd4507414986621e920a2c06f04d60a2a0a1c5730ade31b209ac4fd1156102a092c55513a214f4110401f803e1f92076c42f026a06540b34081869203b4040862b08a61ad2079c97f067e2632028c43100a1038e15c85ce81732edc41840b18d6a2482057c1251565024610c802d00620332047c51d012e004c2614083894e12aa036c2150ca10006128806d00060934000406d849e1dba035ca7912fa1f2453e40578dba194c11186fc80a30c34315404b8846063a01fc0c317ed00e60de80110c69005601f890d007224045c6803f121a00e44808837002a2fbc3da4015914a0054487804b0c42231a025c015121e012c19c8906809700e44808015121e012c481809b01e5012e01c8901007e24342d285f50b0e012c485863716260e641e1800b12121f44093879911b223b40fd88b6809700541a0890e807f229401c8901006e005448784a5007e1ed412e8051120e012c41b894b065a169448285870136015c11e890280970144483804b1216229401f87b5003e129412e8015121e00e4480867d0b4a161c08484650652241404d8ae7196a240a028c015121e012c19a890a80970054487804b120e014419c883680a3012c4838051120a00e44808037015d012e00a890f009600544878057120a01ac196883680d7129401f825d0f6a229401c890117e6000c29b820d08ad015e01f87b5114a00e4480809b053a240a028c015063e243a01fc039120200544878bdb174611942488003007e240c29b8051078603744844051800600e44808037002a243c48585690a9a1dfc1a08329106e24146198b490b0a15e43958774809713cc463403f8072240401b80bc8073005448780390662241a01cc8a5118e0144486803f00721ed400a890f09e6012c48184a300ae023a028c03f00720abc3da403f916e005448788c700a2243424c803f1206229411983250b4a169c48285b90b6216241b784d7117e2fec483403f802a243c27981cb007e07140a2820b0c3a22fc2c3861f064a0d0c0364051918e22dc01c87b500a207b40358903114a127401f8015121e11f401481bf010630ac1a1820b064a0632036cb191209014646388b700721ed447681c7114a08cc2d285b100a201b400a890f08fa231c4528029046616942c385ad0bc6240c01f849d02760be417185810af60f8c1f9406d80721ed445b88c711da071c45282330b4a16c40288015121e1b5c62b806d041622fc342808f864a2412036c8c700721ed403588ed00da12dc144406d893e23b446f88c7006e052413f4051916e08245d680e31796240a01cc8a5118e075400a890f0f9211ec19f833b064a0cc44848399106e242c4828069120d00de46380390f6a00dc45240398a3a005448780971732243201bc015121e11fc058805300da00e430c8b8303ee240c5fd80510946241462183050d260cb41928389106e240445e803680db0054487890701a22dfc20d831f06622414480863d103e152201cc0b1002a243c23f81f71206049c47681d50a3a2ccc30d8039116e301c251893d0526310c0f48c1709e62432020c8250c3204ea00ac0b90f6a1f5c480808f002a242c19e8323065e20dc4828907018e30141f3852306ed005604780b90f6a231c3cb88e700822434048890700da00544524091971e2432020c08f01721ed43eb8b450082107a047c57101721ed43eb8901118e055c485833d06460cbc41b8905120e00ac0a18079180a031c048808f0a460ddc2bf813a82af055c45241c598d205120abc0b90f6a1f5c4808157008220dc20f8333099e) (ReplayFast.packedGroup 6 0x3c467804d82421fb2023c00f09ea233a007c05103f201943a6802d144e0194515853714520144026800f12ba11e403383cb07a2288c512850b0f4e18cc31785af0b12252c6228861142a01a43f6804703862cac0e480bc80d300b45138065145614dc0078a2900a2019c1e88a250796288c28587a70c6616bc340895c80cf05ac028406587aa0146016804d001e257423d8a0a809b06f400884ae801f003c50580b3075e0e745128a2300ca003c0598a0b073a288c1d783c51449003e0268a2b07620e7c5128a23001e131c08684ee809b0e641c7402d80ce288c016839d07360134505402d92ba00b4512805113e2096c12082531456278c4ff848907a605da028c02d144a014424483d30a82081401940518bce014450587ed12ba1d342c58069137a07a413581a100e101a657885e50b5e121400f4051805a01365fe8a24805b00b42f38069005a25746018a0b090a019c51187ed15e217942d7804d13fe091c4f185ab003e26f2026c5dd0bea1504244805113c61f440268a14805b27c401681270fd900b64f8806900ce288c4ae802d0482094c4f189ff01d62c2c2c7826304ce043c3fc86d7137a07041418a1480d3019c601841307ae1bd2033c06900ce01ac0a4406989fe01a42da874d0b16144c58681d105262732035c3cb06b101a64f8895d02de13fc0924067878e019c61c858a80cf019c1ea80651415019e28783c70a7a1492032c9510281010602088ce80af2da429b87a880a315643c9404d893e00ca020c9f104b2257201fc237050d00be1cc872d16f60842011c02317522da2013c37d0de9005600a80270af600bc28e811f0c1500be00a86fa804f31b400ac573002a009c2c0802e802b16042b98027007e0b343468199018620ec0f280fd002900fe0138197012e15cc2bc81e5059a0e34647842d0a3a1a34389871102521c22013c0510286009c0cc801100b2016c01f804101222e8c07681650b0219ec0268293023a14a41c980e4809b009c2bc8298808316040088059087207242bc803f0286009c14c867b023a2daa013c04d007e010402b8c871632025c0cb8471004e114407a40278b02077c2bc8c4f004d015e028804d8b0215cc16681e50022016c0cc8041009a26b400a404d8f062c6c08380e702fe028403d404180820134008805900b62fdc06180570122114403240578b02066402680110262321c0cb805900b610e42bc862d00ae021403388af0966083a033c1970022016c1898997041d015e21c8bb4809b15cc2c080110332016405f804d008210e445e81c901de24aa020c5730b0214740f282cd00820752026c0bf018e15cc2c08097032e024402882cd009901460638bf6809b14740f28015071a1a8a022c51d023d009e022802700220f540f5854517b6118c2598c6318da310c034403596ca19ca000c05100022c740be817903d609c4295804d09420604077814d006a08e4233823505022cec07d81bd0976134c2bd85790ade0a8c0fe8255002e1a4c035810503c900d60bc818101de09c411a8281009a2c7426982a303fa095401a801680030144000848900cd000658e805103d600043a1805702f20604066865280af015c30280b710d6093c425405780fa1f2a000cb1d00de0004073805680df1224028806781f6128429e84ba80af0004594824480a3004458e8054801711a42328032800f001c02b848b17b6072a003c0670af2015c24582eb001a0ddc315800706be195c3bd85bf06320b9c5ed8bcf06c5001e03383770af612d431580a300ae122c175800b05ce2f6c59e8b8d00de2ebc5ad8ab30a7a001c1e183ed060a01440e6400785ce001c2b78415059a095a037cc7d00ce0ddc24582e717b62cf45c6856f00de0f0c5d783ec80df0ddc2bd813b028e1c1c0b6406780ce015e03f848b00661adc2828535028611ac293808f00ae2e342458b3d05ce050c03f803308d61414293808f06ee02d403782a505ba25b205ac50500fe122c0a1803308d61adc29a8527011e0ddc59e85810ca2054a03fc48b17b601fc07d81a280ff15042458bdb00fe004c2bc837680ff122c5ed81a280d30fa45b5406789162f6c323406583221a7a031c5c3080100ee24381f48067130407d84ba805f0b3403381e50d1e0052013c02f0a9e009a017c003005e00cc04d803a805f145c017403380661f5c0018265131a260c196884a80772e8c1e18bef0fae09944c38981131603744c6402f80662fbc01785450076032c00880590d3e31b42c085730d1a0b34032403b97de00bc0c24033971a00ca013c07f101a1f5c557802717de1d1c019c0c70175009e001806900c62abc03f880d004e00ec43e4027931e009c1968032804f2ab424b8027002206f4148827d09e614e203fc1210005018e00187d700c501a60018bef00c7048440640339536026c5494003816a01a447780330f3a000a019c19711fa228c23f88c500d223bc08487b300662e3403f88348067065c47e80b500c623d403488ef11f6036441a815b006504260cb88fd016a018c47a806911de2fbc5d1818911f60f0c019883481b323ec05a806911de1e7409c406980d2065c47e406981b21ecc03488c50f8e228a06cc33f106a018c47a803b016b02d441a88f9032e0d0447e40b5832e23e405a88ef067623f205ac8f9016a23cc3d5832911f902d605a89991691)))) (q (q (ReplayFast.packedGroup 6 0x10408d85730276011c3a7877d0ebe000c3bf404782760fe43ab87270e921dc4275808280830a1409d851d0da21b04364818b025a15cc36a4033806600ee2bc8b6a806715e400a8041002600dc2c083690532059c40c401b8002066400a86b88007062c096400180020184000801b000614742a184c28037006c00a81970a3a1f842b98bb68037000435740038002005402a40018182066400a851d0036000400185350c3206a413482268003005400d81ef0af200ec25080010062006c0198255000202342c085730599000601d81990b02011c25b8049134e313c0004049808e00ec24484b70942005400d86a901820664045894700ea196c09940478076005400d851d0af2191a01dc01503ea006e2bc8015002600dc0f980c10b02006c09d829902ce09bc02880d30ae619ea00dc015002600dc2bc85810129002600d800906d60bc4267803b09be0dac2818310803701841e0400986d60bc42678311008e002404b801100b2016c09e84b900360da45d583c1027614742ba857b13a2190463c81f080370c441b5801b0c55011e1b582f11262011c1b5809d0621011e18883670ddd010e079884a8083160410b403f8afa02aa01ac0350bd100ae2f3803f00562fbc04b8581055e2c84593804300820dc4328863a8087025c0158581055e2eb4328803f17de04da020c53504262eb44a4403f903a00ae01f80970056024c04b8b20807f00fc032809717de00440f5800f0082010c3f8857b056a0d52021c0410af6004402084b700ca00fc00781eb012e20b41aa404180ca2fbc020804300b90106032803f0022003c0f681eb012e2fbc3f8849b10ea067c62b843c807f025c1b2403581c20712017cae90a8a1b4a016c6a505ad00663ee81e303ae1f6200bc03102b2053c0168035007e00640f38afb03d2005c2bc802f0d06069c0d681930e3e0a3c081834d031a0fc2017c0170af2055200bc1ab003205640a78afb007e00b40af803104f2013c081801704322f740238041022e1fa40a18357009206ec230834b08c611ac0ff842715f200bc0f0404182b2053c00c8afb009e00c4081803505260102023c159029e006457d804f0062040c0d58577008d013e0d58035003207a40ac81e7007e00b438f868306ee15dc14c404780820a6200cc03f029e056401880190c52017a00cc03500320a540b44019806a06540f98b8d02860464018803f0126057c0a18031007e31940ae807700320aac071404197ba101201fc035005a053c0ac80310116259c06380130286039c2708115002e013c57d81f30a822e2c14c8581070d00d6016814f006200d401f8967022a0d744eb403f81f200d6016803501160a7c2c0857f06ed00d604585790aee0dda016c15d02be053c0ac803109b201a45cf802d006a011c020829f052e15dc01f818300ce0452020c04100d2053c0ac806d00d601b4037804102b21a0c38f406d808e05740ac815f00d22e7c0a7806c80df011c01a802d02ba05640af8069173e053c14c806f00ce2e9a037c02d0532011c01a806f00cf15dc039807700cd01be0348041029e0564035c09f0205011e0ae815f00d213640a780310392022c2e284e118f900d626c80350022011c0168035053e15dc26c8364806b05740ac815f00d22e7c26c814f006201ac01a806d96422e9a01ac03102b2053c0af815d09b201a4020806b013e00d4081406b973e07245b386b506a631d2020c5e700821364035804782b2011a035c5e70082136407c807300f20d4463a4041808201a4035802d09b2113c2a0801301f62094007406b829e05640978b65016100b6016829509b231b2016c15d02b2057c0348b9f09b200c4008806b00da01cc32480a716ce04bc024802d00de1c7412586090d4d01be2bf8b02805b00b4034815d00da00c40ac815f173e2d9c053857f18c100b60ae803102b2057c0348b9f00da2d9c3248073025e01ac26c824b0c1215ec2bf819f005901b60ac814f09b201b2035c159029e1364035806d830615ec642829a80d701a41e684d9006201cc097889d02a101a60188bdd0216045c26c871a80cf01b4007403f814a029c0db803e80cb025c1bb401982b20062028c031018901161bb800e804711dc011403f86ea2c0c00740378a8200cc0a18170804b04ec001c143000605a40018c6d002a000c0288061170606a40ce8619061214740cc8b5901ee1ae437f86fd0e0204fc3e286f302220acc0f285cd0a4605cc37c40038af2018400a80030a7e004a001c015000601845c181a90c32028401280990d7207d4134851d0a7a2e3450d83e107ba22f4181840902261702012c025019200540c8817900c22e0c30c81bf03ea001c4ad82ed17f616ca012c015032201140688737007d000e05080910dea0144030857b170618640df800300ce1a3407f806500d2066407b86b916be079458c8037043e1594012406580c207a4032406985521a3407f851d088624d41fd80d680cf01840508ab3011a019c5c88013031d019e0c880a1170606a455988bd01e21bd40df851d0171000e2bd85bd0c9e0404001406584f6000a028c06106121b8a026c3570a3a035405186cc808f14741ab8b350e2d0106030800e80671224019400f801e233c02680471456153c00788cf00a20104091801103da27c2020c00f0082257450585fd00a216f401c847a80a3) (ReplayFast.packedGroup 5 0x4a00cc02b1471005e4fb825912c5004e00881bd08f6258a006ca1112c6121400688d3003a17942d78963090a0084029819b04ca1f840ec8a3d006e27da006c00d147a005c009871901d200d2009c0310025005e0068a3d1422258c242817503a6009457885e50b5e0bec5028247003e094c4f289c10b5627da006c51d1422258c24083b50bba17842ef85870bea18042c4825b13ee000c433863b02ea074c1308a0502c2005c517850b001a28e40408a17101600f41f281e905ea0dec0e780de802f0f1c00b400d8a3a14dc00c8c1d1382285c183834907c624540064025876a0e7451e8951145d006629b81a48003000400c40178002022200ac0010ba9004e0008c64801b0dcc000c1fb001a136c000400d8066009c006801501ee00fa000c0270af2009c0008013190d0006013802d0002323c2168bbb001a0d6c01c802504f214743af8695030e1d52009c0390002009c0168bbb0316323c2168413001a005428e808700260afc0e340138016009413c82d30ba6185c2eb859d002a147416c85530ad6145c27c80130c72005c2e8402d801a00cc016803f007600e4012827906b61d640c584190a8e0af201fc35b0ec100ee0198162805b00b40134039804e06ac006801506b603dc3a240338ae6009a012c025004f147408f800c804b009401384a3002a06640008730804f000400a8b7f07de00ea012c02503320034013804c805b005407b4027802a07ba012c0150365006e00a80bc80330d9402240178852052a006c001001e002e00581ab0049002e28e81ab104900060a180008007005c39b4001835600940d5864f001a065c4fb851d0dfa00340d5800300020d5c06b800b13d5003613c81ab000209d2005c4db06760b3c378400792c628f413288d28007000c005853f000606ac0cb8279000218ac003801500260a5c054801b00720024137802700321d2c3ba800d07ed006608785a1003200fa013c0a31566207c03080750289006e00181ab002a004c14b80010c56028c35382fd015e000400181ab002a004c28e827908410066067802c801b00041ab851d09b6012c3bb400b800606ac00a80ad00160f2400087a28017055400140098032209a001c007002a05ea000c581000215e462740018006160400d813b000207e4019801516c100060048581003604ec01980010ffd0026001803300020da428e879b099e116c00685b70012036c2168407004d000e2bc8041002a0da40008581003604ec001800b0a1a06d40ba4041800600cc00d80010b020da400a81f5050a2aac1d3804303ba0102001c033002a001c0fa80070af200cc00d858106d200541ab851d050a)) (q (ReplayFast.packedGroup 3 0x1462585fe801f0034508800317461fca004c00d00122842006c00d147a258c00187f3000e00445ef81bd0f9228ba006c9630052000c3f983b5001e270400689f70022179c0de8a390932015a006c51d001e27041da89630052000c00687f2801f258c00187f30b7a096c4fb400d80460062004c3d5000d000e00980530012001c00683d5001e000c0fa802e801f001c00683d5147a004c4b18a3910ce005451a832b066e287c007809b142e14dc5cb4015800e04ac0064013801a300c003c8d3000e04843f9400791a6005c0ab85bd138200440de80130036285c003801505922c2451782670505004e4698a11076e) (q (ReplayFast.packedGroup 1 0xc3f9800d1422000400d8a168003147400187f3001a28445f78a39001228f429b8007092e003c1cc83cb145e142c002844b000100161f280630802) (ReplayFast.packedGroup 0 0x1614740cb80010dfa136c0a187008003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19294 : (runProg 6 (evenMask 217) (s19294,get4 s19294 0) p19294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u26 := (R (R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s19294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z7518 u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u44 (R Z2263 u36 36) 44),Z3729⟩,⟨⟨(R u65 Z238 65),Z6984,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u12 Z1402 12),Z7640,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u49 Z2549 49),Z4892⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z7118,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,(R (R Z1813 u97 97) u100 100),Z2897,(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z7229 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2108 u33 33),(R u128 (R u127 Z3300 127) 128),Z5825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,(R Z7545 u88 88),Z1191,Z1191⟩,(R u38 Z2363 38),Z3799⟩,⟨⟨(R u79 Z334 79),(R Z7040 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,Z7671,Z1447,Z1447⟩,(R u113 Z2624 113),Z5174⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z7143,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u38 Z1928 38),Z3003,Z5458⟩,⟨⟨Z936,(R Z7257 u82 82),Z936,Z936⟩,(R u44 Z2140 44),Z3462,Z6721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6900,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1290 26),Z7568,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z2398 u102 102),Z3881⟩,⟨⟨Z383,Z7081,Z383,Z383⟩,⟨(R u26 Z1519 26),Z7716,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2697 u100 100),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨Z688,(R Z7176 u82 82),Z688,Z688⟩,(R u38 Z1944 38),Z3112,Z5650⟩,⟨⟨Z972,(R Z7318 u88 88),Z972,Z972⟩,Z2156,Z3525,Z6747⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6952 u88 88),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 Z1306 26),Z7601,(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z4807⟩,⟨⟨(R u1 Z424 1),Z7100,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,Z7765,Z1712,Z1712⟩,(R (R Z2803 u86 86) u102 102),(R (R Z5325 u22 22) u86 86)⟩,⟨⟨Z716,(R (R Z7212 u82 82) u88 88),Z716,Z716⟩,(R u38 Z2044 38),Z3220,(R (R Z5767 u36 36) u100 100)⟩,⟨⟨Z988,(R Z7491 u88 88),Z988,Z988⟩,(R Z2188 u108 108),Z3637,Z6772⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6826,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1129,(R Z7523 u88 88),Z1129,Z1129⟩,Z2328,Z3759⟩,⟨⟨(R u38 Z262 38),Z6997,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z7646,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u113 Z2569 113),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z7122,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u38 Z1873 38),Z2912,(R (R Z5409 u22 22) u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z7234 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2113,Z3320,Z5849⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z7550 u88 88),Z1201,Z1201⟩,Z2367,Z3830⟩,⟨⟨(R u79 Z343 79),(R Z7044 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,Z7684,Z1490,Z1490⟩,(R Z2668 u36 36),Z5189⟩,⟨⟨(R u15 Z622 15),Z7151,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1932 38),(R Z3014 u90 90),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨Z949,(R Z7270 u82 82),Z949,Z949⟩,Z2144,Z3491,(R Z6731 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6904 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1294 26),Z7577,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u63 (R u15 Z2421 15) 63),Z4773⟩,⟨⟨Z394,(R Z7085 u88 88),Z394,Z394⟩,⟨(R Z1549 u90 90),Z7730,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2706 49),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨Z694,(R Z7181 u82 82),Z694,Z694⟩,Z2004,(R u63 Z3140 63),(R (R Z5711 u36 36) u100 100)⟩,⟨⟨Z976,Z7340,Z976,Z976⟩,Z2170,Z3550,(R Z6751 u82 82)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6958 u88 88),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1366,Z7614,Z1366,Z1366⟩,(R u113 Z2530 113),Z4835⟩,⟨⟨(R u65 Z437 65),Z7105,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z7813,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R u63 Z2815 63),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨Z720,(R Z7216 u82 82),Z720,Z720⟩,Z2065,(R Z3228 u125 125),(R (R Z5771 u36 36) u100 100)⟩,⟨⟨Z1005,(R Z7501 u88 88),Z1005,Z1005⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3644,(R Z6794 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z7529 u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R (R Z2345 u111 111) u125 125),Z3765⟩,⟨⟨(R Z295 u102 102),Z7012,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1425,Z7651,Z1425,Z1425⟩,(R u113 Z2575 113),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z7127,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1913,(R u113 Z2947 113),(R (R Z5415 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z7241 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2125,Z3328,Z5869⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6887 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1241 26),(R Z7556 u88 88),(R u26 Z1241 26),(R u26 Z1241 26)⟩,Z2380,Z3847⟩,⟨⟨Z353,(R Z7051 u82 82),Z353,Z353⟩,⟨(R (R Z1499 u95 95) u125 125),Z7689,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R Z2672 u36 36),(R (R Z5204 u22 22) u86 86)⟩,⟨⟨(R u79 Z646 79),Z7161,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1936 38),(R u63 Z3025 63),Z5496⟩,⟨⟨Z961,(R Z7287 u82 82),Z961,Z961⟩,(R u44 Z2148 44),Z3498,Z6735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6910 u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1298 26),Z7587,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u128 Z2494 128),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R Z402 u88 88),(R Z7091 u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7746,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2733 113),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨Z703,(R Z7190 u82 82),Z703,Z703⟩,(R (R Z2027 u111 111) u119 119),(R Z3201 u64 64),Z5740⟩,⟨⟨Z980,Z7380,Z980,Z980⟩,Z2180,Z3614,(R Z6756 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6972,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,Z7627,Z1381,Z1381⟩,Z2541,Z4856⟩,⟨⟨(R u65 Z447 65),Z7109,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1785,Z7852,Z1785,Z1785⟩,Z2871,(R (R Z5372 u22 22) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z7220 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z2079 u100 100) u102 102),(R u128 (R u127 Z3292 127) 128),(R (R Z5776 u36 36) u100 100)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z7505 u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u44 Z2245 44),Z3686,(R Z6803 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6855,Z35,Z35⟩,⟨Z1187,(R Z7539 u88 88),Z1187,Z1187⟩,(R u38 Z2356 38),Z3773⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z7020,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7665,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u49 Z2598 49),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u79 Z555 79),Z7135,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1922 u97 97) u102 102),Z2977,Z5440⟩,⟨⟨(R u79 Z793 79),(R Z7247 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2136,Z3403,Z6445⟩⟩,⟨⟨⟨Z88,Z6891,Z88,Z88⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7564 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2387,Z3868⟩,⟨⟨Z366,Z7066,Z366,Z366⟩,⟨(R u26 Z1507 26),Z7703,(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2691,Z5218⟩,⟨⟨(R u79 Z657 79),Z7171,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u38 Z1940 38),(R u44 Z3087 44),(R (R Z5598 u36 36) u100 100)⟩,⟨⟨(R Z967 u81 81),(R Z7292 u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u44 Z2152 44),Z3517,Z6740⟩⟩,⟨⟨⟨Z173,(R Z6947 u88 88),Z173,Z173⟩,⟨(R u26 Z1302 26),Z7591,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2510 49),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨Z406,Z7096,Z406,Z406⟩,⟨(R Z1630 u64 64),Z7755,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u38 Z2756 38),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨Z708,(R (R Z7205 u82 82) u88 88),Z708,Z708⟩,(R u38 Z2032 38),(R u128 Z3216 128),(R (R Z5763 u36 36) u100 100)⟩,⟨⟨Z984,Z7422,Z984,Z984⟩,(R Z2184 u108 108),Z3619,(R Z6762 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6979,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1394,Z7633,Z1394,Z1394⟩,(R u49 Z2545 49),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨Z455,Z7114,Z455,Z455⟩,(R (R Z1789 u33 33) u36 36),(R Z2881 u64 64),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z7225 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2083,(R u128 (R u127 Z3296 127) 128),(R (R Z5784 u36 36) u100 100)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z7511 u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u44 (R u12 Z2252 12) 44),Z3703,Z6808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6818,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z7519 u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2295,Z3735⟩,⟨⟨(R u65 Z239 65),Z6990,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1404 12),Z7642,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2550 49),Z4898⟩,⟨⟨Z492,Z7119,Z492,Z492⟩,(R (R Z1814 u97 97) u100 100),(R u128 Z2899 128),(R (R Z5394 u22 22) u86 86)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z7230 u82 82),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R Z2109 u33 33),(R u128 Z3316 128),Z5826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,(R Z7546 u88 88),Z1192,Z1192⟩,Z2364,Z3800⟩,⟨⟨(R u79 Z335 79),(R Z7041 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,Z7672,Z1478,Z1478⟩,(R u113 Z2636 113),Z5175⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z7144,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R u38 Z1929 38),Z3005,Z5460⟩,⟨⟨(R Z940 u17 17),(R Z7263 u82 82),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2141,Z3467,Z6723⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6901 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1291 26),Z7571,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z2400 u102 102),Z3882⟩,⟨⟨Z386,(R Z7082 u88 88),Z386,Z386⟩,⟨Z1536,Z7717,Z1536,Z1536⟩,(R Z2698 u100 100),Z5261⟩,⟨⟨Z689,(R Z7177 u82 82),Z689,Z689⟩,Z1977,(R u128 Z3115 128),Z5706⟩,⟨⟨Z973,Z7322,Z973,Z973⟩,Z2167,Z3542,(R Z6748 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6955 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1307 26),Z7604,(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2525 113),Z4809⟩,⟨⟨(R u1 Z426 1),Z7101,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1736 u33 33) u36 36),Z7766,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R (R Z2804 u86 86) u102 102),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨Z717,(R (R Z7213 u82 82) u88 88),Z717,Z717⟩,(R u38 Z2045 38),Z3221,(R (R Z5768 u36 36) u100 100)⟩,⟨⟨Z989,(R Z7494 u88 88),Z989,Z989⟩,Z2189,Z3639,Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R Z7524 u88 88),Z1130,Z1130⟩,Z2330,Z3762⟩,⟨⟨Z275,Z6998,Z275,Z275⟩,⟨(R u12 Z1411 12),Z7648,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u113 Z2570 113),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z7124,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u38 Z1874 38),(R u49 Z2920 49),(R (R Z5412 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z7235 u82 82),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,Z2115,Z3324,Z5857⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1202,(R Z7551 u88 88),Z1202,Z1202⟩,(R u38 Z2368 38),Z3832⟩,⟨⟨(R u79 Z344 79),(R Z7045 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7685,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2669,(R (R Z5193 u22 22) u86 86)⟩,⟨⟨(R u15 Z630 15),Z7156,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u38 Z1933 38),(R Z3015 u90 90),(R (R Z5471 u36 36) u100 100)⟩,⟨⟨Z951,(R Z7275 u82 82),Z951,Z951⟩,Z2145,Z3493,Z6732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6905 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1295 26),Z7581,(R u26 Z1295 26),(R u26 Z1295 26)⟩,Z2454,Z4780⟩,⟨⟨Z397,(R Z7086 u88 88),Z397,Z397⟩,⟨(R Z1550 u86 86),Z7732,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2707 49),(R (R Z5270 u36 36) u100 100)⟩,⟨⟨Z696,(R Z7185 u82 82),Z696,Z696⟩,Z2007,Z3177,(R (R Z5713 u36 36) u100 100)⟩,⟨⟨Z977,Z7351,Z977,Z977⟩,Z2171,Z3572,(R Z6752 u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6959,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,Z7617,Z1369,Z1369⟩,(R u113 Z2531 113),Z4836⟩,⟨⟨(R u65 Z440 65),Z7106,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z7828,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,(R u63 Z2826 63),(R (R Z5366 u22 22) u86 86)⟩,⟨⟨Z721,(R Z7217 u82 82),Z721,Z721⟩,Z2066,(R u63 Z3238 63),(R (R Z5772 u36 36) u100 100)⟩,⟨⟨Z1006,(R Z7502 u88 88),Z1006,Z1006⟩,(R (R Z2237 u108 108) u111 111),Z3647,(R Z6795 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z7530 u88 88),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,Z2348,Z3767⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z7014,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1429,Z7659,Z1429,Z1429⟩,(R Z2593 u82 82),(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R u15 Z525 15),Z7129,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1918 u97 97) u102 102),(R u113 Z2958 113),(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z7244 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2131 u97 97),Z3351,Z6117⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z7561 u88 88),Z1273,Z1273⟩,Z2381,Z3849⟩,⟨⟨Z354,(R Z7052 u82 82),Z354,Z354⟩,⟨Z1500,Z7693,Z1500,Z1500⟩,(R Z2673 u36 36),(R (R Z5205 u22 22) u86 86)⟩,⟨⟨(R u79 Z647 79),Z7162,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1937 38),Z3071,Z5497⟩,⟨⟨(R Z964 u81 81),(R Z7289 u82 82),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u44 Z2149 44),Z3500,Z6736⟩⟩,⟨⟨⟨Z141,(R Z6914 u82 82),Z141,Z141⟩,⟨(R u26 Z1299 26),Z7588,(R u26 Z1299 26),(R u26 Z1299 26)⟩,Z2495,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R Z403 u88 88),(R Z7093 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7750,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),(R (R Z5275 u36 36) u100 100)⟩,⟨⟨Z704,(R (R Z7202 u82 82) u88 88),Z704,Z704⟩,(R (R Z2028 u111 111) u119 119),(R Z3203 u64 64),Z5747⟩,⟨⟨Z981,Z7381,Z981,Z981⟩,Z2181,Z3615,(R Z6757 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1390 u95 95) u123 123),Z7629,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u49 Z2542 49),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u65 Z449 65),Z7110,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1786 u33 33) u36 36),Z2872,(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z732 15),(R Z7221 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2080 u102 102),(R u128 (R u127 Z3293 127) 128),(R (R Z5777 u36 36) u100 100)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z7508 u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u44 (R u12 Z2246 12) 44),Z3688,(R Z6804 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1188,(R Z7542 u88 88),Z1188,Z1188⟩,Z2358,Z3774⟩,⟨⟨(R u15 Z320 15),Z7032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z7666,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2606 49),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u79 Z556 79),Z7136,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u38 Z1925 38),(R u26 Z2978 26),Z5441⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z7250 u82 82),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,(R u44 Z2137 44),Z3452,Z6713⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6892,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7565 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2393,Z3874⟩,⟨⟨Z369,Z7067,Z369,Z369⟩,⟨(R u26 Z1512 26),Z7708,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R Z2694 u100 100),Z5219⟩,⟨⟨(R u79 Z658 79),Z7172,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u38 Z1941 38),(R u44 Z3091 44),Z5601⟩,⟨⟨(R Z969 u81 81),(R Z7308 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2153,Z3519,Z6741⟩⟩,⟨⟨⟨Z179,(R Z6948 u88 88),Z179,Z179⟩,⟨(R u26 Z1303 26),Z7593,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u49 Z2511 49),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u1 Z414 1),Z7097,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u64 64),Z7757,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u38 Z2767 38),(R (R Z5316 u22 22) u86 86)⟩,⟨⟨Z712,(R (R Z7207 u82 82) u88 88),Z712,Z712⟩,(R u38 Z2033 38),(R u128 Z3217 128),(R (R Z5764 u36 36) u100 100)⟩,⟨⟨Z985,Z7472,Z985,Z985⟩,(R Z2185 u108 108),Z3620,(R Z6763 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6980,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z7636,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R u49 Z2546 49),Z4883⟩,⟨⟨Z459,Z7115,Z459,Z459⟩,(R Z1791 u33 33),(R Z2883 u64 64),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z7226 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2104 u33 33),(R u128 (R u127 Z3297 127) 128),(R (R Z5785 u36 36) u100 100)⟩,⟨⟨(R Z1049 u17 17),(R Z7513 u88 88),(R Z1049 u17 17),(R Z1049 u17 17)⟩,(R u44 (R u12 Z2255 12) 44),Z3704,Z6810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6819,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z7520 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2319,Z3739⟩,⟨⟨Z244,Z6993,Z244,Z244⟩,⟨(R u26 (R u12 Z1406 12) 26),Z7644,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,(R u49 Z2551 49),Z4899⟩,⟨⟨Z503,Z7120,Z503,Z503⟩,(R (R Z1815 u97 97) u100 100),(R u128 Z2902 128),(R (R Z5399 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z7231 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2110,Z3317,Z5833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1199,(R Z7548 u88 88),Z1199,Z1199⟩,(R u38 Z2365 38),Z3823⟩,⟨⟨(R u79 Z340 79),(R Z7042 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z7677,Z1479,Z1479⟩,Z2647,Z5177⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z7148,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R u38 Z1930 38),Z3012,Z5461⟩,⟨⟨(R Z941 u17 17),(R Z7264 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2142,Z3488,Z6729⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6902 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1292 26),Z7575,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u63 (R u15 Z2411 15) 63),(R (R Z4768 u22 22) u86 86)⟩,⟨⟨Z390,(R Z7083 u88 88),Z390,Z390⟩,⟨(R (R Z1547 u86 86) u90 90),Z7728,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R Z2699 u100 100),Z5264⟩,⟨⟨Z690,(R Z7178 u82 82),Z690,Z690⟩,Z1978,(R (R Z3121 u108 108) u123 123),(R (R Z5709 u36 36) u100 100)⟩,⟨⟨Z974,Z7331,Z974,Z974⟩,Z2168,Z3546,(R Z6749 u82 82)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6956 u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1308 26),Z7608,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2526 113),Z4810⟩,⟨⟨Z429,Z7103,Z429,Z429⟩,⟨Z1758,Z7799,Z1758,Z1758⟩,(R (R Z2805 u86 86) u102 102),(R (R Z5352 u22 22) u86 86)⟩,⟨⟨Z718,(R (R Z7214 u82 82) u88 88),Z718,Z718⟩,(R u38 Z2046 38),Z3222,(R (R Z5769 u36 36) u100 100)⟩,⟨⟨Z990,(R Z7499 u88 88),Z990,Z990⟩,(R u44 Z2191 44),Z3641,Z6778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R Z7525 u88 88),Z1154,Z1154⟩,(R Z2343 u111 111),Z3763⟩,⟨⟨Z284,Z6999,Z284,Z284⟩,⟨(R u12 Z1413 12),Z7649,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u113 Z2572 113),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R Z510 u90 90),Z7125,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u38 Z1879 38),(R u49 Z2932 49),(R (R Z5413 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z7236 u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2116,Z3325,Z5858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6884 u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1204 u22 22),(R Z7553 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,Z2375,Z3842⟩,⟨⟨(R u79 Z346 79),(R Z7046 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7686,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2670 u36 36),(R (R Z5197 u22 22) u86 86)⟩,⟨⟨(R u15 Z634 15),Z7157,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1934 38),(R Z3016 u90 90),Z5485⟩,⟨⟨Z952,(R Z7276 u82 82),Z952,Z952⟩,Z2146,Z3495,Z6733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6906 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1296 26),Z7584,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u44 Z2465 44),Z4781⟩,⟨⟨(R Z400 u88 88),(R Z7087 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1552 u86 86) u90 90),Z7741,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u49 Z2719 49),(R (R Z5271 u36 36) u100 100)⟩,⟨⟨Z697,(R Z7186 u82 82),Z697,Z697⟩,Z2010,Z3194,(R (R Z5714 u36 36) u100 100)⟩,⟨⟨Z978,Z7359,Z978,Z978⟩,Z2172,Z3578,(R Z6753 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6970,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1370,Z7619,Z1370,Z1370⟩,(R u113 Z2534 113),Z4853⟩,⟨⟨(R u65 Z441 65),Z7107,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1762 u97 97) u100 100),Z7830,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,Z2859,(R (R Z5370 u22 22) u86 86)⟩,⟨⟨Z722,(R Z7218 u82 82),Z722,Z722⟩,(R (R Z2077 u100 100) u102 102),(R (R u63 Z3247 63) u64 64),(R (R Z5773 u36 36) u100 100)⟩,⟨⟨Z1016,(R Z7503 u88 88),Z1016,Z1016⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3649,(R Z6799 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z7532 u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u38 Z2350 38),Z3769⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z7018,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1438,Z7660,Z1438,Z1438⟩,Z2594,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R u79 Z550 79),Z7131,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1919 u97 97) u102 102),(R (R Z2961 u123 123) u125 125),(R (R Z5417 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z7245 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2134 u97 97),Z3352,Z6119⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6889,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7562 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2384,Z3854⟩,⟨⟨Z364,Z7056,Z364,Z364⟩,⟨(R u26 Z1501 26),Z7695,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2682,(R (R Z5206 u22 22) u86 86)⟩,⟨⟨(R u79 Z648 79),Z7168,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1938 38),(R u44 Z3079 44),Z5503⟩,⟨⟨(R Z965 u81 81),(R Z7290 u82 82),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u44 Z2150 44),Z3505,Z6737⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z6915 u82 82),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u26 Z1300 26),Z7589,(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R (R Z2502 u108 108) u111 111),(R (R Z4792 u22 22) u86 86)⟩,⟨⟨(R Z404 u88 88),(R Z7094 u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1606,Z7751,Z1606,Z1606⟩,Z2753,(R (R Z5276 u36 36) u100 100)⟩,⟨⟨Z705,(R (R Z7203 u82 82) u88 88),Z705,Z705⟩,(R (R Z2029 u111 111) u119 119),(R u128 Z3214 128),(R (R Z5761 u36 36) u100 100)⟩,⟨⟨Z982,Z7395,Z982,Z982⟩,Z2182,Z3617,(R Z6760 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6975,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7631,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u49 Z2543 49),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u65 Z450 65),Z7111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1787 u33 33) u36 36),Z2875,(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z7223 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2081 u100 100),(R u128 (R u127 Z3294 127) 128),(R (R Z5778 u36 36) u100 100)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z7509 u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u44 Z2248 44),Z3697,(R Z6805 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1189,(R Z7543 u88 88),Z1189,Z1189⟩,(R u38 Z2359 38),Z3793⟩,⟨⟨(R u79 Z328 79),Z7034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1445 u76 76),Z7669,(R Z1445 u76 76),(R Z1445 u76 76)⟩,(R u49 Z2610 49),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R u79 Z557 79),Z7137,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z1926 38),Z2986,(R (R Z5454 u36 36) u100 100)⟩,⟨⟨Z917,(R Z7254 u82 82),Z917,Z917⟩,(R u44 Z2138 44),Z3456,(R Z6714 u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6893,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1287 u81 81),(R Z7566 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R Z2395 u102 102),Z3875⟩,⟨⟨Z372,Z7069,Z372,Z372⟩,⟨(R u26 Z1513 26),Z7710,(R u26 Z1513 26),(R u26 Z1513 26)⟩,Z2695,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z7173 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1942 38),(R u128 Z3108 128),Z5605⟩,⟨⟨Z970,(R Z7313 u88 88),Z970,Z970⟩,Z2154,Z3521,Z6745⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6949 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1304 26),Z7594,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u49 Z2515 49),Z4800⟩,⟨⟨(R u1 Z415 1),Z7098,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u128 Z1645 128),Z7758,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2800 u102 102),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨Z714,(R (R Z7208 u82 82) u88 88),Z714,Z714⟩,(R u38 Z2034 38),(R u128 Z3218 128),(R (R Z5765 u36 36) u100 100)⟩,⟨⟨Z986,(R Z7489 u88 88),Z986,Z986⟩,(R Z2186 u108 108),Z3632,(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6981,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1400 12),Z7637,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u49 Z2547 49),Z4890⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z7116,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,Z1809,(R Z2884 u64 64),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z7227 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2105 u33 33),(R u128 (R u127 Z3298 127) 128),(R (R Z5786 u36 36) u100 100)⟩,⟨⟨Z1063,(R Z7514 u88 88),Z1063,Z1063⟩,(R u44 (R u12 Z2258 12) 44),Z3706,Z6812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u81 81),(R Z7521 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2326,Z3756⟩,⟨⟨Z247,Z6994,Z247,Z247⟩,⟨(R u26 (R u12 Z1408 12) 26),Z7645,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,(R u113 Z2568 113),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7121,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z1817 u97 97),(R (R Z2908 u88 88) u119 119),(R (R Z5402 u22 22) u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z7232 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2112,Z3318,Z5848⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R Z7549 u88 88),Z1200,Z1200⟩,(R u38 Z2366 38),Z3829⟩,⟨⟨(R u79 Z341 79),(R Z7043 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,Z7683,Z1481,Z1481⟩,Z2665,Z5186⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z7150,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R u38 Z1931 38),(R Z3013 u90 90),(R (R Z5467 u36 36) u100 100)⟩,⟨⟨Z948,(R Z7269 u82 82),Z948,Z948⟩,Z2143,Z3489,Z6730⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6903 u82 82) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1293 26),Z7576,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u63 (R u15 Z2417 15) 63),Z4769⟩,⟨⟨Z392,(R Z7084 u88 88),Z392,Z392⟩,⟨(R (R Z1548 u86 86) u90 90),Z7729,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2700,Z5265⟩,⟨⟨Z691,(R Z7180 u82 82),Z691,Z691⟩,Z2001,(R u63 Z3127 63),(R (R Z5710 u36 36) u100 100)⟩,⟨⟨Z975,Z7336,Z975,Z975⟩,Z2169,Z3547,(R (R Z6750 u82 82) u88 88)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6957 u88 88),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1341,Z7611,Z1341,Z1341⟩,(R u113 Z2527 113),Z4827⟩,⟨⟨(R u65 Z434 65),Z7104,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z7801,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R u63 Z2814 63),(R (R Z5362 u22 22) u86 86)⟩,⟨⟨Z719,(R Z7215 u82 82),Z719,Z719⟩,Z2064,Z3223,(R (R Z5770 u36 36) u100 100)⟩,⟨⟨Z1004,(R Z7500 u88 88),Z1004,Z1004⟩,Z2230,Z3642,Z6792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z7527 u88 88),Z1167,Z1167⟩,(R (R Z2344 u111 111) u125 125),Z3764⟩,⟨⟨(R Z294 u86 86),Z7009,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u12 Z1414 12),Z7650,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u113 Z2573 113),(R (R Z5081 u22 22) u86 86)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z7126,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,Z1911,(R u113 Z2946 113),(R (R Z5414 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),(R Z7237 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2121,Z3327,Z5860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u22 22),(R Z7555 u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2378,Z3843⟩,⟨⟨Z349,(R Z7050 u82 82),Z349,Z349⟩,⟨(R (R Z1497 u95 95) u125 125),Z7687,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R Z2671 u36 36),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z645 79),Z7159,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1935 38),(R Z3017 u90 90),Z5495⟩,⟨⟨Z960,(R Z7277 u82 82),Z960,Z960⟩,(R u44 Z2147 44),Z3496,(R Z6734 u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6907 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1297 26),Z7585,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R Z2478 u64 64),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨Z401,(R Z7088 u88 88),Z401,Z401⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7744,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2732 113),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨Z702,(R Z7189 u82 82),Z702,Z702⟩,(R Z2025 u111 111),(R Z3200 u64 64),(R (R Z5715 u36 36) u100 100)⟩,⟨⟨Z979,Z7374,Z979,Z979⟩,Z2179,Z3613,(R Z6755 u82 82)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6971,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1375,Z7622,Z1375,Z1375⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z4855⟩,⟨⟨(R u65 Z446 65),Z7108,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7839,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2860,(R (R Z5371 u22 22) u86 86)⟩,⟨⟨Z723,(R Z7219 u82 82),Z723,Z723⟩,(R (R Z2078 u100 100) u102 102),(R u128 (R u127 Z3291 127) 128),(R (R Z5775 u36 36) u100 100)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7504 u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3651,(R Z6802 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6846,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z7537 u88 88),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,Z2351,Z3771⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z7019,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7663,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2597 49),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R u79 Z551 79),Z7133,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1920 u97 97) u102 102),Z2965,Z5432⟩,⟨⟨(R u79 Z792 79),(R Z7246 u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2135 u97 97),Z3357,Z6409⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6890,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7563 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2386,Z3866⟩,⟨⟨Z365,Z7057,Z365,Z365⟩,⟨(R u26 Z1506 26),Z7696,(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2688,Z5211⟩,⟨⟨(R u79 Z656 79),Z7169,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z1939 38),(R u44 Z3085 44),Z5504⟩,⟨⟨(R Z966 u81 81),(R Z7291 u82 82),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u44 Z2151 44),Z3506,Z6739⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6929,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1301 26),Z7590,(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2509 49),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R Z405 u88 88),Z7095,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1629 u64 64),Z7752,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2755,Z5307⟩,⟨⟨Z706,(R (R Z7204 u82 82) u88 88),Z706,Z706⟩,Z2030,(R u128 Z3215 128),(R (R Z5762 u36 36) u100 100)⟩,⟨⟨Z983,Z7413,Z983,Z983⟩,(R Z2183 u108 108),Z3618,(R Z6761 u82 82)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6978,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z7632,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u49 Z2544 49),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u65 Z452 65),Z7112,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1788 u33 33) u36 36),Z2878,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z7224 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2082 u100 100) u102 102),(R u128 (R u127 Z3295 127) 128),(R (R Z5783 u36 36) u100 100)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z7510 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u44 (R u12 Z2249 12) 44),Z3699,Z6806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R Z7544 u88 88),Z1190,Z1190⟩,(R u38 Z2362 38),Z3794⟩,⟨⟨(R u79 Z331 79),(R (R Z7039 u82 82) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z7670,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u113 Z2623 113),Z5172⟩,⟨⟨(R Z562 u76 76),Z7142,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u38 Z1927 38),Z2994,Z5456⟩,⟨⟨Z927,(R Z7256 u82 82),Z927,Z927⟩,(R u44 Z2139 44),Z3458,Z6719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6899,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1289 26),Z7567,(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R Z2396 u102 102),Z3879⟩,⟨⟨Z380,Z7071,Z380,Z380⟩,⟨Z1516,Z7715,Z1516,Z1516⟩,(R Z2696 u100 100),Z5240⟩,⟨⟨(R u79 Z660 79),(R (R Z7174 u82 82) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1943 38),(R u128 Z3110 128),Z5606⟩,⟨⟨Z971,(R Z7317 u88 88),Z971,Z971⟩,Z2155,Z3524,Z6746⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6951 u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 Z1305 26),Z7596,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u49 Z2518 49),Z4802⟩,⟨⟨(R u1 Z421 1),Z7099,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1653 u88 88) u95 95),Z7764,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R (R Z2802 u86 86) u102 102),(R (R Z5324 u22 22) u86 86)⟩,⟨⟨Z715,(R (R Z7211 u82 82) u88 88),Z715,Z715⟩,Z2038,(R u128 Z3219 128),(R (R Z5766 u36 36) u100 100)⟩,⟨⟨Z987,(R Z7490 u88 88),Z987,Z987⟩,Z2187,Z3633,Z6767⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6982,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,Z7639,Z1401,Z1401⟩,(R u49 Z2548 49),Z4891⟩,⟨⟨(R u12 Z472 12),Z7117,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R Z1812 u97 97) u100 100),(R u128 Z2896 128),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z7228 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2107 u33 33),(R u128 (R u127 Z3299 127) 128),(R (R Z5788 u36 36) u100 100)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z7515 u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u44 (R u12 Z2261 12) 44),Z3725,Z6814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19294 ok19294)
