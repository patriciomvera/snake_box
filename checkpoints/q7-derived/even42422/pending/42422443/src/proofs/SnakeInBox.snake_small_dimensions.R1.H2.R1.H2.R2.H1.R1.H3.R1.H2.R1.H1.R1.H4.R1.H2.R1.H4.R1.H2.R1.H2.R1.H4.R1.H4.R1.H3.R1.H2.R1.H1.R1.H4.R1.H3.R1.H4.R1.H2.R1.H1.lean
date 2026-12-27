import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s38082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 108858027065392) (lf 57349)) (node (lf 121506572230805) (lf 1135014318682636312) (lf 7231925398996240449556) (lf 121506572230805)) (node (lf 516143) (lf 8855256894083166552088) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 131955757547606) (lf 7047258181) (lf 7047258181))) (node (node (lf 7305658333200028598407) (lf 3326229) (lf 1099000917779185732) (lf 7305658333200028598407)) (node (lf 417827) (lf 1080966176089964602) (lf 801731996492890150) (lf 417827)) (node (lf 99740291233317385788735498) (lf 100066027552796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 630578720997998600) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3293515) (lf 1099005860212703327) (lf 5301723147)) (node (lf 10994736881380117200906) (lf 1135026965952036954) (lf 1099005860212703280) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 8265123222106065813544) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347177) (lf 1004423672578670604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85772108734610) (lf 3539313) (lf 8707809033486695284744) (lf 85772108734610)) (node (lf 7852154917) (lf 8043645186436697161744) (lf 7852154917) (lf 7852154917)) (node (lf 68725718556701) (lf 9150666024534118629430) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621122665) (lf 945846088077295652) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1204359) (lf 8658067577) (lf 129755190755376) (lf 1204359)) (node (lf 778273) (lf 783718705078321192) (lf 9002920916466635718676) (lf 778273)) (node (lf 1728707) (lf 9298023787849274884120) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1117005965339295822) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 3326245) (lf 1062972120894373958) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 891806189405732906) (lf 88859811120682653817520134)) (node (lf 114912858300615) (lf 123155772080156) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 882780300131205128) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175837705) (lf 3227987) (lf 6567707497755597504520) (lf 26939175837705)) (node (lf 15906152589) (lf 9150269686876188377104) (lf 9002920942854914785348) (lf 15906152589)) (node (lf 12618104422856248573974) (lf 105564793733166) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7718199347) (lf 81370236190740) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3441023) (lf 8560036924712169029644) (lf 14429642899)) (node (lf 1107989974220161174) (lf 8265069165716397735952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794719) (lf 9150666026733141884986) (lf 794719) (lf 794719)) (node (lf 8255332443) (lf 122606686961702) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630618117) (lf 17249018049) (lf 1004418177570586674) (lf 4630618117)) (node (lf 1237135) (lf 878301994572759086) (lf 8560036937906308562980) (lf 1237135)) (node (lf 14430101703) (lf 1008889885857841176) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 1117012562409111636) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033385995) (lf 3244337) (lf 1099000918181838922) (lf 5033385995)) (node (lf 22542605918217) (lf 14362894422) (lf 1062947375842476080) (lf 22542605918217)) (node (lf 1513271052884099088) (lf 6863008542915004121128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 1062954524547579912) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 3244381) (lf 6567788562548890320904) (lf 936836693155233928)) (node (lf 8781505959233624260750) (lf 7600815242275805528080) (lf 9002956972751445442630) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1116988373153251374) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121131109) (lf 945837291984273428) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268876937) (lf 864780748316999696) (lf 9002893890470824935436) (lf 10268876937)) (node (lf 991273) (lf 6715317487938654404632) (lf 991273) (lf 991273)) (node (lf 15101305041) (lf 1008911876090396736) (lf 15101305041) (lf 15101305041)) (node (lf 70926889558109) (lf 1062972118746890278) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 936856487451033668) (lf 1543577607)) (node (lf 6510092321) (lf 1008906383028650038) (lf 8560172045895129923620) (lf 6510092321)) (node (lf 1908933) (lf 9298275989428408090648) (lf 1908933) (lf 1908933)) (node (lf 132506789404841) (lf 9298276037806919712880) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 1062964968028889170) (lf 9887580933094851559428)) (node (lf 57727649128457) (lf 1080977171206242382) (lf 936859778536783920) (lf 57727649128457)) (node (lf 63228026216531) (lf 9150449844055423057960) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 76972189679628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3211625) (lf 7674647250169005228040) (lf 14161207443)) (node (lf 7718002739) (lf 9150368766067990708240) (lf 7718002739) (lf 7718002739)) (node (lf 138003407790235) (lf 864791189650931766) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121147447) (lf 90166329212964) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 756694357796782104) (lf 8560027921910960783380) (lf 12550627467)) (node (lf 16845856939) (lf 8264898033328603856920) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 9298276011418640646208) (lf 1990885) (lf 1990885)) (node (lf 17249050861) (lf 1044940128319766570) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 548869) (lf 2056439) (lf 114362027737136) (lf 548869)) (node (lf 121506840682645) (lf 864780749122306076) (lf 8560090972305744085012) (lf 121506840682645)) (node (lf 1564847) (lf 7600896311467144855576) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 131956025983066) (lf 7315693605) (lf 7315693605))) (node (node (lf 22541666230281) (lf 3490077) (lf 936857580520210502) (lf 22541666230281)) (node (lf 1466531) (lf 12885426211) (lf 945847186716229670) (lf 1466531)) (node (lf 1053962173398212802) (lf 102265050841116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 860277697908342792) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3440975) (lf 1099008066416705644) (lf 9731956871)) (node (lf 12550758539) (lf 1135030264486920288) (lf 9002920932959310135346) (lf 12550758539)) (node (lf 64327135158293) (lf 9298167911833444024360) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 1062926485121916940) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 3424633) (lf 9003001974662858768392) (lf 1237015)) (node (lf 958485) (lf 9298023783451228373008) (lf 958485) (lf 958485)) (node (lf 12839492374438441811996) (lf 7600923351756606799930) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712130805) (lf 1004423674189283364) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1335435) (lf 8658034801) (lf 134153237332016) (lf 1335435)) (node (lf 188431) (lf 864783498371137576) (lf 8707800032884510294036) (lf 188431)) (node (lf 1459221259480481796) (lf 119856968712216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449944167) (lf 9150548944137946316878) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001391241) (lf 3309863) (lf 936859779543466058) (lf 92919001391241)) (node (lf 100616656707719) (lf 1080971125838446656) (lf 1098971775351783466) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 7896134290838605381660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 909801897895477256) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 82208726765350394861289480) (lf 3424597) (lf 9002677715489687502856) (lf 82208726765350394861289480)) (node (lf 26941189349415) (lf 6715317483540607893520) (lf 9002947964452679057476) (lf 26941189349415)) (node (lf 1843415) (lf 8855301942174068244526) (lf 1843415) (lf 1843415)) (node (lf 16443662515) (lf 882810540257738772) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 92369916026920) (lf 882782497342357516) (lf 1253401)) (node (lf 450601) (lf 1080943082922999824) (lf 450601) (lf 450601)) (node (lf 1843423) (lf 119859653066816) (lf 1843423) (lf 1843423)) (node (lf 8255135803) (lf 882796792805621798) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 1044940128856637490) (lf 9463472261)) (node (lf 1826959) (lf 11677491246) (lf 891802890870849572) (lf 1826959)) (node (lf 14027382981) (lf 8043744270026546003992) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 1135030259721961556) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3326265) (lf 990906273606893648) (lf 11476770955)) (node (lf 57727649128487) (lf 15033983072) (lf 936856480001851440) (lf 57727649128487)) (node (lf 16174948559) (lf 8264961092519480180776) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 1098953083654496264) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3408225) (lf 8707610875103090622472) (lf 3422724115)) (node (lf 35737416622097) (lf 8855193839290336739344) (lf 9002956974950468698186) (lf 35737416622097)) (node (lf 67626072694859) (lf 8855446057362144362542) (lf 67626072694859) (lf 67626072694859)) (node (lf 112434676557187077582389332) (lf 1044940126843371540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946378259) (lf 927831143100301328) (lf 8560226075896518934540) (lf 1946378259)) (node (lf 8120705049) (lf 7600761203478323494936) (lf 8120705049) (lf 8120705049)) (node (lf 843877) (lf 8043744292016778559552) (lf 843877) (lf 843877)) (node (lf 14020102025499227619436) (lf 93464864096298) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 945863680263340100) (lf 4764852231)) (node (lf 15100813469) (lf 1135007172595253302) (lf 9002920925262728740900) (lf 15100813469)) (node (lf 1712265) (lf 756690504942682140) (lf 1712265) (lf 1712265)) (node (lf 136905372803301) (lf 12818571312) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206980094371930116) (lf 3293509) (lf 1099000918718709842) (lf 1206980094371930116)) (node (lf 128104447402121) (lf 123158389325908) (lf 990906273405468720) (lf 128104447402121)) (node (lf 102157552558725185994768402) (lf 123156577386536) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 882810539720867852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 3178861) (lf 7748515291257270468616) (lf 1220629)) (node (lf 133603213631667) (lf 100065222246416) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 9298023804341949300790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130803) (lf 882810541331480612) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944730714125) (lf 878304192119652376) (lf 765693303735009300) (lf 15944730714125)) (node (lf 1532061) (lf 6862972505321892069400) (lf 1532061) (lf 1532061)) (node (lf 1990887) (lf 123159127523406) (lf 1990887) (lf 1990887)) (node (lf 16980549853) (lf 1062942977796333610) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 286739) (lf 2023663) (lf 115455096930352) (lf 286739)) (node (lf 10537312397) (lf 107212853379100) (lf 8117450179329202356244) (lf 10537312397)) (node (lf 1597507) (lf 9150422813661565763608) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 138553498501216) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740061028098481635332) (lf 3440927) (lf 1004418178912763974) (lf 9740061028098481635332)) (node (lf 15369314469) (lf 927847087293972544) (lf 9002812839971183280166) (lf 15369314469)) (node (lf 8634058124478159274122) (lf 8043645193033766928412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1004393985495842824) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3178833) (lf 7231754255613330292744) (lf 13892706443)) (node (lf 1400997) (lf 6420151563962208682000) (lf 9003074055346641010738) (lf 1400997)) (node (lf 64327135043605) (lf 7084369475098456277038) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011597586640) (lf 1099000914021089292) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5838675991) (lf 3375485) (lf 666609713886167052) (lf 5838675991)) (node (lf 3691405351) (lf 119856431841296) (lf 3691405351) (lf 3691405351)) (node (lf 139103322218653) (lf 8265006138411358617658) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114409) (lf 1062954526426628132) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7158066364012550996100) (lf 8657969217) (lf 882803389875388466) (lf 7158066364012550996100)) (node (lf 1319063) (lf 13087604776) (lf 8560280123490093989908) (lf 1319063)) (node (lf 1630279) (lf 138548666662936) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 9150666037728258162766) (lf 7449927751) (lf 7449927751))) (node (node (lf 6198790635083801870468) (lf 3309867) (lf 990902975072010314) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 1135014321366990912) (lf 8707746001783609655338) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 1116978477548601372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1004417075240370184) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059469) (lf 3490135) (lf 7231862342004387381256) (lf 114908697059469)) (node (lf 91277957943850287122137102) (lf 8264843985735028801552) (lf 8707854102468317904964) (lf 91277957943850287122137102)) (node (lf 1761433) (lf 11677630510) (lf 1761433) (lf 1761433)) (node (lf 16846315699) (lf 1004411578487455764) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677893641) (lf 123156241842243) (lf 1044912086343614476) (lf 1677893641)) (node (lf 4362526745) (lf 8855419019271705673744) (lf 4362526745) (lf 4362526745)) (node (lf 1843297) (lf 138551351017536) (lf 1843297) (lf 1843297)) (node (lf 16846315739) (lf 1004413778718703654) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1098983324385181746) (lf 10000375941)) (node (lf 2214830097) (lf 1116999921649516590) (lf 1062939679261065252) (lf 2214830097)) (node (lf 1712327) (lf 8855419023669752184856) (lf 1712327) (lf 1712327)) (node (lf 13282196226605860044900) (lf 9150566962934502342742) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3522875) (lf 1044957723055947856) (lf 11476885643)) (node (lf 3288670245) (lf 16644595832) (lf 1062957271447273520) (lf 3288670245)) (node (lf 15101206673) (lf 837761895305265192) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 1004384090159480844) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 3514795) (lf 882780298319101960) (lf 3422773267)) (node (lf 62126769446953) (lf 6862972500923845558288) (lf 8707854109065387671632) (lf 62126769446953)) (node (lf 121510733439179) (lf 9298239972726016966702) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135043461982863588) (lf 1062972117538930708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107127819) (lf 1008913528579162128) (lf 9003001976861882023948) (lf 6107127819)) (node (lf 32439015923739) (lf 9150287705672744402968) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 8265123235300205346880) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 1004410480452206634) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 1044942878508122180) (lf 9597689991)) (node (lf 12953329809) (lf 864793387533336634) (lf 9002947946860493013028) (lf 12953329809)) (node (lf 1663051) (lf 8855193845887406506012) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 122609103093823) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731940485) (lf 3227975) (lf 1062970465587028060) (lf 9731940485)) (node (lf 1044928033423917192) (lf 981902379597906006) (lf 990907372917112880) (lf 1044928033423917192)) (node (lf 133605361377491) (lf 8265069178910537269288) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 891789698409218060) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5704458261) (lf 3309933) (lf 9002902895471056437256) (lf 5704458261)) (node (lf 1089973376620322978) (lf 7084387473004291375120) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 136351656640566) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577880279) (lf 891802892548751396) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 10939990040) (lf 882786895388868628) (lf 51129237020685)) (node (lf 2072769) (lf 8855220865286147522584) (lf 2072769) (lf 2072769)) (node (lf 1925315) (lf 14362001492) (lf 1925315) (lf 1925315)) (node (lf 1056863) (lf 1099000916034355242) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 122610311200816) (lf 1204357)) (node (lf 8117288054694580748428) (lf 1008913529384468508) (lf 7748524305053594992660) (lf 8117288054694580748428)) (node (lf 680003) (lf 864774696976515096) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 963883575726997582) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454791) (lf 3178789) (lf 1044943972181205062) (lf 92918464454791)) (node (lf 30239724199943) (lf 963877535526600768) (lf 8560226090190170095654) (lf 30239724199943)) (node (lf 43435743043599) (lf 113260167282716) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 122604673695752) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3293521) (lf 8707493781512778776584) (lf 7600842263877932630150)) (node (lf 1941675) (lf 83572547584016) (lf 8560181070686570725444) (lf 1941675)) (node (lf 65426781003847) (lf 9150404811357684154414) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896979) (lf 860278798225293332) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268893319) (lf 3539325) (lf 738667307924226060) (lf 10268893319)) (node (lf 93696104730988573316399126) (lf 138548129792016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135030266232520860) (lf 123157785346106) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615731) (lf 1098968476817285156) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483101701) (lf 17249050849) (lf 909832140035276850) (lf 2483101701)) (node (lf 1269911) (lf 1008898686447255592) (lf 9003074038853966594068) (lf 1269911)) (node (lf 12027736550504854511682) (lf 8265069170114444247064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 1117010363385823316) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3506479) (lf 1044957722653294666) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 1335380) (lf 891810587452260400) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 7084333443002902364200) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 1004423672310235144) (lf 16175177957) (lf 16175177957))) (node (node (lf 720655664502898824) (lf 3440987) (lf 8707601867903835865096) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 6715371526736136437776) (lf 9003074065242245660740) (lf 855780147877691534)) (node (lf 16711950489) (lf 138550143057966) (lf 16711950489) (lf 16711950489)) (node (lf 8389566579) (lf 936853735786283028) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268893333) (lf 878297594512916496) (lf 7748515293456293724172) (lf 10268893333)) (node (lf 532521) (lf 9298239956233342550032) (lf 532521) (lf 532521)) (node (lf 12986944728738600452128) (lf 9150512907644345892928) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16846119099) (lf 1004423674323501094) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1004411581708681284) (lf 13221666949)) (node (lf 4362346521) (lf 13087719478) (lf 7674647265562168016932) (lf 4362346521)) (node (lf 15637995657) (lf 9150593950447406153752) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044840) (lf 9298239996915272777818) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1155085) (lf 3473729) (lf 990907373118521426) (lf 1155085)) (node (lf 7046766629) (lf 113255335444515) (lf 990900775847247920) (lf 7046766629)) (node (lf 50033618231379) (lf 105564391079976) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 860278797688422412) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3228003) (lf 1044909887320358920) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 7895990169053459496976) (lf 9003056064037875679324) (lf 11216124826914795094032)) (node (lf 138003542139035) (lf 8855274924974350483510) (lf 138003542139035) (lf 138003542139035)) (node (lf 138555110105316) (lf 1004393987374891044) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12550643867) (lf 1116999919636250640) (lf 6567779561946705330196) (lf 12550643867)) (node (lf 11585104751532957843482) (lf 7084306412609045069848) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876579) (lf 9150593972437638709312) (lf 876579) (lf 876579)) (node (lf 16980599005) (lf 936853737262678058) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 1062957271447494724) (lf 11208351879)) (node (lf 1335331) (lf 927843788759089210) (lf 8707908128071660404772) (lf 1335331)) (node (lf 12175328519692063694914) (lf 8855220867485170778140) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712016041) (lf 127558314950719) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3162443) (lf 1062977068226936936) (lf 1171471)) (node (lf 1400875) (lf 1008926174237950042) (lf 1044956066809086000) (lf 1400875)) (node (lf 1089988771729391762) (lf 1080956277062533160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 111225898279995991730552880) (lf 936825694683004940) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86321931657363) (lf 3408241) (lf 8560226073697495678984) (lf 86321931657363)) (node (lf 417829) (lf 105562780467216) (lf 417829) (lf 417829)) (node (lf 68725718605853) (lf 1116992771199762486) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577650871) (lf 1004413778584485924) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164980977407000588) (lf 963877532842246168) (lf 990873288056373268) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7084369463003828371480) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 16643981396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974959) (lf 107764957872176) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 122608834625584) (lf 90117)) (node (lf 10537361549) (lf 756694358065217564) (lf 7305712375291212873748) (lf 10537361549)) (node (lf 1581247) (lf 9150404799263056248856) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 136353804124246) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 3375385) (lf 909835982755938374) (lf 1122313)) (node (lf 1351843) (lf 1116994973108994106) (lf 882796790993518630) (lf 1351843)) (node (lf 129207314800843) (lf 8855256896282189807644) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1004379691844468744) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723143) (lf 3342667) (lf 1099005867393450088) (lf 5301723143)) (node (lf 12550791339) (lf 1080987066810892384) (lf 1099008059235991600) (lf 12550791339)) (node (lf 51132995624981) (lf 8855419032465845207080) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507057856721) (lf 1044940126306500620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83572884127876) (lf 3277173) (lf 9002956938666584981512) (lf 83572884127876)) (node (lf 7852154901) (lf 8265006115321614434320) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861204) (lf 9298239977124063477814) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131113) (lf 1004418176631062564) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1335431) (lf 8658067569) (lf 129749620613168) (lf 1335431)) (node (lf 221207) (lf 819747502097350696) (lf 7748569341049868779540) (lf 221207)) (node (lf 1613893) (lf 113259898847256) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1135020364117213262) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 3162407) (lf 1098987173548294214) (lf 92918464454789)) (node (lf 100617059377319) (lf 1008911876090257472) (lf 936842186350526506) (lf 100617059377319)) (node (lf 131405666967755) (lf 131951865233436) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 1004410478170505224) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361882121) (lf 3277139) (lf 7231790284410349322248) (lf 44531361882121)) (node (lf 1941645) (lf 9297843639466133225488) (lf 8117504248913009967172) (lf 1941645)) (node (lf 14430134471) (lf 864786791604420654) (lf 14430134471) (lf 14430134471)) (node (lf 16577896691) (lf 122605479002132) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3506559) (lf 765688905688498188) (lf 12282159239)) (node (lf 1107989974220062870) (lf 8855364976076177129488) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778331) (lf 113262583201856) (lf 778331) (lf 778331)) (node (lf 8255332411) (lf 860285396503117862) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 2483200005) (lf 17248952545) (lf 990896933328093234) (lf 2483200005)) (node (lf 1564823) (lf 878307492130979886) (lf 9002758795676143108132) (lf 1564823)) (node (lf 13893165191) (lf 1080947480969510936) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 1135026961187029076) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3375413) (lf 945870283775557712) (lf 5033517067)) (node (lf 57727112241189) (lf 14631067738) (lf 1098976173398310960) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 7084369471799921393704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211051) (lf 1062924286098661384) (lf 7584211051) (lf 7584211051))) (node (node (lf 936836693155217544) (lf 3277149) (lf 7231871349203642138632) (lf 936836693155217544)) (node (lf 35737416622121) (lf 756683907872915472) (lf 9003002008747719229510) (lf 35737416622121)) (node (lf 51133398278171) (lf 1135002771931168814) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121131093) (lf 1004418175557320724) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780617) (lf 878307490117713936) (lf 9002902897670079692812) (lf 10805780617)) (node (lf 991257) (lf 6862891440528599253016) (lf 991257) (lf 991257)) (node (lf 17248821469) (lf 1080969471202066496) (lf 17248821469) (lf 17248821469)) (node (lf 70926889492573) (lf 1098983323579875366) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 936856481008582724) (lf 2617319431)) (node (lf 10805813401) (lf 1008913531129298998) (lf 8707745998485074772004) (lf 10805813401)) (node (lf 1613961) (lf 6715371533333206204444) (lf 1613961) (lf 1613961)) (node (lf 16712016103) (lf 122605479125012) (lf 16712016103) (lf 16712016103))) (node (node (lf 1206973497100812292) (lf 3195205) (lf 1062972121699680338) (lf 1206973497100812292)) (node (lf 7046766601) (lf 1135020366734786638) (lf 1044946171204288560) (lf 7046766601)) (node (lf 50033618214931) (lf 9298023796645367906344) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 122604942131212) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3228009) (lf 7748434226463977652232) (lf 12013756563)) (node (lf 63225610002451) (lf 9297942718657935556624) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956933029675210) (lf 8265006136212335362102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986896983) (lf 122606552743972) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698111115) (lf 819744752580083736) (lf 9002749779680795328532) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 8855193843688383250456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 13825114190) (lf 1876163) (lf 1876163)) (node (lf 17249050845) (lf 1044928579018416170) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 90119) (lf 2056431) (lf 114355585286192) (lf 90119)) (node (lf 10805813389) (lf 10940022812) (lf 9002812830075578630164) (lf 10805813389)) (node (lf 1581121) (lf 8043618169236979400728) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 138553095848026) (lf 7852564549) (lf 7852564549))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 1004417079401119814) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 12886237248) (lf 1044926379994775590) (lf 1351717)) (node (lf 981897982089117834) (lf 105563585773596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 738665112055087112) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3457359) (lf 6051162634893771505672) (lf 11745239183)) (node (lf 15772115115) (lf 1135043458626453624) (lf 9002947954557074407474) (lf 15772115115)) (node (lf 64327672045637) (lf 9150666016837537234984) (lf 64327672045637) (lf 64327672045637)) (node (lf 1085498367919587536) (lf 1062972117002059788) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910035) (lf 3449251) (lf 8707908112678497615880) (lf 1677910035)) (node (lf 7852040213) (lf 113259361976336) (lf 7852040213) (lf 7852040213)) (node (lf 139103322218715) (lf 864793388674187322) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130793) (lf 1044940127917113380) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597579) (lf 8658034785) (lf 134148203995184) (lf 1597579)) (node (lf 778255) (lf 11274616867) (lf 9002947938064399990804) (lf 778255)) (node (lf 11953940565910645915652) (lf 123155503644696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 9298122896727891165262) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268844169) (lf 3326247) (lf 1004417079669555274) (lf 10268844169)) (node (lf 127005875314855) (lf 1116998271643877440) (lf 7674647268860702900266) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 963856087936303132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441600868458) (lf 1004413776705437704) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 82209907429036952849072140) (lf 3408215) (lf 6125057697579801018376) (lf 82209907429036952849072140)) (node (lf 61026184060971) (lf 7084252365015470014480) (lf 8117513256112264724548) (lf 61026184060971)) (node (lf 16711950551) (lf 9150449847353957941294) (lf 16711950551) (lf 16711950551)) (node (lf 16577880275) (lf 882786897200971796) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 102265520676922) (lf 891789696731316236) (lf 13745439023113)) (node (lf 450585) (lf 1116971880478834704) (lf 450585) (lf 450585)) (node (lf 1827035) (lf 123158187999296) (lf 1827035) (lf 1827035)) (node (lf 16980599027) (lf 1004410480183771174) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 1044957721042681906) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 13087653934) (lf 936838887815643172) (lf 8191210140627507527822)) (node (lf 1630405) (lf 8265105198911463276568) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 1135039055815114836) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3359035) (lf 1004423677142073424) (lf 13624254603)) (node (lf 2751782921) (lf 16107462768) (lf 945863679390810160) (lf 2751782921)) (node (lf 14027448465) (lf 9150404808059149271080) (lf 14027448465) (lf 14027448465)) (node (lf 7449960527) (lf 1099000913752653832) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 3440993) (lf 765686706665242632) (lf 5570207763)) (node (lf 62126769446959) (lf 9150341744470226436112) (lf 9003002010946742485066) (lf 62126769446959)) (node (lf 50033349713947) (lf 9150593962542034059310) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104933028083) (lf 1044916484390510612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 89619862028304) (lf 8707800028486463782924) (lf 3959660571)) (node (lf 8120508441) (lf 8043483061248158040088) (lf 8120508441) (lf 8120508441)) (node (lf 876645) (lf 8265105220901695832128) (lf 876645) (lf 876645)) (node (lf 14020102025499227619420) (lf 860285396771553322) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 1004418178778546244) (lf 2617434119)) (node (lf 10805780625) (lf 1135014320695902262) (lf 8117504231320823922724) (lf 10805780625)) (node (lf 15638077577) (lf 7895963154052764991516) (lf 15638077577) (lf 15638077577)) (node (lf 16175145189) (lf 122608700391487) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720907) (lf 3342661) (lf 1044956072647655516) (lf 86321394720907)) (node (lf 128104447385737) (lf 131954482479188) (lf 1044949469739221040) (lf 128104447385737)) (node (lf 102158438002440724053245970) (lf 131952670539816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 882782499154460684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946329107) (lf 3195245) (lf 8117450172732132589576) (lf 1946329107)) (node (lf 133602945163411) (lf 7896026197850478526480) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 12214501430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 882795693293994020) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069837) (lf 864774695634100248) (lf 7231889370199221420052) (lf 51129237069837)) (node (lf 2072763) (lf 7084333434206809341976) (lf 2072763) (lf 2072763)) (node (lf 1892547) (lf 131955220676686) (lf 1892547) (lf 1892547)) (node (lf 16980484317) (lf 1062972119015325738) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023647) (lf 122609640030256) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 981874339434151964) (lf 8560172037099036901396) (lf 121506572181645)) (node (lf 565315) (lf 9297996766251510611992) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 136355548954736) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098951421958) (lf 3473695) (lf 990900776048754758) (lf 9740061028098951421958)) (node (lf 1026913085091496068) (lf 927848738507571264) (lf 7674728331454972461094) (lf 1026913085091496068)) (node (lf 1695823) (lf 8265006121918684200988) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1004396184519131144) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3211601) (lf 7305541231908302716936) (lf 11745222791)) (node (lf 11476967565) (lf 6715299469142098378768) (lf 7453376426261984362564) (lf 11476967565)) (node (lf 12544308438262509879316) (lf 100067235512366) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 860277698713649172) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 3391869) (lf 7231790286609372577804) (lf 5838659603)) (node (lf 30239992635415) (lf 123154966773776) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295962) (lf 8855301948771138011194) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249018089) (lf 1062939679261450276) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1089541) (lf 8657838145) (lf 1004410480989077554) (lf 1089541)) (node (lf 1319055) (lf 92369916166184) (lf 9003001981259928535060) (lf 1319055)) (node (lf 56630687948871) (lf 927825091759816728) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 9298276019115222040654) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3326251) (lf 1004423676739420234) (lf 1138699)) (node (lf 8486322024707362447522) (lf 13825761358) (lf 9002920928561263624234) (lf 8486322024707362447522)) (node (lf 1712209) (lf 9150666010240467468316) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 945830694914506760) (lf 16175177963) (lf 16175177963))) (node (node (lf 88520417976457) (lf 3539287) (lf 7674584199774221926408) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 8855139796094808195088) (lf 9003002007648207601732) (lf 91277957943849737030778894)) (node (lf 16711868569) (lf 123156980039726) (lf 16711868569) (lf 16711868569)) (node (lf 16309182643) (lf 909832138022010900) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214797321) (lf 734170311808974864) (lf 1062926485121531916) (lf 2214797321)) (node (lf 8120705079) (lf 8855446040869469945872) (lf 8120705079) (lf 8120705079)) (node (lf 70925010313297) (lf 927847081992372288) (lf 70925010313297) (lf 70925010313297)) (node (lf 16846315707) (lf 936853736994242598) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 1099000916571226162) (lf 11074117765)) (node (lf 4362346525) (lf 878304194132918326) (lf 1098968476816900132) (lf 4362346525)) (node (lf 14027382921) (lf 9150566928849641881624) (lf 14027382921) (lf 14027382921)) (node (lf 108807751488355205487820840) (lf 9150593984532266614870) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3350935) (lf 1062963868517261392) (lf 13624369291)) (node (lf 26940786647049) (lf 16912449571) (lf 1098986069003108400) (lf 26940786647049)) (node (lf 16174948497) (lf 8043618178033072422952) (lf 16174948497) (lf 16174948497)) (node (lf 16175194319) (lf 860277698176778252) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 3539297) (lf 909801896485978120) (lf 5570256915)) (node (lf 62125695639569) (lf 7084333429808762830864) (lf 9003002014245277368400) (lf 62125695639569)) (node (lf 121510733439131) (lf 9298276001523035996206) (lf 121510733439131) (lf 121510733439131)) (node (lf 138555110105330) (lf 1098983322371915796) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 6107389979) (lf 1080953530431176720) (lf 9003056020057410568204) (lf 6107389979)) (node (lf 67623924949035) (lf 9297861658262689251352) (lf 67623924949035) (lf 67623924949035)) (node (lf 843843) (lf 9150566950839874437184) (lf 843843) (lf 843843)) (node (lf 139105067245789) (lf 1004411579963850794) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 1044942872669577284) (lf 10134560903)) (node (lf 15100813457) (lf 878307492936286266) (lf 8117513238520078680100) (lf 15100813457)) (node (lf 58829979639883) (lf 9297915703657241051164) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081641) (lf 122609640030271) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537279629) (lf 3260743) (lf 1062972122370768988) (lf 10537279629)) (node (lf 1044928033423917192) (lf 1008923977362178134) (lf 1044950569250865200) (lf 1044928033423917192)) (node (lf 120410953375891) (lf 8855364989270316662824) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991999184944) (lf 1004411577950584844) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1946329093) (lf 3342701) (lf 8117477194329896861704) (lf 1946329093)) (node (lf 1089971177395601554) (lf 102264245534736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 138550679928886) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577880247) (lf 1004411579561197604) (lf 16577880247) (lf 16577880247))) (node (node (lf 10477894764999764770828) (lf 13087473688) (lf 909808493555744788) (lf 10477894764999764770828)) (node (lf 16980123805) (lf 9150368770466037219352) (lf 16980123805) (lf 16980123805)) (node (lf 1925283) (lf 14630469716) (lf 1925283) (lf 1925283)) (node (lf 1007735) (lf 105015306240048) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 1827007) (lf 127556167467056) (lf 1335429)) (node (lf 270363) (lf 1116982328255512604) (lf 8117459186528457113620) (lf 270363)) (node (lf 1614019) (lf 8265006119719660945432) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 981897974504915022) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907719) (lf 3195173) (lf 1044957722384859206) (lf 9731907719)) (node (lf 88858040197222780681601030) (lf 981890282822516800) (lf 8560280133385698639910) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 10469670940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 860285394489851912) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3342673) (lf 9002641686692668473352) (lf 1187857)) (node (lf 15906201741) (lf 684626313834856464) (lf 8707755023276515573828) (lf 15906201741)) (node (lf 47834326425623) (lf 7084387489496965791790) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896947) (lf 1004393986301149204) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282175639) (lf 3359103) (lf 7231862344203410636812) (lf 12282175639)) (node (lf 135801968418983) (lf 927820693713305616) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 131953878499386) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615723) (lf 1099000915631702052) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630585349) (lf 17249050817) (lf 936853737799548978) (lf 4630585349)) (node (lf 1269903) (lf 1080956280485314600) (lf 747687701318516772) (lf 1269903)) (node (lf 12027664488512300269574) (lf 9298086838244058185752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 1135024762163740756) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3522863) (lf 1062960575552520266) (lf 2885804043)) (node (lf 1384489) (lf 1597524) (lf 936846584397054000) (lf 1384489)) (node (lf 62128917192721) (lf 95668786282536) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 1044940126038065160) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674566190327676371080) (lf 3490139) (lf 9002749773083725561864) (lf 7674566190327676371080)) (node (lf 1071961176664260774) (lf 6862945479326081286160) (lf 8117504250012521594950) (lf 1071961176664260774)) (node (lf 2039961) (lf 8265069182209072152622) (lf 2039961) (lf 2039961)) (node (lf 68727597867093) (lf 936830092729516052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893321) (lf 819744752043212816) (lf 8117450174931155845132) (lf 10268893321)) (node (lf 532505) (lf 9298275985030361579536) (lf 532505) (lf 532505)) (node (lf 12987084341976450695200) (lf 9298086860234290741312) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 1044940128051331110) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 909834889686761540) (lf 13221798021)) (node (lf 6509830169) (lf 927848737836482614) (lf 8560090981101837107236) (lf 6509830169)) (node (lf 1712325) (lf 9298167903037351002136) (lf 1712325) (lf 1712325)) (node (lf 13282196226605860028456) (lf 9150666047623862812768) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 15944059559947) (lf 3506497) (lf 1004423677276291154) (lf 15944059559947)) (node (lf 57727112224777) (lf 963883583041880142) (lf 1044943972181000240) (lf 57727112224777)) (node (lf 63227757764691) (lf 864783493069537320) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 1004393985764278284) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3309923) (lf 1062924286098276360) (lf 12013707411)) (node (lf 1466419) (lf 8043564121643404345360) (lf 9003074078436385194076) (lf 1466419)) (node (lf 138003407855819) (lf 9150422830154240180278) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023543) (lf 860280998322323492) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 1134996725959720976) (lf 7231862348601457147924) (lf 14698127515)) (node (lf 12550824107) (lf 92369177608216) (lf 12550824107) (lf 12550824107)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 936842187357421610) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 1062972120760156228) (lf 13355835527)) (node (lf 303139) (lf 927848738104918074) (lf 9003056033251550101540) (lf 303139)) (node (lf 12175256455500754599946) (lf 9150368772665060474908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9150666052579048063144) (lf 127556167467103) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140973579) (lf 3195211) (lf 1062977062656868447) (lf 1140973579)) (node (lf 32438747488267) (lf 1008926176385433690) (lf 1062970465587003440) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 1116985074618368040) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111225898279994892218925104) (lf 945832893937762316) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321931657349) (lf 3457393) (lf 8707800026287440527368) (lf 86321931657349)) (node (lf 417813) (lf 7600923328666862616592) (lf 417813) (lf 417813)) (node (lf 68725987057749) (lf 8043744286519220420662) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 936853736860024868) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875768844) (lf 1008895936929988632) (lf 1044916484390125588) (lf 10478164982626875768844)) (node (lf 532543) (lf 100065759117336) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 16912449620) (lf 1876069) (lf 1876069)) (node (lf 909407) (lf 107758515421232) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 111057050353712) (lf 155653)) (node (lf 14832345243) (lf 878301993364799516) (lf 7674647256766074994708) (lf 14832345243)) (node (lf 1564859) (lf 9297978751853001097240) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 138552827412566) (lf 7852630117) (lf 7852630117))) (node (node (lf 13745036271623) (lf 3424537) (lf 1004413780866187334) (lf 13745036271623)) (node (lf 1368227) (lf 1135009371618508858) (lf 891803990382477350) (lf 1368227)) (node (lf 120410416439435) (lf 9150404801462079504412) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 666607518017028104) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 3359055) (lf 1099008064269221996) (lf 5301985295)) (node (lf 11745452171) (lf 1117015863829921888) (lf 9002893911361545863218) (lf 11745452171)) (node (lf 64327135158341) (lf 8855446054063609479208) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347153) (lf 1044912086343999500) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85771907383428) (lf 3309941) (lf 8560280116893024223240) (lf 85771907383428)) (node (lf 303125) (lf 8855301925681393827856) (lf 303125) (lf 303125)) (node (lf 12839366271999406669852) (lf 9298276005921082507318) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 13872528070710259515496) (lf 990896932388569124) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597575) (lf 8658067553) (lf 129757338239024) (lf 1597575)) (node (lf 221199) (lf 878301994170105896) (lf 8117504222524730900500) (lf 221199)) (node (lf 1459221260487139394) (lf 10201235480) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9003074085041038983332) (lf 8043744299713359953998) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 3211559) (lf 1098987168514957382) (lf 92919001325701)) (node (lf 96218610196615) (lf 1008913531800387648) (lf 990885382684278826) (lf 96218610196615)) (node (lf 114912858300559) (lf 136349911810076) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408036) (lf 891787499385962504) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44533509398541) (lf 3342675) (lf 7748299118475156291592) (lf 44533509398541)) (node (lf 129753781928076) (lf 6198808649475800924176) (lf 8560226106682844512324) (lf 129753781928076)) (node (lf 14430134423) (lf 7896071250339426730030) (lf 14430134423) (lf 14430134423)) (node (lf 16846332147) (lf 860285395295158292) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3539327) (lf 9002776796880513089548) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 9150512881256066826256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 12885590080) (lf 778327) (lf 778327)) (node (lf 8255266907) (lf 1004400584578973734) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4630683653) (lf 17248952513) (lf 990889780932476978) (lf 4630683653)) (node (lf 1826967) (lf 11677319203) (lf 801730896981262372) (lf 1826967)) (node (lf 127008023109831) (lf 1116976278525345816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1080987063388209236) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3424565) (lf 945870277333106768) (lf 9597722763)) (node (lf 3288670247) (lf 14631329882) (lf 891820483057057840) (lf 3288670247)) (node (lf 12396716473473078771728) (lf 100066832859176) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211047) (lf 1062972116733624328) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3318163) (lf 8117315064743311228936) (lf 1204243)) (node (lf 26941189333009) (lf 8043537100045640073232) (lf 9002947967751213940810) (lf 26941189333009)) (node (lf 67626206978123) (lf 8855401021365870575662) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566565) (lf 990873288258060308) (lf 8389566565) (lf 8389566565))) (node (node (lf 720660063086346376) (lf 10939924496) (lf 9002920912068589207564) (lf 720660063086346376)) (node (lf 4362412057) (lf 7084252369413516525592) (lf 4362412057) (lf 4362412057)) (node (lf 15101206689) (lf 1116998268757901376) (lf 15101206689) (lf 15101206689)) (node (lf 68727329366109) (lf 1099000915765919782) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 1004417079266902084) (lf 4764803079)) (node (lf 10805813393) (lf 1080963977066709046) (lf 9002893903664964468772) (lf 10805813393)) (node (lf 15637979273) (lf 6862945485923151052828) (lf 15637979273) (lf 15637979273)) (node (lf 136904835915945) (lf 105014367084580) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206980094371930122) (lf 3227973) (lf 1098993765584617535) (lf 1206980094371930122)) (node (lf 92919941079177) (lf 123151745450019) (lf 1098989367538040880) (lf 92919941079177)) (node (lf 63227757748243) (lf 113260972589096) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 860285394758287372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161240211) (lf 3309929) (lf 9002812823478508863496) (lf 14161240211)) (node (lf 63225878437907) (lf 6863008529720864587792) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 8855301946572114755638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986896951) (lf 860285396368900132) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698373275) (lf 878301993096364056) (lf 747678905225494548) (lf 14698373275)) (node (lf 1581243) (lf 9297915701458217795608) (lf 1581243) (lf 1581243)) (node (lf 1876131) (lf 117661569302606) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 1044957720505810986) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155655) (lf 2056415) (lf 122609505796144) (lf 155655)) (node (lf 121506840682637) (lf 13087506460) (lf 7674728321559367811092) (lf 121506840682637)) (node (lf 11806492703664705503264) (lf 8264979098121896673304) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852564517) (lf 131956428636256) (lf 7852564517) (lf 7852564517))) (node (node (lf 9739988966106397196292) (lf 3359007) (lf 945864786217418822) (lf 9739988966106397196292)) (node (lf 10773348921001831055364) (lf 12885450816) (lf 1062940778772693030) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 7600923335263932383260) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1004392885984198664) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3490127) (lf 6124949611188743929864) (lf 13892722831)) (node (lf 15771984011) (lf 5756068777307456864272) (lf 9002956961756329164850) (lf 15771984011)) (node (lf 51132995510293) (lf 9298239969427482083368) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837136) (lf 1098983321835044876) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1677910023) (lf 3187075) (lf 9003056017858387312648) (lf 1677910023)) (node (lf 1387172460260261908) (lf 9664364560) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 123709890977949) (lf 7896071256936496496698) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283625) (lf 1044925280483532836) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335443) (lf 8658034753) (lf 134155384815664) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 11275624488) (lf 8117513229723985657876) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 131951596797976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 8265123242996786741326) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342585993) (lf 3162411) (lf 945866978798223434) (lf 11342585993)) (node (lf 100617059360903) (lf 1116999922857476160) (lf 9002812842170206535722) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 981870486714220572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399517284) (lf 936853734980976648) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82209907429036952849072136) (lf 3424599) (lf 738665108900970504) (lf 82209907429036952849072136)) (node (lf 61026049810471) (lf 85771570872336) (lf 9002956971651933814852) (lf 61026049810471)) (node (lf 15101255833) (lf 9298023799943902789678) (lf 15101255833) (lf 15101255833)) (node (lf 16577880243) (lf 1004410478975811604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 105564055560256) (lf 936825693676109836) (lf 1677910025)) (node (lf 991287) (lf 1134986279256752144) (lf 991287) (lf 991287)) (node (lf 1827031) (lf 131954281152576) (lf 1827031) (lf 1827031)) (node (lf 16980599019) (lf 1004411579695415334) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1062954527366152242) (lf 11074084997)) (node (lf 1318945) (lf 1008913530592428078) (lf 990882084149395492) (lf 1318945)) (node (lf 15637995717) (lf 8855401009271242670104) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642343) (lf 1135043453861691476) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3391803) (lf 1044949475577888848) (lf 11476787339)) (node (lf 7046766631) (lf 16107724912) (lf 990899676335603760) (lf 7046766631)) (node (lf 132506252353743) (lf 9297978760649094119464) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 860268902083624972) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 3473761) (lf 8560054936911655288840) (lf 3422740499)) (node (lf 62125695688721) (lf 9297915697060171284496) (lf 9002956978249003581520) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 9298167915131978907694) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104933028069) (lf 1044957719029415956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 981874338628845584) (lf 9002947933666353479692) (lf 6107144219)) (node (lf 11511308769138040963096) (lf 8264843990133075312664) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 942181) (lf 8855401031261475225664) (lf 942181) (lf 942181)) (node (lf 14020102025499227553884) (lf 882810541734133802) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 990899676537126980) (lf 4764917767)) (node (lf 12953329817) (lf 864793387331960867) (lf 8560226089090658467876) (lf 12953329817)) (node (lf 1908873) (lf 8043537106642709839900) (lf 1908873) (lf 1908873)) (node (lf 132506789388457) (lf 107764958093380) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940491) (lf 3162439) (lf 1044956066809110620) (lf 9731940491)) (node (lf 92919873962120) (lf 136352529055828) (lf 1062963868517138480) (lf 92919873962120)) (node (lf 102158438020455122562727954) (lf 136350717116456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722499121) (lf 1004410478438940684) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946361877) (lf 3244397) (lf 8707745983091911983112) (lf 1946361877)) (node (lf 133603213598867) (lf 8855256889685120040976) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 123157516910646) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 1004410480049553444) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 864780748853870616) (lf 9002776801278559600660) (lf 18143888187405)) (node (lf 16980074653) (lf 95667712540696) (lf 16980074653) (lf 16980074653)) (node (lf 1892515) (lf 136353267253326) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 1098983323848310826) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 120959097602096) (lf 1106053)) (node (lf 14832345237) (lf 981891931620196380) (lf 8707745989688981749780) (lf 14832345237)) (node (lf 581699) (lf 105563317338136) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 138554572243056) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421956) (lf 3490079) (lf 1004423676470984774) (lf 9740061028098951421956)) (node (lf 1368103) (lf 105564055699520) (lf 8560172046994641551398) (lf 1368103)) (node (lf 44535523139655) (lf 8855301932278463594524) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 105012487651336) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3244369) (lf 8117197971152999383048) (lf 13892706439)) (node (lf 15906201765) (lf 6862873421732043227152) (lf 7674737355146901635140) (lf 15906201765)) (node (lf 12544308438262509764628) (lf 8264961095818015064110) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852679251) (lf 738671709124853780) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 3416479) (lf 7748299120674179547148) (lf 5838921751)) (node (lf 65424633258023) (lf 131951059927056) (lf 65424633258023) (lf 65424633258023)) (node (lf 123160135155868) (lf 9150449853951027707962) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153058410315284712) (lf 1062972118612672548) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 872488965) (lf 17249050873) (lf 891817741525762098) (lf 872488965)) (node (lf 1564833) (lf 963862690173468712) (lf 8707908119275567382548) (lf 1564833)) (node (lf 47834057990151) (lf 7896134288639582126104) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 981902372551442516) (lf 7986798631) (lf 7986798631))) (node (node (lf 1812045835) (lf 3359023) (lf 1044946177043005514) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 13826023502) (lf 8117504234619358806058) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 6715398561528040243240) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 1004418174752014344) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697043081) (lf 3359067) (lf 8117306057544056471560) (lf 114908697043081)) (node (lf 131403384971431) (lf 9150287701274697891856) (lf 8707908145663846449220) (lf 131403384971431)) (node (lf 2040033) (lf 131953073193006) (lf 2040033) (lf 2040033)) (node (lf 2007157) (lf 909808494965243924) (lf 2007157) (lf 2007157))) (node (node (lf 10330320810210796666888) (lf 734172510832263184) (lf 1098955282677366796) (lf 10330320810210796666888)) (node (lf 3691323417) (lf 9150593946049359642640) (lf 3691323417) (lf 3691323417)) (node (lf 53332555735073) (lf 8265069192104676802624) (lf 53332555735073) (lf 53332555735073)) (node (lf 16846250203) (lf 1004417077253636134) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 891820491177246788) (lf 13221601413)) (node (lf 6509830173) (lf 864791194952532022) (lf 7231925407792333471780) (lf 6509830173)) (node (lf 1908935) (lf 9298140881439586730008) (lf 1908935) (lf 1908935)) (node (lf 13282160193960349040680) (lf 9150666042126304673878) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3375425) (lf 1098992666072973375) (lf 13624500363)) (node (lf 57727649128485) (lf 16912769148) (lf 909835981346619440) (lf 57727649128485)) (node (lf 1080987069898670224) (lf 8264979106917989695528) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 738667311078342668) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 3162467) (lf 936823494652854280) (lf 5570453523)) (node (lf 62126769446929) (lf 95667175669776) (lf 9003056057440805912656) (lf 62126769446929)) (node (lf 138003542139083) (lf 7084387493895012302902) (lf 138003542139083) (lf 138003542139083)) (node (lf 136355885498596) (lf 1099000914557960212) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537361555) (lf 1080971122617221136) (lf 6125057704176870785044) (lf 10537361555)) (node (lf 11584834533905444192282) (lf 6715371531134182948888) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843811) (lf 9298140903429819285568) (lf 843811) (lf 843811)) (node (lf 16980599029) (lf 909832139498405930) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 1044957722250641476) (lf 11208302727)) (node (lf 15101075617) (lf 12483584058) (lf 9002956954059747770404) (lf 15101075617)) (node (lf 50033081278475) (lf 7084333436405832597532) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803241) (lf 122610311200831) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537246853) (lf 3293511) (lf 1098999263142838335) (lf 10537246853)) (node (lf 127554691580040) (lf 1080981571400237142) (lf 1062964968028782640) (lf 127554691580040)) (node (lf 1089990970954113218) (lf 963862685006069800) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111225344864161882050265136) (lf 909804096918732812) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5704491029) (lf 3285391) (lf 9002920909869565952008) (lf 5704491029)) (node (lf 1089973376418857106) (lf 8855274904083629555728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605909) (lf 927841584434233398) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 909832139095752740) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164982626875818004) (lf 927848735823216664) (lf 936830091722620948) (lf 10478164982626875818004)) (node (lf 2072733) (lf 9297942723055982067736) (lf 2072733) (lf 2072733)) (node (lf 1990851) (lf 15033172052) (lf 1990851) (lf 1990851)) (node (lf 1007727) (lf 122607492284464) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 9445859000902036996286) (lf 127550328922160) (lf 1597573)) (node (lf 270359) (lf 1134996726765027356) (lf 9002902902068126203924) (lf 270359)) (node (lf 1630403) (lf 8855301930079440338968) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1008919572671791182) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325703) (lf 3227941) (lf 1062958376529264710) (lf 92919001325703)) (node (lf 88859811120685952419553314) (lf 981891934036115520) (lf 8707908129171172032550) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 117658213859356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 1004400582565707784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3162451) (lf 6051198663690790535176) (lf 9346855575561)) (node (lf 1351821) (lf 8264825971336519286800) (lf 9002902928456405270596) (lf 1351821)) (node (lf 12618104422856248672326) (lf 102266258800686) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332435) (lf 1004396185324437524) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 3383707) (lf 7674584201973245181964) (lf 14429659287)) (node (lf 855784546461073558) (lf 7896134284241535614992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553499295900) (lf 136351925076026) (lf 138553499295900) (lf 138553499295900)) (node (lf 8389615707) (lf 860280998456541222) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 17249018097) (lf 936846585403932722) (lf 1409392645)) (node (lf 1564827) (lf 1116999921246863400) (lf 6567788577942053109796) (lf 1564827)) (node (lf 12027736546106338197510) (lf 963853888913047576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 1008926169741606996) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3178801) (lf 1062960569982378058) (lf 5033287691)) (node (lf 26940786663461) (lf 14362001443) (lf 990889780730806320) (lf 26940786663461)) (node (lf 1513271053890756686) (lf 7600842277067709333544) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 1044909887320743944) (lf 16980484325) (lf 16980484325))) (node (node (lf 936828446616682632) (lf 3539291) (lf 6272640657369000624136) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 7084306408210998558736) (lf 9002947965552190685254) (lf 1071961176664260750)) (node (lf 136354475983000) (lf 9150512897748741242926) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389599349) (lf 1004417076045676564) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954912905) (lf 878301992559493136) (lf 8560172032700990390284) (lf 88520954912905)) (node (lf 991297) (lf 6198808653873847435288) (lf 991297) (lf 991297)) (node (lf 106390194929471084095471648) (lf 963875879145603136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732084829) (lf 1044957720237375526) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1105927) (lf 3350935) (lf 909834883244310596) (lf 1105927)) (node (lf 4362346513) (lf 107214598209590) (lf 9002812838871671652388) (lf 4362346513)) (node (lf 15638077637) (lf 9150666008041444212760) (lf 15638077637) (lf 15638077637)) (node (lf 136905372803303) (lf 9298240000213807661152) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559941) (lf 3522881) (lf 1044950569250971730) (lf 15944059559941)) (node (lf 3288670217) (lf 981897981551394894) (lf 1062958370958917680) (lf 3288670217)) (node (lf 47834460741651) (lf 8265006128515753967656) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 1004396184787566604) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3342691) (lf 1098953083654111240) (lf 14161191059)) (node (lf 3959873587) (lf 8264925050528321617936) (lf 9003074085033454960744) (lf 3959873587)) (node (lf 120410684874907) (lf 105565330604086) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147507) (lf 1004396186398179364) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 734172511369134104) (lf 7305649324896429572116) (lf 12550627475)) (node (lf 12550824091) (lf 756688305919426584) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 9150666030031676768320) (lf 1892581) (lf 1892581)) (node (lf 141304224719069) (lf 1004418177033715754) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 1098986074036666436) (lf 11208417415)) (node (lf 319523) (lf 1008908582051905594) (lf 9003074047650059616292) (lf 319523)) (node (lf 12175328513094792527882) (lf 9297942725255005323292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 129755190755423) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3244363) (lf 1062977070374420584) (lf 3154255887)) (node (lf 58827831894059) (lf 1080983770423492698) (lf 1098999263142838320) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1134999473396285480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 1004418175020449804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702645114753925252) (lf 3482023) (lf 9002947931467330224136) (lf 702645114753925252)) (node (lf 958515) (lf 864770298930003984) (lf 958515) (lf 958515)) (node (lf 53332555767837) (lf 8265123229802647207990) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528440393833) (lf 936838888822538276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86322065875085) (lf 1080953530968047640) (lf 1062930883168043028) (lf 86322065875085)) (node (lf 516155) (lf 819738700702728216) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 119861129461846) (lf 7315726437) (lf 7315726437)) (node (lf 115457138689183988937637950) (lf 122608700391472) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2105535) (lf 122609103093808) (lf 286725)) (node (lf 88521223348365) (lf 837759151358033948) (lf 7748434233061047418900) (lf 88521223348365)) (node (lf 1564855) (lf 102264782405656) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 123159932829786) (lf 7315693637) (lf 7315693637))) (node (node (lf 13745036271621) (lf 3391773) (lf 936857586962661446) (lf 13745036271621)) (node (lf 1400995) (lf 1135014320964337722) (lf 936839987327270950) (lf 1400995)) (node (lf 129207314768011) (lf 7084387479601361141788) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266891) (lf 1004384089891045384) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956875) (lf 3408207) (lf 1099008059235991647) (lf 9731956875)) (node (lf 15772016811) (lf 1135030262339436640) (lf 9002902918560800620594) (lf 15772016811)) (node (lf 46734814781461) (lf 9150593959243499175976) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014928) (lf 1044957718492545036) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85772108734596) (lf 3252619) (lf 8707854069482969071624) (lf 85772108734596)) (node (lf 958501) (lf 9150449830861283524624) (lf 958501) (lf 958501)) (node (lf 105181121531399715726983196) (lf 105565599039546) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 136905775554793) (lf 990882084351082532) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1204363) (lf 8658067521) (lf 134148203733040) (lf 1204363)) (node (lf 778267) (lf 837761900606865448) (lf 8560226080294565445652) (lf 778267)) (node (lf 1459212463387459588) (lf 117657945423896) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 8265105228598277226574) (lf 1892455) (lf 1892455))) (node (node (lf 11342520453) (lf 3227943) (lf 1099000917913403462) (lf 11342520453)) (node (lf 127005338443943) (lf 1080969474624847936) (lf 1044928579018031146) (lf 127005338443943)) (node (lf 131405532717255) (lf 138548935098396) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 1004411577682149384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44533509398537) (lf 3391829) (lf 8117233999950018412552) (lf 44533509398537)) (node (lf 1433647) (lf 6420169578360718196752) (lf 8707800059272789360708) (lf 1433647)) (node (lf 9076798001593970114710) (lf 8265006131814288850990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 1004400583371014164) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 89619861889040) (lf 801717702841729036) (lf 14429905047)) (node (lf 532535) (lf 1008885487811330064) (lf 532535) (lf 532535)) (node (lf 778319) (lf 117660629778496) (lf 778319) (lf 778319)) (node (lf 8255266875) (lf 882810541465698342) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630814725) (lf 17248821441) (lf 1004423675128807474) (lf 4630814725)) (node (lf 1564815) (lf 11678277678) (lf 882795691481890852) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1134990677303263256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1117015860944044116) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3506487) (lf 1004418179583852624) (lf 10403029131)) (node (lf 26940786663433) (lf 15033720928) (lf 909834881834975280) (lf 26940786663433)) (node (lf 15101206735) (lf 819747496795750440) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 1098983321566609416) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3375457) (lf 8560036922513145774088) (lf 1543675923)) (node (lf 62125695688745) (lf 8264898028930557345808) (lf 8117513259410799607882) (lf 62125695688745)) (node (lf 51133398212635) (lf 9298140893534214635566) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566549) (lf 1004423673115541524) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 13087408144) (lf 8117504218126684389388) (lf 1269787)) (node (lf 8120705065) (lf 85772107743256) (lf 8120705065) (lf 8120705065)) (node (lf 9445746397716005126304) (lf 1135012667535818816) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 114852675792889672658419804) (lf 105014769352746) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 945863686705791044) (lf 2617368583)) (node (lf 12953329821) (lf 1116999922186387510) (lf 9002902910864219226148) (lf 12953329821)) (node (lf 1908945) (lf 92369446043676) (lf 1908945) (lf 1908945)) (node (lf 15638257833) (lf 122606687084582) (lf 15638257833) (lf 15638257833))) (node (node (lf 1206980094170578948) (lf 3260741) (lf 1098993770618060882) (lf 1206980094170578948)) (node (lf 128104447402149) (lf 123156241842260) (lf 945870276460675120) (lf 128104447402149)) (node (lf 102158438020456222141603906) (lf 11274977320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186217) (lf 1004400582834143244) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161436819) (lf 3342697) (lf 7674728314962298044424) (lf 14161436819)) (node (lf 102816619585683) (lf 7084369458605781860368) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 9150449851752004452406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 1004400584444756004) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 837759151089598488) (lf 7231871355800711905300) (lf 1286173)) (node (lf 12953542813) (lf 6715398552731947221016) (lf 12953542813) (lf 12953542813)) (node (lf 1925351) (lf 119860592590926) (lf 1925351) (lf 1925351)) (node (lf 16980549869) (lf 1062954526829281322) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 155659) (lf 2056383) (lf 115461539381296) (lf 155659)) (node (lf 14832378013) (lf 927831143905607708) (lf 7748515297854340235284) (lf 14832378013)) (node (lf 140750441922720) (lf 8855274908481676066840) (lf 140750441922720) (lf 140750441922720)) (node (lf 6778560549) (lf 136354475212896) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061023700435124228) (lf 3408159) (lf 945864779774967878) (lf 9740061023700435124228)) (node (lf 11342749829) (lf 13087801408) (lf 1098969576328527910) (lf 11342749829)) (node (lf 1053962173196812426) (lf 864776895999770652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 860278797419986952) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3539279) (lf 630578717843881992) (lf 11745222795)) (node (lf 8633913991695749628042) (lf 6198790635077291409424) (lf 9003056040948131495986) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 9298275998224501112872) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731804368) (lf 1098955282677751820) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691192343) (lf 3219847) (lf 9003074032256896827400) (lf 3691192343)) (node (lf 1499191) (lf 117657408552976) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 8043645209526441345082) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018101) (lf 1044957720103157796) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597587) (lf 8657969249) (lf 882810542271004722) (lf 1597587)) (node (lf 1319067) (lf 11274838056) (lf 9002956945263654748180) (lf 1319067)) (node (lf 125357547602052) (lf 136349643374616) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 9150593980134220103758) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342651529) (lf 3195179) (lf 1004418179181199434) (lf 11342651529)) (node (lf 127005875364007) (lf 1135012670153392192) (lf 8560172049193664806954) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 1080949679992766492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639378441600868452) (lf 936823495659749384) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 79724190736521) (lf 3473751) (lf 6567779555349635563528) (lf 79724190736521)) (node (lf 91277957943850287122169870) (lf 8043483056850111528976) (lf 8560280149878373056580) (lf 91277957943850287122169870)) (node (lf 2040023) (lf 113261375242286) (lf 2040023) (lf 2040023)) (node (lf 16846315731) (lf 891794096455729172) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 113260637044803) (lf 990868890009862156) (lf 18143619751945)) (node (lf 4362526761) (lf 8855401004873196158992) (lf 4362526761) (lf 4362526761)) (node (lf 1827023) (lf 136352327729216) (lf 1827023) (lf 1827023)) (node (lf 16980599003) (lf 909832139229970470) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 1062972119552196658) (lf 13221568645)) (node (lf 2214830105) (lf 1080971124630487086) (lf 1044925280483147812) (lf 2214830105)) (node (lf 13356277897) (lf 8265123213309972791320) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 8265123247394833252438) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3506491) (lf 1044949469739343952) (lf 13624270987)) (node (lf 57727112241161) (lf 16644333688) (lf 1044942872669356080) (lf 57727112241161)) (node (lf 16175079633) (lf 102265856147496) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 666609717040283660) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570224147) (lf 3490145) (lf 801715503818473480) (lf 5570224147)) (node (lf 35737416572945) (lf 6715398548333900709904) (lf 8560280156475442823248) (lf 35737416572945)) (node (lf 104576584825608357357895706) (lf 9150666020136072118318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135043461982863588) (lf 1062930883168428052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959644179) (lf 1008895936393117712) (lf 9002956940865608237068) (lf 3959644179)) (node (lf 1531963) (lf 8855139800492854706200) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 9150548936441364922432) (lf 876647) (lf 876647)) (node (lf 14020102025498824900700) (lf 882798991828877354) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 1004423676336767044) (lf 4765048839)) (node (lf 15100813465) (lf 864793393975787578) (lf 8707800041680603316260) (lf 15100813465)) (node (lf 1044949476048404616) (lf 8264898035527627112476) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 122608834625599) (lf 16712016101) (lf 16712016101))) (node (node (lf 10537246859) (lf 3211591) (lf 1044957723861254236) (lf 10537246859)) (node (lf 127554691580068) (lf 138551552344148) (lf 1098992666072973360) (lf 127554691580068)) (node (lf 102158438020456222074355730) (lf 138549740404776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129454063665) (lf 891817738975625228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 3260781) (lf 9002893888271801679880) (lf 46731190542357)) (node (lf 837769598262853778) (lf 9150404794865009737744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817045) (lf 131953610063926) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130743) (lf 891817740586237988) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 864774695835664408) (lf 801722100888240148) (lf 51129505521677)) (node (lf 1581213) (lf 8264925054926368129048) (lf 1581213) (lf 1581213)) (node (lf 1990891) (lf 138552290541646) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 1098971775352168490) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 120952655151152) (lf 1138821)) (node (lf 14832345229) (lf 1008895937198424092) (lf 9002893894868871446548) (lf 14832345229)) (node (lf 614467) (lf 7600923333064909127704) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 138555109113976) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432583) (lf 3522847) (lf 1044943978019749958) (lf 84122371432583)) (node (lf 30239724216359) (lf 963875884313002048) (lf 8117504232420335550502) (lf 30239724216359)) (node (lf 61028197556295) (lf 9150449837458353291292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 74773166424072) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3260753) (lf 8559919828922833928200) (lf 13892968591)) (node (lf 1400973) (lf 7084234350616960499728) (lf 8117459212916736180292) (lf 1400973)) (node (lf 1761367) (lf 8855256906177794457646) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 1004392886789505044) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 3506557) (lf 9002677717688710758412) (lf 10268893331)) (node (lf 65424633159703) (lf 136349106503696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232520860) (lf 12482936890) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 1098983323445657636) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 17249050865) (lf 1004411580500721714) (lf 1409359877)) (node (lf 1826977) (lf 981877088682983464) (lf 9003056024455457079316) (lf 1826977)) (node (lf 56630687883271) (lf 8043708241229526974488) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 1008923970718318676) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3440943) (lf 1044946171204460618) (lf 2885787659)) (node (lf 8486322021408760414342) (lf 688163) (lf 882803388063301680) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 6862972514117985091624) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091621) (lf 990866691188293640) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114909770817677) (lf 3391835) (lf 8560027915313891016712) (lf 114909770817677)) (node (lf 131403384938639) (lf 6420223621556246741008) (lf 9003056050843736145988) (lf 131403384938639)) (node (lf 1843353) (lf 136351119769646) (lf 1843353) (lf 1843353)) (node (lf 66528306159701) (lf 1004413777510744084) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 84122774184073) (lf 756694357259911184) (lf 9002812825677532119052) (lf 84122774184073)) (node (lf 8120623129) (lf 9150666003643397701648) (lf 8120623129) (lf 8120623129)) (node (lf 12987084341976450695248) (lf 8855365002464456196160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16846250171) (lf 1004418176765280294) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 891820484734795844) (lf 11074183301)) (node (lf 2214797329) (lf 12215148598) (lf 7305712384087305895972) (lf 2214797329)) (node (lf 1630345) (lf 8855446045267516456984) (lf 1630345) (lf 1630345)) (node (lf 13282196222757368004648) (lf 9150593986731289870426) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 1099000918584492112) (lf 7453250302387237781643)) (node (lf 2751766537) (lf 16913031292) (lf 936857579513495600) (lf 2751766537)) (node (lf 1728595) (lf 8855274917277769089064) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 1004392886252634124) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3195235) (lf 990866690986606600) (lf 10134659219)) (node (lf 11216124835161333678120) (lf 783705505637187600) (lf 9003002015344788996178) (lf 11216124835161333678120)) (node (lf 121510733373595) (lf 102266795671606) (lf 121510733373595) (lf 121510733373595)) (node (lf 138554908754148) (lf 860278799299035172) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361547) (lf 1116982327450206224) (lf 738671705970737172) (lf 10537361547)) (node (lf 11585104751532957909018) (lf 6862945483724127797272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 8855446067257749012544) (lf 942187) (lf 942187)) (node (lf 16980599021) (lf 1004413778987139114) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 1062957277017636932) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 13087752250) (lf 8560280132286187012132) (lf 8265006124671490523280)) (node (lf 58829979607051) (lf 95667980976156) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175145129) (lf 120959097626716) (lf 16175145129) (lf 16175145129))) (node (node (lf 702640716170477700) (lf 3342663) (lf 1099000919389798492) (lf 702640716170477700)) (node (lf 127554691563656) (lf 1135024766928781398) (lf 1098993765584617520) (lf 127554691563656)) (node (lf 981902380672499858) (lf 1008898681950863400) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111225898279995991998988336) (lf 1004413776973873164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 8117504215927661133832) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 9150422809263519252496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1008906378532257846) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577781943) (lf 909817291058266148) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875817996) (lf 963859940656201752) (lf 945837291111579668) (lf 10478164982626875817996)) (node (lf 138551351525532) (lf 6863008534118911098904) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990819) (lf 16107044948) (lf 1990819) (lf 1990819)) (node (lf 1007711) (lf 107756703440944) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 127558314950704) (lf 1138823)) (node (lf 270351) (lf 1135014318951071772) (lf 7748542319452104507412) (lf 270351)) (node (lf 1663171) (lf 9150449835259330035736) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1080977167783460942) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342520455) (lf 3309861) (lf 1062958370959122502) (lf 11342520455)) (node (lf 88859811084653856798556166) (lf 1008911876090232867) (lf 882798990016774186) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 119857237147676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 882810539452432392) (lf 1941613) (lf 1941613))) (node (node (lf 18143082815497) (lf 3195219) (lf 666607514862911496) (lf 18143082815497)) (node (lf 1941669) (lf 8855121781696298680336) (lf 8117477227315245695044) (lf 1941669)) (node (lf 12618104422856248672278) (lf 9150422825756193669166) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332403) (lf 105013292957716) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3408255) (lf 9002749775282748817420) (lf 12282159251)) (node (lf 1107989974220161190) (lf 8043708236831480463376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 138550948364346) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 105014500917286) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 17249018081) (lf 945860937054306354) (lf 2483134469)) (node (lf 1826971) (lf 1134999476013858856) (lf 7674593222366639472676) (lf 1826971)) (node (lf 12027736550504384708614) (lf 981868287690965016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1080983764853276756) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3211569) (lf 1062972121162809418) (lf 2885902347)) (node (lf 2751782949) (lf 14362632278) (lf 1044932977064558640) (lf 2751782949)) (node (lf 1513262256791076880) (lf 8855220874082240544808) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135039063399416036) (lf 1044957718224109576) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936836693155233932) (lf 3178845) (lf 747672308155727880) (lf 936836693155233932)) (node (lf 1071961176664227982) (lf 92368640737296) (lf 8117513257211776352326) (lf 1071961176664227982)) (node (lf 1794139) (lf 1080959575597416494) (lf 1794139) (lf 1794139)) (node (lf 66528306045013) (lf 945860935041040404) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805780629) (lf 837759150552727568) (lf 8707745985290935238668) (lf 10805780629)) (node (lf 335897) (lf 6420169582758764707864) (lf 335897) (lf 335897)) (node (lf 12987084341976450596896) (lf 981890277923520576) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727732019293) (lf 1062954526560845862) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1004413780731969604) (lf 1006706695)) (node (lf 6509830161) (lf 963877534855512118) (lf 7674728330355460833316) (lf 6509830161)) (node (lf 14027366537) (lf 9298239960631389061144) (lf 14027366537) (lf 14027366537)) (node (lf 16175145191) (lf 9298276029010826690656) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 1044957723190165586) (lf 9887580933094851559428)) (node (lf 7046832169) (lf 1008919577168183374) (lf 1098987168514752560) (lf 7046832169)) (node (lf 63228026200147) (lf 8855301938875533361192) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 105012756086796) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3178857) (lf 7231925392399170682888) (lf 12013723795)) (node (lf 3959840787) (lf 8855220860888101011472) (lf 3959840787) (lf 3959840787)) (node (lf 138003407855771) (lf 7600923349557583544374) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147479) (lf 105014366699556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 878287699444989976) (lf 7674584206371291693076) (lf 14698111123)) (node (lf 16845856947) (lf 8043537104443686584344) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 9298239982621621616704) (lf 1925349) (lf 1925349)) (node (lf 17249050869) (lf 1004423674591936554) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 1098986069003329604) (lf 13356032135)) (node (lf 352291) (lf 1008913531397734458) (lf 8560054953404329705510) (lf 352291)) (node (lf 12175328519691862294538) (lf 7084369465202851627036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 860264503768612872) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3260747) (lf 1099005865245966440) (lf 5301739535)) (node (lf 10994736874783047434250) (lf 1135026963804553306) (lf 1062977062656868400) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 8265105207707556298792) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107217) (lf 990868890211549196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702645114753925252) (lf 3506545) (lf 8117513223126915891208) (lf 702645114753925252)) (node (lf 3422855189) (lf 7896071233846752313360) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057693) (lf 9150593966940080570422) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121147497) (lf 1004417077119418404) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537361557) (lf 1116999920173121560) (lf 1098959680723877908) (lf 10537361557)) (node (lf 516151) (lf 8264961083723387158552) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 123159664394326) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 108864469516336) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p38082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c0878030a977502ca4e442b882610aaa5cc4070ede066c1d054b78b4220cc2dd44f9884213e2a5ac57d291952ce12994b1839607d2a57c5092655087641585a52952136449a8937133a26544a3892b0b76087428f54ad905615f4a4e94ab84aa254c0fa888b91be222aa46c261291952a60e987a909b21532a53c0ab294b09ac0e245bf8b4216faa51c6d10d9e17e2a50c40703360e72a4fc94b1313262c4c4549d8b4209542be85baa93718f433d549980ea012c0585497a4664ccc2839356a92b200440487ec89f31ccc27c54939eaa43a42839080a9234b4c8ff850725ed13e60b384f8a91f15f4707548d8b4220cc2dd93ef0819522e1178239038952260268075016122ce46988b2a90f08dc12281c4a90b016c217548382ba13eaa40c01d004a02c2a3fc021016151f62d685a90a7951ee03a82b6a8f316ac2d684f4a8ef1914320881ca8eb098c0e25473869a34aaa38c42102ba13e29f4c83727d151be21084f8a8db18b40328657012251ae4b28867928a219aa34d1c3238a12548e6531da63a4c8424a9328a72b0a1431e82b2916b4e5445a546781fa0cc231ac6350e360e542ed82a110ba2572a32c8210e7a1f2aa31c26501e604fa19fc409067d514ea29945aa8c3180432b545f8676517636e86d90bf1109e2098426a8b709fc05b8300881f211c207545987560eb461754578c0210aaa2ac28307420ae2a29d38f10d5514602b817ca89f382470a85711c1945268a4915b0592462aa26c8230f95512e20287250e520f8aa24c0410859511e13f80c3060110b6303842c915b181c340841304fe02dc0208301115a10b2474c94511d15116311805b0525510e3108750a88318643f38750a87f1fa43a9543d91d622064698880a87745fc8c4850522d54dc63239370a87305d40fa54378d9210041a680fd065d25e64c9899512f150d6085813ea867168441784bb0b794d8e07980ef26c601e401854318826181c214542f82462e4aa16c0b7278d50ae3d58835103950a620e85af0b5a111aa13c2732809050e06182fe827b050c119813ca84b0a0c02b8292a8470d1c1a88b52a843043409d541fa83e18343049338a83f498c3029264a83b17e43a586bea837059c27e5419807610a4046941790c2238aa0ac03b085101ee20e807b022e111a955c27f05024aaa1b5c03126f60dac1d054138196122aa08c4bb096a2e2aa07c99d1169503611a82470275502e4a49409932a221a3d5c7ad0f5617e2a03c271280b042c0a05403a4964a1c1609154a8031a4c37042b5850a0ad29ffc0cb09194dc61429370a7fb100c420840ea7f71a5c246848900521ec42fc53f98806103a9fbc27102854fd60e6854ea7e71b241a386f8895b16bc08b84aca7e3032c24753ef91b6253e4a8894ea7db09c40a053eb8f52074c1eb53e98d9e20729f3c5ab080a1ee440e53e584ea103a9f1c73302ce0dca9f0c10b27bf09c409c53dd8e4617e43b58754a77f176c9df86aca7b70f141da8d5ca7b318dc037843ea7af2aa49eac08f27a7226c430c98f10c14f4636a870ca79f20dc3f653cd92da22729e5c2db15514f263e286aca78f00d409180e2a78b213447053c385aa2aa29e0c5db277f25a44c68954a77b19fc35453bb8d021aa29dcc429276f1ab49d9c8e512db261c4b648ada76622b29dac779034e0e8247cc8f92767263447053b191f2263444c428d808209fc307828c836f06f40db824aa75f182c022851108594eb62fa85e1085d4eae38086fd10394ea639887b906e94e9e12a822d0b7622344ce894690ff25d443f488f8a9e08b449b8995111d4e9607388f9131a21aa9d1c7870f1a20729d0c6d30e194e761198231067e20441d147118daa0cfa0c3c7af0acd06060c3801903011abe20f939c8d571abc2e586aa8e171c2c4018710a73f19fc356539d8d360354246539b8b9e19529ccc15902ae092a256c6df09594e26204833ca6c707f410380ef0496055c14280f7006207f41039362a6df0a249b740098012000c9c448ab8b5e12b242ec85d115523d64a288f4a72f1ff437c899b272b26744bb48ed931a23e2426c84d11d94e4e00380010c5e0a7a9c8c8ed131a257a480c41b12014e3e4c688aca70f23bc47d49238d024e1a464c85d1191215642a8922a71b002400089618c5a10f2428c85112c14e2e32b85d10e9123be42888eea71319fc23e538792d21ab29c2c6ad11f226344b453838d5a1aa441186f8914b263c45249018c3e10ba19cc4090671216642c8900a70322944c788ae91472634451537f8c5e195a9bec15d030921e64a681a592fa21e20d0c1a1034a00c29bdc1a3033e00c29bcc199032e00c29bbc7af03b6159a9bac0fd069204b29b9c70d0c221c3a9b8c07f056d332e465899d132110361fd840c8eb3026405180308ea71d642f087529987330c1de83a70772332a661ccc31ace0ea46704cc3875a0f046614bf9a6e24dcc1e183ad17f14dce9b88d670756307a9b8c3bd074e0eec601536f82b61ca41b9536d8bfe1e0c3a44aa984f60a32527c2850bd20da415c49d5958a136456049c393722aa44e1834d148526e64dc8a4f069227529b3d367151d4dae0ad80310bea0dd25a8c34b06aa2d429b4cd9b06ba35ba4dcc34b06aa26e29b3ca4b06962b329b2c07926c701f41254b6186960d545b0536180aa10ba9afc0510309) (ReplayFast.packedGroup 6 0x558e35c85f8aac303c40768030aabf02a4aaec26b0271556e25d835527dd55660cd83a0aa3f1b1ca8f5557869203f4a95555580a203daa95c40d2a5604aa0eec7b303b90db6084814083bb07741b683e2aaa31b241a59550aaa70c0c9c45551aa62545c37b49998f9a222e4458998aa9f02b409e554d8cee1c2aaa5c10d028155261878324aa8f042ca31554583360e8aaa1c0ab2995550603a82b4aa0354042de553f8c7a0ad22c8c2690b22171aa9ec1db0ad10896112953b8d8e126aa9cc23b027554de9e686acaa23544437b553592fe1be23f7c1e50f7215a237dc16f03e91bd637d87ef0de954ce12a85bcaa63094ca96552faa4e236c4a785beaa5b20c4206552b90f6236aa94c10b2711549e419840caa4b01341495523a81607daa90c94f11714fbe419840d27de16f2a8fc0ff093554764bd86f8aa37072c0fb55198f5e15a2a8bc8dd1301545626885c6aa270134a795511aa1a16faa87c1cd0f3a13642a6550d929e25faa85c6d52711542636f9388aa0f1b341985457825a515c37c550590aa239aa81c79d0a9954063e694ff93062522a7ed43329f721e4096440f8806103aa7cc8e9112953de4598896a9eb015ca79c617052553c64ac8946a9df216c4a354ed84ce4fe2a75c07100e6092aa63c857112952a6308867aa8cf09b49fc545f845a2572a2bc87d1301508e00f80b0a83b1b4c383541981fe04b2a0ac82527f715fca7353f58a0a47c29f4c4d30e154f9636a833aa7930f644688952a787059c3998374a77300540108184a6c701449b1433788120cda1b5c40706d54e9e30c941ca73b16849d3538b88264ee29bac5ff27150cf6142833c843b1d7c10e463584fa18d29b5c40928bd2696209941893470a14a6345bb905616ea4d0c6052791267e144936a933b168ca5449958076515a3d6c7ad27d1264e2009466931f0d4ca11442d882610b24c6c4132829050e34481429317211438649878b464fd24bec2352739258642193e492a310544b04945883e4fea49dc60327850cbe200832e860309fc18042ff84fe0bfa240c4170901237e12e93748b7b16842de4439882a10e221fc415087d0a8613e82a0853b09f414e429f84fa0a7a14dc27d05350cc6200833088fb105c23e439987fe0e62199c401066510a62098428884b104c21244eb883213aa21dc415087510f620a843c89cf106427344ef883213ba274c41909d1153e2d1854e8937169c24d489191be224246ec8df11b9234646f88d09177237c45d487d91be21f2116c951045922264a88888921b254448648d392a224ea43dc95110f5004e46980129143234c450487391a621ca434c8d310d1215e4a288569233251448c4871928a21c24bdc97d12f5242e4be890a9253262c49448c593162312496c98b1259260e4ca8992926f265449b4927932a249a466c995119925664ce895890b7267442d4935933a24d2482c99d1209232e4ce88ca92eb25d44c1494392ea250a4a0c987128124564c3891491fb261c47e48c1930e2302437c98710dd244e4c78912917f263c45f4955931a2552425c98d109524764c6891c8ffb26943fe499b933e1ff24aec9a30ff9256e4d087fc92b3266c3fe45db92b2176a4abc9570bb525564aa85da912f25742ed489592b6176a116c8950459224e449822c9123225c116488d912208b242dc88d0459004e42d801290af215c009485390a6004a427c84f0025212e4258012910f09542d085bd1292265444381cb03ea264c3cf87cb128e2674465838307ad53a602c842e87ab0ff41ea43d787fa0f5a1ecc3fd07b115362d1854c8a3b169428e451f8b4a147a290c5a50a41127e2d3849e893b169c24e447b882e11ea23fc41708fd11e620b847889db106427654e78b4216ea2dbc5a10b6d16e62d085b8a98b106ca6254c18b565302a5bc261296d061e2d58186a9130b94a44440f84ea103aa3dc28528f54d8620d9360a90b106ca4254838842520aa19c25f2865511e3449446a9cb09c4a1a5413883e504aa0dc73328354fc620f93f0a75f104c9d753a985124ea29f5c3fd27d54ffe20f93fea7b310549ec53ad80aa4eb2388c4090e214dde2c793768677102419d434188120d02149c283052512c62d784b08ac716ac2b1442f883610ba248c41f0921122e20f848a8913107c24444ab8b5e12aa254c5af095112be2d784ae873f101c1cf43a3880e0e8a1d2c407074913d621084f487c710141f142b7850a0ada159c28505650ae614282b886df0a241b7437385120dca27ec42109f913de21084f685630a1415845278b5a149a1cec40707390e8620383a086ef0a241bb437185120dc21bac28906e90c3e143830e888f1074223448d883e1232247c41f091d13ee21084fa8ad716ac2b545678b56159a2b2c5ab0ac915a62d585688b8f16a42e354bf883a52faa3cc42128f1538e3109424a88b0a0ca2253e385124f8a9dac4072769538602c8900a9bf116c09e54dd8daa1c3aa6dc94b110b262c442433d85620adc320833ca9b30ce4089810b0161535e2bd948ca9ab07fc12554d3808a10aaa68c6130cf6533e2f487509263254449854cd8daa1c22a65c26b0281532615882b3002a1774149498591d22612a63c079297a0ad2322c6450c7a1e52a62c61b085d530e35886b70bf153060f18186866f207419b824aa97f01fc3238446a97b)) (q (ReplayFast.packedGroup 6 0x4022b5bc5e906ed5ad642a88f2ad6704849eb53d3a7a62aa2b58c5a7020a08b281dc45b20753ce622d8f38a073145ca37903e9e673ccc7ba837f20715abe7668ee506fe3b4ab56c40708125aae323807f05715aa6244848b0bce007c15c56a78d1e4fc2b52c01f01ed5a8e10880f6ab6756cc0fa56a18172227c43880e6ad3b18b421c56858aa24fc2b3bc0c30d1211fa7e1c0b901cd3e9e37586a69f47187c9b04f9d880a101c0b3873306ed3d5e34786be9e3318549b04ed991761ff2747cf191eae3b6401a80411d1e118c7d34f57ad0a0c747ab4f199f3a3e8c78c4fbf8bfa3ebe37586a89f471014203837b07123f0c7d18f9f8e520dc27cecf9d1f86101c202960506fa3e8a7cecf9f1f5e3e727ddc0b701cd3e76b3b81811f3a0704b4e4f9d9f763efc20296851eae015c0c28027081218843aa85ef061e3e7434087530f7653847d3969f8c0e4e2ab4ec79105e93eeeb42831f1ead3ece2e0859c9f3f21cc4b996851eae1014201831f06223efc7cf8f9d0d025a741fb87bb0d5a1aac2fe86070dda3eec7d3845d1f655a761fa87532d0a3d5c1888f9d063e3efc340887312e659dcb4e86a90bfa19e47dd569d9f3e1bac3c88fbaad3721bc44e4faf880a10240f382111db2039c05980b701723e747d7869b061d5a16b4283791f455a6639396978c261d52b4ac21326bd5a4e316969180ca10fab47c62d28c15a362919470ad171c840aa84eaad1305740c156878c3e013ab42c405080e0dc4b0287291e320e2c7e156838f76079c1fb568180320a4a027c04f085d59fe3939482acfb201c40a8794acef59dc7d1967d06f23d5ab3ed6771f4659f41be8fc2acfb59dc7d194e306f63c62b3dc04d2cf318841495677880a101c1b8836f2c0a178439480191e320a4c7e1838b1ead59d620384092ce701d415856258d925892b38c3fd0f3e2562a95c83104ba0d54a95566f808e59b6212957baaf62aa2b35c287050a0ceab34c26104be2deab33c84528cd567641e86750e111cc6398959caccb1e7c3e655e1806252f4af05663a7120cfc18382a70bf15986082959eacbf20044088708acbb15c43ce882504aa5804ac7565b84be03fcb0785beacb3018c01d8091282e109ab2bc1e50f72159ab01c8252c05595608381090061028605080970061594e0e5879f07ad57c613a95f0aca320942b885bcab63097c25b95b0ac9f09c49fe41f78afe07dab26c1910ebe147ab25d2ff23160b4c93c56498afe33f2b23c2d7249d53fea7f87ceac8b591416f82d124f1591692882d925fd590e23382f6aa47548ca7353c983960954ac7879f279159060d3852697a715c45e941658f3a54020b0c16502c2092ab1fcc310afe2f1ab1ec40712c1388671084b7175558ee5c384b71b7138c6b1d8e5b176e12dc718563bac7612ec25c8e2eac772ed425a8ba4ac731b7c08b84ae930b26143a455c5ab8a10a2a93c2612a4d58de5cb8e0f0976384ab1ac3a716dd58ce3948754ab532564ad4563181fe094425b958f2c5f21e40954893912604aaabcc25f2af204b2a77c5a1032253bc2df5615ac2a077c1b7562d80c60a82afbc6df2bed58ae19c8241074958569f1961506e158a60b6824f03e9589e3ce87ccac4b0d3437b5623869a31eab10c16d2c3f0d74af4c79f03960f5caf481f4ac3b0e048ae561b9c1e15fc6525619904a221ab0bc79d1ba558563988566ac2720249d483a0ac23067c1ce560f89365836485894cac170d749f5560986ba0f5ab03c57b04b6580ab02c15b06dd580ea739601a9fe1f2aaffc0ff01fa34f2a80c8252a0157f6a7f85bcabf752f419f55f98842107c2b255f7822e0cfaafac891121d57ce0ef824aabe3211c2e355efa7f257b640088032ba957ae44581f6abd32224467499983961e7c4cc81f6abcf221444655e5856a0e8aaf1c88b0f95221e2bf8886abc30c149c455df87fa232c42d83d7031257761ad83a0abb707342a655d9847615a2ae9c2a306760ce440895d2abaf127424d862d2b2f565c23f55d585460cfcae9c241074557460e783d6a70721ac438895512e21b149c1862b12b1573e1819509822e5422ae6c0e32b9721cc47555c98602018c42b88b0aacf05acab355c788fe23f442955c58cae570e42888e2ab1709a4ac554c580aa5312a75c04b29d600c2ae0d4eb016156fea7f94e6ab7b08ec0a053ef84c24fbaaddc107027d56e62ef85ef0ea956b618495acab6f24dc4a455b5881a07dcad9c88911b556c607f812a8b2320e42c855af906e1aec9e855ad86ce00c2ad5c26501e602b409c41d583aa075c0184893834a224a483c937120d56a64bb86f6ab4f039cad2c6ad2b4721cc4b955a1906e1aec33b8708ab3f1b3424d559d8e5a2072acdc6cd065d5666428889aab2f216444a55958d320c3aac9c8270819564633b94ccab1f15fc41285bca7e725344bd81a5128e503c1a980fd0d924fcc4c982cf025956360e5879f07b1562e42185c6ab1321143875587881a1f344c188d6ab0b05ec0bc80308e230a8c1d182410e21560e486895c92b7256c4968520ab03211ca33557f90a225aaabec1cb03ee50244a485b8aaf72284475557990f216faabbd40f10e955d6054826b2abe55ce12081c4aae3133c9e840a3814603c409e556fa6f60e8aab6c105093955ae3dc856aaad319dc3875567839207d2ab2c3230279) (q (ReplayFast.packedGroup 6 0x3b4a84ec3871d11425e20384090c7a0ae40108015101d40d601d842b282e023a407c21503090d8e1bb8e8f06c6203a7ffc8f511293bbe34494f7288d0d8e142840708120d8ca644ec185c600ec47588e310d2214404883b728c10d8eb638363219a3bbc74d831f1d2a101440c8807080e1c2476086eb26d13bbe86696ad2d8e0d8c40c8247100e08d484b8fff206a0c7c384909d0dd60c7409c8eef024210142038b7506ba2db284bd0972d960d8c15d803b085218b401d8407080623ac471886910a25abca3081a90ef62fe284bc3632d8e5ab482a8e9f00ca0b8cb6490971ff22594433831d1dd200d485156c9850a101c20494c8a12f5ab482a862d1ff20aecb6586550dd65b22763c7832d1d3aee10b937c86c75b34b6590712d9e3f84b5690972d8e3aec032803b080e1024b6b96d105760ac41598ec7003e179c313904906c642d4246849320ce10f2b6bd6cb20e25b1c75d96d5807621a4b69c8eb08515b46b5690972d8e3aec032803b011e5b4418e8f02ada35b1c75d812120355b3eb5690972d8e3aec032803b048e08d420484031fce42d418a90f90cfe10a447588e510d225b418986a91e06406c09c898f21455b2eb6590710c0e5b3618f90f8ad9717f430096c9863e41dab63c2e52ce9203e1bb880f2d8b5b1430186011ed15b16838860f1f15203e1bb880f1d1d24be2f386be9217242c49756c382aa212a45ac34d2c4a22d44c956c186aa0d3469156bd8fce1afa81fc2b900ea0bda407d03f101d5aee3f38752ad6f00540c156af80ca0242955c0af17f1428e090808ea09b1afc2f78750a07f433481f8f69205f0de4817503fa19a40fc8268f64a0a31c9ca38504d880a100c1be837b1f2e3c4c3f383f703ce084418c8ed31eb6010421495cb1f7540fe1c38379207d410e00a8021030540fe86696ad20a2428c824903f05760b6cb3a8e9aa07f011c5548619113e226c474885108565a3c3bd87550ea61c9c3f2903f09fe410a407c80f219a4aac8268f8b21cf0e04824504da19a41341be8f64a09b4334b56840708120e04023903521ce4132955cf69070240ba763c405080e102415882b300425ada407c80f25563b1aabdc065281b06c404852abad5a101c20490a3217643347b2904d008e439e87382b105762aa415d862d1136214432a86eb1fe5439e02380751d360b6c73250cd880a101c204837106de17a4861c021057142ee202840720fa3e7c81750a3880a101c81a8f9f21453b1e202840721fe3e7c824480f901e41c47c58ec71d763e2c023901b05a63992763c0472cea0aec763508d816e038a407c379101d419e4268f7591c210a2407c80f2d5a3a247b78f912cea18b415d8f5f0dd619544b1896d20ce4ef47ba50679fce4eec7ad480fad5a10142038409101e0aec16d82b105663da47b78f9100ba007c2f3862700760c3c7ad83631eea12342498951109a23844c643638d02104c1408405080e030c21488e112aa212c1b283631aad203eb56880f20aa3dbc7bdc0471d8f55ec2144e65a0722aa2407c3f9101e3da47328f911d8e3dec7ba4ec7807618b40328415050219fc21488e111d6238c426895510d23b1a7bdc03b1cca18b4032841505020fe47f38f5b0d023dec4b288950caa195c390871f0e3620a4372895d126210a447088eb109a21a421f964d012140e644f8f7b91d22632407c62d00ca105414096ad101e206412383f9047a00e481c8e6d20ee2aa47bd8899113e226c7e6884d10ce21447f38951087e023c32a84b120b6145c08d86e3097219fc830895509aa1c4c39085c120ce15a427a5039931a00e4abd4fed91422aa27f3c40508123f5634d80d5061d3f2e37586549ef718b403282810d022aa444c889f113621344aa88671d8f21444a8843f0e421c7c38d80910caa195c363964d10522e3e498895c86ef3a3cb568405080e10245c785dd0bf6177c2f086230c2a187c30d82b305720aec02e801f004201d418783771d8e3dec85190ff20a23e5c8828fed082a18b414080390d022aa444c884d12aa10fc390851728de439a7bdc405080e0ddc204830f1ef640d47b290491f96413420a862d04f600e43408aa9113221344aa843f0e2a40e27bdd0bb1ef60e047c54f7b882a1c5c140840508120c3c3168f7b109a255484689511fce124c33f848d1fa93dee4af865507023e4422d86e91ef542363168415211942ee1c08f6ea11b21344aa89510d121a04249848d21753b1e7638e8907023a6a756c68112a92e3e2308b8f08c63aec22d8ead1032201c2178055281a39fc74a870f0dde421e0928b94a0770d547ecc34d1a413ce669883491b493cce00c842e97232de45aa834b17292e3e74796ad1032091c203840908b612bc5c7842f002a005c15c85e709192e3e74796ad048e206422d84af08c22e3c28b8083101e101411e8407081252142178015002e0064019805900aa0ae4a0685e70bd2189c187837728de5abc2b58f330172105c5c880652d7a3ce495590cd21863dec7ec903b0296004c30186890e42225a5c8d087211a048c5c684d917212e3e0418e8f2d5a101440c8247080e1024a42842f002a006402c805508c2116c15c84af281a17a41bb96af171e14a4b5d56bf8fd21d3ab5ec123092a2e2ab5dc819100e1024201870f2d722d545c98b9528222de41a59008971f2e3cb5cc1210246) (ReplayFast.packedGroup 6 0x204c2d585af030a009c010815b0922179ca2a81c105e95d4ea1e972d1e995caeb958f8eab4f1eec87e81e72b4d5d462d485ab0b255cae01f8c29287a3d34b7d90fd0c125d3c7f280b72e56079c0738871113e2aa416b81c11d7d5cae01f96fb21fa1824ba78fe5016e1a04b95886b10e621c49c78973113e0bfc3548aa9068e407aba7c5ab0b5e035434d8490ae5700fca1e8f4d2df643f4846974f20ea5d4475f81232e555d460e08c28ae9f10642d485ab2ea213fc282974f21dd5d4605b8681007e1824a2488e111d64e3c45082ff15520d1480f574b8e520dd2a1ed43d2df643f2a1ed74b287a5cf483a543d807a052c20c8507287a5122ba7d1032e9b1fa42cc574b83e243bc0f385a90b561652ba4c7bb0b315d1e28d85190932125ca2f4c5198a2313a61bc5ab0b5e30dc26c8c3298a312d462857458f76164aba1c3db1fc930a662685ad0b5630a461284d921be51e427c970b0e4e5d068258f4d0706440ab9fc2171e0d5cf62d585af0916122400b85df085d5cee25a8c2cae7316a42d78c41186612d462141038202040c4255737863a3e3ab9ac5ad0b565c12b99c05903052f2e5e59733189e15fc62a57338ae615e462d56e982b65ba2b98c237047e3d3410c831d2e614ede2d585af2826122424596fb1e0e19f42f3801f21fa50a484d84150c0e4edca24559b820a566ab98c3851f1d5ca618f8f8e989b16a42d697292e6237fc87785ad0b5615bc6fe4c4b8b5216b42d78c35189612d462657318b5216acb97c59307ea1652b96c5ab0b5208542ca572b88b64342b94c5ad1be15c9eb8b85bca87b50f40bb5725902e20143875723a9c241d2b90c48921715c7ea4f85b6ae3b144428391032e12437ab8dc86f10c55c6641784bb28665c5ea8686f8ae2b02ac09d551daa3a2362b89c03502424f4c04a571186520a7ab87c5ad0b561c4c38a8efd02ba13f2b86c61d28495bf6b7e8f06ae1716b42d59706a8a3056ca2857098e4e51e2b83c15d09ed5c16210941aae071874a9256fdadfa0c7c76b82d51dc55c0610a8596adfb5bf4300842911d6228418f8aa91dad5bfe77994bf1db55bf6023831f1dad5bee2d585af2df31a3c24456f78b5216ac3f585928f9f20943e75587904e1e74ac356f58cfe3d4e3038f52ade70a1414182ee97a713242574bcb97962f4c5e656f1ab861952b77c16128dd5bb61708fcaaa7308bca9c56ad80de0a7a890c0b92d594476890838107064472890d121071644bab75c4eb001a10fa9e0d3c12d9522ce34480b708fe240c459887311420bfc071834515515ba61f48374adcb135c2b696e4adcf1ebc2b156e58ac65b8e2a08df2adc31a3c24656df8bce0ad2b6ec69b091d5b6e2fe938d2b322aa2b6cc2e124a55b5e05c80e2816b10640a980b510955b462c981db0b395b3e2c9859d2d9b076c2b556cb8dd21aa2b5fc3db06e9590605c867f08f958b6316806508795816340945aab6b18bcb1653858c5a195a7cbc7792c813e4605c867f270a11f2460c03f00724442453c29f06b223044534ee586f23b9279fc4050806085479f4f858aa2520a7b2c46905d93c966898ecd1e493d6e12995b49e4b0e141bc8f249e5305547944f3f8fd20fda794c72109d93c4e30c87569a273b347b28ed306c6101420483171eb63d7c1948d1d06c60c5c7ad8f5f0652101c204835d1a253c360d88bd49d9b3ca479f8ecd1da63da420284070812100c1b7960506e2009c78985ef0e520c3c7cb8f5b2d7e0fdc10b83231e1a3e143e28f90ad7f3e5c7b48f130f763c361918f910d023c344b886ac9e1b23a49d74ecdad923b3418e8f0c9d9b5acc1c4831d1d99441618e8ee8a177228c14f4f3f9e523cfc30586051ed23ba419090769e7f3ca4b5f86072d923e5c786832122093ca61ad8f290c1e183485d4f299e525acc1c28f3eacdb006401380f69ea710ac9d986a89e7f3e7479f96c91ea6141478f804706c60af4b3656c9880a101c7cf56bf86b642eab59c405080e58121abc32906ad3ca61ad8405080e581485d838b1e51268634089a0ad5b150423f55a38c5a019432a808f097210f29e6d3cd0d514e3631686e90ca94e1e0738579273d4da6a35865492672244499964ca19b1bbc32a50b58d0219fc7f08fe72169002624a8009270e4e3273fce7f007600d47744e7f9d3e010473f50978c5a19527b7cf6f12e141f607395a3273d3dbe438908c97471c3c09f86ef024a2e8a74dd38708f93a3e45888711f753a261a6835517d50dde393946e86c73a3c203840906ee0d8c9ca82e705d23dbc84b907d1d36011c01d8e889d37101c204863d0572008400a939505d20b9c74d8f97080e4dbc7b28e89080a091c11a8185042204e49b48b7306ba2da274dc407081218f415c802100ba00549ca82bb05d2183c1bc90cd1d363fcc0c282112d663b9283ed0971ede101c204939505ce3da483e936f205d425e84b838506f2433479256a38c265a8a84bc40708124e5417390971e255a8e3c887272d7d425e1bd90cd1ec93dbe2038409272a0aec17482e72d5a425cb51860b070e3dbc7448f13007606c428896af2d8f505c2155097880e10249ca82e7212e5a8e1c38f68a13b02dc05c8fcd1fce416a84bc407081218f415c801f00ba00549ca82bb05d20b9c84b909d0a160e1c7c2509d8c16427481a811b2d460e1c9b4cf5f0242)))) (q (q (ReplayFast.packedGroup 6 0x379c6558e089aeb09242d485ad046e16bc6ff8de51c0232ae25a90cb08d204e426a45d1985202e44068d750c02010471185d1085223ac43980e715cb16a42d5857715c91746b8485d11956438a711c4ff2dc935d6b84880d0b5216ac83585412dca381c2bd857d1c160fd464f4d438082039c43996d2995b543437b4cab8b5216ac6f98df50ae21f9c6fd4c29ae1242bc859905f09fe16a42d58df31bea15c42b98dfb07ea326a597d70901b2092411b823f0b563d1c79b82191e8615046148cad09fe3cb4b438e8708b63cf409d8123165d30a679b8f472e123d0c2a0880d2dca16a42d58ae58afa381a447c2d51e451746020842b11c223ac47288ed10e625b42e847e58c4e50a484a471d8e5218c60ad83748ba302e433f847f01724e1a2d9cfbb2b9610b221bc5ab0b5e504a0e8c5ab0b5e379a07dd71b011d02ee05d90751a8603eca708f4c835b1fa42c940fb817641d46a18c292d0e06c475f40bb9a865c2486f85a90b5602ecb8e84ff1e9a43bc3f49700817703ecb9180ba81f7181c307972921f902f63f387568177350cb8490df185206a421588eb114202ec0a2814b02aa3d34825872906ea060c028804b00ae3c1c75f8f8f2eb20a34ba140bbaeae10ac4708ae51aea426c6a1970921be16a42d580bb017a150c2a590ef21725d149db40bd98522b9412d8d432e12437c73c859f017a150424a849921a216e423489471d7e06b442d40bd9852096c48e884d1a865c2486f84191cf2167c85c974f1fca09fc08180bd09d617443898721087e412c07d871d00da223a07dc5ad0ada15c42b98e3b19560fb41ba815b2e6102f620c84e12ec902ee21588e115ca35d484d8c291a8616b4472896d11da2134475970921be10642d585af1c322b640c8851901763d340d88ebf08d2434405e884b087a02cc2e7863101f6122c85c40fb83a230a412d8d432e12437c20c8e790b3e15242a08e4321de2244a1e87fd21fa20bc41286a4817b350cb8490df0b5e16b470c851909c230a40c88ad904b6106473c859f00d210dc4aa867d017a22441168953127a03ec2a0867f21de539c87e88250fca388a07dc7a51cf2167c85c854f2e9e16cc7f2868512b902f62d585af017902ee6a1970921be16bc2d68e1909c230a40c88ad9085623845728d752136096c20c8e790b3e16ac0b480bb00d2019421b81b512aa220c33e885b017b152cb9040bb82d230a42d785ad1c32064456c842b11c22b946ba825b1a865c2486f84191cf2167c42581d101f606d4441885b017a02ec88190b881f716bc2d68e191852096c2118d431cf2201411b80832eb211bc81a84b301f653bc41993f91b655d4e0378637087935d66a185ad1852091440985af297e115c2288fbd07463afc86882cb0362018c81a8f4d096e4dbcba98d7495cb350c2d485ad18525c2486f8419048a204c2d585af1c7a38dc70e8ae509c61384bb2909b297e0e8c1d58d76aecb16ac2d784350866212c4aa80b308ea19f424890b8aec716b42d584f728f20084bb0c5e928515d7609d974182462e2ab9bc8fd2c812e762d685ab0b5e2e7426c8b9eae47011c7c78041063a3c1a881d74f1fc9390e05e806908fa1764009488d925a22326a1cc2903522014409879528f930a66a190b92e8219fc61490751c8643bcb9b90df0a8213fcb9f972322061c54276800f000a11fcbadc8f908595c8eb9b90df1c865c8ab9fc67f1242215447e88e708fe000c21656bf82b65afab9bce4321de5d0461490750b5a16ac210941b20965c2c7a680450a1a052421688eb110205dc0f8837f2e6e3c1ab8ac0772851569e9d2847e9c8716a42d585952e7e16ac2d485950b265d0461490750c0e350c85c867f0d3e02e402095a69853350c85c97410cfe1a7c2d485ab2eb6440c3028e43189a3c1c61480b908be164c2ca8ebf006a569a626c5a90b56085c2ca4c29902e5d0434f88050e0e4344bae90df189a5d8426c8d43217209242d482370b5e30a470e8e45092a12e484d9763174d30a640b97410d3e201438390d12eba437c626976109b2350c85c8c29049208dcb8a8495096a12dc84d8ba92ec7113c09d5715849208dc2d78e1f09765c545cd57619a8642e42d585af0896116c84d90d12ebf12546f34e43aeba437cbad91032e821a7c6a190b9101a20142d590ef0fda14042a087c51c855d762d585ad09ee51e42f08f32aeb7187c614804f29c2521abacc2bb05ae538c7c757418b5a16acbac90df0842506cb8597092e815d6687e97592dee43babacd7592206350c85c85410a025d5abacd0fd287a5c8e8778d4321721504bab850309fe5c8c7a657578b5637caba9c39120955d460918495173d5cae06c8237047e16ac0b481f1043215042818caca87b1f94ba8501f8c3653a272cc7bb2e01392e40696e49a87350c86f8d478b5a16ac2d7848b0912009c2f784fc9a8716ac2d78d4328263c1a6a1d74f1852313440d88170492091440288130b5616bca1e8f4d2df643f4b95975321de5d5cbac83ef203e4e243848d430f8a440c31094e30eae17a42f787290382124417a801f28a9350e6a184d91baa39641a58d469a87371c725834b1a855d66614974f287a3d34b95975700ae2034402823f030a056c1f1946707ed5d5e614943d1e9a5becba9972b101a20143f683f52eab0924ba788172712538c02b881b048a) (ReplayFast.packedGroup 6 0x9242d482370b5616bc3f2800f2e16004422d844b08c604ec03490c721223ad424a812317362e842b78b9e80d317443f2800f0022116c034850121ae036412482370896118c853813b1d96040624a8123173901a62e887e5001e392c008c0bb218201a43c1801080d32014409879480234304b8590af0a02036412485a90b5a08dc2d7845b0a7a391c85581c102763882007c7e50ba202ec40688052e16004420986010082003c03490af218213fc38a842b11c204044aa827b04fe3de47eb83150fda42fc3e28ad2820316b42d7862f0c5a3ec4a5f908480d3010405d860108265c2c2d6859f0b5e02e40a98e7321d20404285899500d2238447588e3109a228c476886910e6214423f847d03de15140e8814f212252fc7db862f00c656d414f96590cae19543b086c9031e1e04711414f8c5a019424b814f087d0746170901282a7010427f912111f210aa080c0bb0c025c2c8748eb50a16115c215909111c223b40a9847c801f1f942e88011008202ec300970b0b5216ac2d785cf0bae003c85790e9017219fc34186870a16438c21588e712ea040475a8457212211a486384951bce37a42b8936c82a7125423490c682035c2c08081212025053e32b80910efa1e045c7964c8203142c03480410c0210ac475887303de238c4288e730b3e03840f5831f1f060b6c3e090350efa1e04030945e80d30104300842b11d621cc2a1400f8bae173c3f285d10022010405d86010b5a167c2d784ff08562384475891d10e618a473890c100d23aac08084ed001e00340a7815303a21b2c24f8fb1297e14640f7851b0a870474071451babea126a0f7c04103de047c0704519896611ba24fc8e111460b3c10fcec12b69040673880410c0213fc21588e310a22384451884d0b9e16b42cf85af0f4a150c080962d210a52fc7d88063059e56d414f96590cae40d432a87610d92063c3c0811d023e517a080ce7109fe167c72186cb0a861e94020860109fe10ac473897511d621cc470891d109a175c2b887490efa1e044ac895d128e2434080849f0a32146c71d4101843e040447f85be8a33243411685b5093501a62e88629218239c43f28011008202ec30084ff0856239c4ba88e1123a21342ec85d70b9e104c2cf8c530f4a150c22b908500d21b2c71d84e30a32146c0818e430ae21d243c0895d08d208b42da90aa9c8716a46fa4e3b8bae173cb7548ff808215cc47f406988ae42140e080831ce216a42cf85af087210f428d806908d242ac6f48c230b6a579c0da4c538082180427f842b11d621cc470891d0b5616bc276800f028a379c0e0804b0b5216ac23490ab02fa381c0f388ff896e0382314c7e50ba2004402080bb0c0213fc21588e1123a23b42eb85cf017219fc344854108f613b4006862922123fc418a8f9b11fe3b2c22b8469214e125486b48ff91c62144475886900820b6c3e083c301211f0630082db0cad1ef625b80ff2af118a62e887e5002213fc02080bb0c0210ac2a088e310a2173c40288130b5618a432b87bd0f2a16ac1df8c528f7b14ec72046298f0602ea008d70b0176417c840906b0bfe1c542a085010c521f044ad80110cfe1a243de907b1fa20c547b640118a82105c89088ff10b2215444a801109d9256e2d685af0c5e18b4492cfab297e41623e0d05f0b5616bc22b846920b25d7c83247bd9cd602ec3be8781007e140438a85ff1d460b6c3de8fed12491ef6341859f0d0e2574498894f0a8202e42d485ab0b5e139c276800d0326054c290843108de12cc3de85bf2e8e38b23dec1ef023e03ec0704629a1025c2c83580bb1cd6167c71d8f6d04f618a433f868920f60c647e846298a02150438a85ff082e448447f885912ea215444a874909ce13b4314862b0c5a1ef43e0819312b538ee05c85ff0a02150438a84171cd6167c72184e709da00440c98e3b224223fc42c8975112a1d24314862b0c5a1ef43e0895a9c87248447e847f1c7719fc18f907a9c47151c2a2945e9c1316b42d78fc5297e429a6bad70b21b51f962e887e4985316a42d790350caa2af608d86e309a92ade17090188fcb1f940208035007e41bc75c8f890c46013a3f2d0f72e16436c38a80bb0bfe42cc05c8ab71852407c83785050b5a16ac2d78df11be6378c21584e308e61f944704ab7ae16436c05c841721ee02ec40b88050b5a16ac8798ab721961c1c3748e091c0213646fb4ab7ae16436c2ff85ad0b56116c234906f1d7214144c68df11be62adc55e88e0985309ec13f8f89062a3f7a597c5ad0b5e18bc31688b39f7252fc84a45d181762cbca708c290ba222cc8374abd89c6212c55e909500ca32ae2348eb8957b16b42d794bf1f72114c0318eb88fcb23b420b87e508f922ce02080bb0c025c2486d80b9082e16b42d585af116637c46f98de3156e10ac27084e308e623843f2c84b12aa017421a87e49167010405d86012e12436c05c8817100a16a42d688b321e632ac2a484d909be37fc55e8d750e1238026bac67f1cea105c2d4859f0b5e1b8c374882f0dd6432c2db84d5128e253408d897b27065b5a655c67f0c0211fc4cbc8ed1ee922ceb8490db0e6a036434f8cab132e22cc18f8f88932f16a42d6854909b237fc70288250f8e265c4a7949d296e32741f78da691670c647ef88b3203132aeb8490db049216a411b85ab0b5e1aec6ba84d91c0e)) (q (ReplayFast.packedGroup 6 0x6a40e0864d0cae5cf44af8ef70cfe2552073c5af0b5a52fc77986831e1602ec40b880510263b8c16f87090dd6039c17294e30f2a3c443c18d0a81cf3b8c375862d0bfa5c2c77e84191d060194b76895f109a10fc26d80e706223b7226dd70b1dfa16ac27084db1c7d1a0eb7e901f1dd9039e13f85fd1d59004600780bb101a20142d685af063e004407387bb0fda538c188831d05760fac76e8f0b1dc61c7434085fd0dd63b9c353896912d6228c42886831db652fc1728ef31d0618b4b7646838c5e0ca41c8829c8c9b3c2c7768e831de617f401d946c8c530c449c440e7863e003c05d8817100a1c24073831d1e01039e07386290dd60c7478546298b5216aca2740e7863a3b8a008c00f063a3b42007c00f2df6003c05d878101ce18a4ba78f1d0bfa5cf47968041002118a6073800f2e9e3c743c08f470c523d5447f864c8c5302ec3c080e7001e5d3c78e86831e2e3d1c314864dae7a3cb2314c6210d02053c2fe804115a64e2c38987bb0ead039e3c08683001e18a405d974f1eba19347c480e72e7a3db2073c681016e17f4209804111fe3e6cb858f8309fe512445688e111d623941e7891d10e625b438e80e70d5a3d9c2bc8f288c9b5d3c7ae973d0f823db2314c0bb0f02003cb9e86292e165d3c3268687114e1f047ee48a7ae9e1c540f587c11fe11a1eb85906b0e2a07ac840464dae1617f4ba785a90b5616bc3268fd112b641ac13f80b70d02106434393c110d625a483284690b26165475187bb03ce00d43538abd01bd19362fe974f00821f04326877b28fa06a40e084291d2623ac3c182e310d23fc4b5780910c421d547e9805d2ec11f0602085fd002310a434080b700820042326c5fd0c9a07ac7f8475dab865182326d70b1fba104c2d485ab0a0a512447389751cb21d22314d73d017617f4ba7864d0c523f7c7e884132e163f7427f944911ce238c4ba88510f821c543ae47c1ae9e02ec7f88b2f29c60aeca30475d8f8a1d22314c27f2e7a02ec2fe974f2e161d7459787c120d6106434389690c523ff23e0c0bb2e7a5c2c3ae8b2f0d0217f42098041114e2b4c38987c121d213fc39088ad20a60f3c31847c18c421f043ab4b2fae9e02ec40d88170492091440985ab0b5e189c317862d1c1218843e087570bde1ca4248801f28523eb49c4945495a70104209868104fe176c4aa93bf10de23847dd85812891229e13f8057017616ac2d78b2f21ee18843e087570e2617bc2ed849110de009c7dd81e703091d76340827f0bfa1d7420988ff165e436c282871529f251223aec68104fe17f4835895b114e41ba326d73d017617f4ba7877b2e161d743268fd120d6256c837908104fe1a04453c4190f8a1c549df464dae9e11c432687831fe11d763e087528c9b010456988a70d0202dc02085fd0b52167c2d585af2716193421487c30f7e1d7447088eb11ca4e3c439896d2c0a0bfc7dd908d2d961aa41fe85790afe03f43728e2d2b06567a453c8a721ed2b4e020970b11fe436c38a864c91ff104c28589a127665122453c6810ef617f49c5864d0f761c4ca21464d8d0209fc2fe841308522384472895512da19343544781801e02ec3c086012e7a41ea3e0c3f52eaa06023c0c0bb001e3d446a390e32e9e3fac3e085ab0b5e122433e973d20f601047ba827f0f011f9619488a68f8316b42d7862f0c5a07ba3d2c02702f91e0620c938f12aa516c3908715079e413c38e91088d9723ac439908c8d0f1a049c789552c0a1c8438a83cf20661c748404683801e5bec007974f051603641924629a0f63f443408fae8baf056c0be45d1807e24ea2dac6232909127e2d685ab093d150e24a97528a3b364c1a68d1a8a33401c06c82490b5a08dc2d590ab027e049424f40118b5216ac47588e510e61462007c0112e5a003a28cc96d01ce1ab40f3974889bf012ca3f8182893f2ea45d884d9175d11f630193ca843f180c55441efa14252fc7e041eb842a16a42d5974c83a318bc31680e19eb252fc7b94011801e3cdc00880e11e7a125479e80d90176205c1248805046e16bc5d18f2281c3074479680410176180421488e512da23ac43980b90b5216ac2d785950b265bdc0f387bb1ea2038433f8abd0d49074622d81d0835b16a42d581ac83a33cf424a8f3d03a2118c74341d181b2092411b85af01065d72008cf310022112c7964011801e3cdc00885af0b5a3cc4a5f8f1b04fa105c05d814f0c02010421488e92dee3d4433f88950e2651e47a184df1e6e02ec02096f50dd63c8a008c0111e61054e214806991c2228c10f40118b5e16b4a5f8f1b04fa02e420b80bb029e16a42d597631e86164cb7b87e91ea23d542fe867f0e2a565a007c0bb0ba2003c7a38f3700223d547a38f2d01b208dc11f821900d23d547a38f2d0a165d5a034c14f0a1617fc020842b11ce25d4475887311c2213405c84171cc616b42cf85ab0a8215147a1842128363c9c140871700d21df43c089550d0611cc4ae893102a6147428f806d0879054e2d485ad0b5e389c2b98ca8829f16b42d7862f0c5a3c6ca5f8f3080d31c5c3a4857901cd004605d80111e86150422d8f3d01b2092411b85ab0b5e112c2318f311d0e04ecba84011883602e420b85ad0b56506c793947909ee0a042f485e1028a0084027942908b63a1c7988f3d006a1254032884f11de58b2007c5d101b2) (q (ReplayFast.packedGroup 6 0x16bc4ad968708b63a447da80372e7a3ec424a84771c3617f42a08fc12dee3ee223bc065082a040c2d685ab0b5e125456c8e191c3658b427088f711de004c23b895692b71df47db80e100be105408185af1f8a17fc38a845b1f6a5cf47d8849515b2118c748895b2c5a19f47ff495b806e017c032877d1f6e1c542ff843f01c2105408185ab0b5e2b64b168e1b11ee23bc0098957016611dc2488fb08efb16b42d5842128363e94b8483831f8910fe2d685ab029605247db97051f490406022804700223d62070c3850202192c3be843f01c23db42888f9a924b178414940e182d209142d688130b5624947d580e120d524960b482450b5a204c2d5851129263f14070c421283651e407083a10bd22e7221fc77d0202017cb84906b1f063edc30080450baa05a421f8eb48efb040402f85070a0614247b68fab210241bc2ea84f789ee17f4a1e907a89ef3a8c01b8169087f521ca3e82e303621deca36410180be10fc31185e128f2187c4928c4d08c6040221fc04f00be16b42d59485087e4d840808f3309ed04060808eb50a1206b47654101ae7a092411b83851dae3de47c1845b027604047bf443f8efa116c21f85031f063ad486382db00720194a06885f109a58b424a973d215d10fe22d81030b5216ac7c490db1d72432c30182db00ca07bc42f8869109a259cb16843f0caa136425a8e06924b249487b850921b52496287850321d11df620d85ad0b56506cb84877d0a1e3e6c1bf90528efb3e2487b8381208d1486b1684fd91ea227a0f7ceb903a300dcabd40e1900a16a42d68813290e1e5429e405f8a42038402f8601124a016c2fd842e80bf192c29080e10022074402f81ef09fa351c49244fd802205a459788050b5216b440985ab08b6422cb929487036214f462587952e122e8426c8c51186d07be29080e10b6a249420981d1165e2654471885100be14840708103063e07bcb76900280bf192c29080e10022074459797631742106402f8e090c4213f44ad801500b650a449285e9132a238c428877d0ea9256e29080e10c96004402f8e090c4213f4bb18ba1083207445978037085e24944ca88eb11c621a4428877d28fa06a41498755057617a45c7477d83a22cbc081877b05c6518227ed7631742141c569405faec62e84325852101c200442849763174216bc2d694bf03a22cbc02f82e11f41017e20e895b0c961484070801109fa0744597803718a6167c20c8ba30ef61df4a3e81a9089624944ca88e111d62474440886909d613b40bb81cd00bd2e8e0e88b2f0206195c4b288e9132a2b4e225892481c316b42d780e088fb00e430196ed12ce228423e41ef8b5a16bc0f745218c960e1400780e70a422b4a492c5ad0b5e2492290c05106f214845cfc211111b056c0c244fd8296052427e8ba10e6614823e0c03908f9074622b81d108d2422a0e8c45720061bbc40284b30c96205c3878fad111a07442f385ab0baa3dcc16a8b9f001e039c569970b03d61f045d09095210a150468182ab26de0de42904b9f88ae22347d685d5070a3dca27ec5ad0b5605140a584fd1741223622b888c92b716b42d587150e2e2e84a0d8520911b22347b983871c1122367d681d10bba0b94a9241d18c965c547d681d11ee6223400841d183a214843258385001e2e7c07341d1ae2a3eb403a824510260d6c1d082b705ca0de47b941038c4e18bc3168103165e5c546f3862f0c5a040c5978fad070a0744446c5d5071238222eac2e52cf514862d685af1745017e04a809104a2018402f888d0a41040e316862f048a16b440985af0c962ec470481030022039c0e883791bce52fc1d185d3a6de3e92081c08302d2521c0d8862d0c5e2ec470482e31c46256c01d8c530b92174c2ea85a90b5616bcb84947d17421dec283814b085631046198c3f11c223ac4718103110221a442881770122196c0e6857300c220bc9ce4e238c5a18bc2258bb11c12187c6f38385290a07426f3c62d0c5e192c007801101ce2b4c0e88379111e40da5d8c64b070e0e245d84d478a22141c70497091741314e2d685af1cde52fc7334bb1802207425d1d037297e3e925d0c5ad0b5e3edca5f9090973f223c5694b9d85ca51ea5c7d42900ba0242597c5ad0b5e3a9ca5f8e9095a716b42d796fe957b0144108817c83a316b42d781d0914f5c2c1bc9041111f056c108935e8bb7136c073800f0bb65aec29d821103011e0643488f68d0f14ec0c1837902b63b9a326c4ff2dc5176eb7e8eec89b75384073c011001e02ec7688f1701ce3d4430194c509b5053e30182d52199039e0078ed10b5616bc34380111e2e09ec3c0864d1eaa039c05d814f0c06105c44a88e9001e3b442ed8f3d08b63cb4352c0470851176e3c0814f1eaa039c20b85db12da1ba435287c5189a3d1a326c0bb00223c5c301864d0c3e136e26d8f2c8f8316ac2d780cb09211e0633f86811e6e5d3c78e464d80223c5c0078ed1017619349b08f2c8d0f504c79b464d8c06136e023842911d622844478aa880230c7400840e78b5a16ac38a87171e865c1479340118022003c76880bb048a201440980e707463b6c0f587951e22136c3c18ef303d63c44b858efd00ae19346bc83911dce1a0e0ad880e8c9b14142258eec89b710c405d80e71db60b34317827d0d063c2c2fe970b1dfa106440288130f2a3c443c1970f28fa) (ReplayFast.packedGroup 6 0xec7624edb83ca15aa762d6d5011d3b06a4f85be9d7f042c19c4eb59bbe1cf46ee4eb1845e08ec09c4ead89464ffa755d6f108513a9e33f969e9d4717042cb4e99850a4d8a045c03901153a4eb8496ee9d23105c7774e8dacd65782743d45d2cc50dae2fa836a9d073b347724e79807e5b6a739c2d32e2539c62fe96ec9cdf181c81c41658ae20592735c4b72cb522d636488b483ef09540fb4e67904a581a732c8312aa1398e12e9556976318e45d849f784aa27da3bec25f0ef9396601f8aa89c971804a694e43808210aa720c607273d38fe20096b09c77097caad4e238aee543a70fc283299116ee2d085ba8d4b183c3524e1b908a4fe25d1c1a31745382616795b497a71b4c5e948c1808e23026f3c2532b25351e12a958e932b104c4ca414384fe050a4b0c40312c1340e2d59376820304047de4cb1845e08ec09f4c538c022632628c2d105be44da626cce5096e33a2625c0b70d020bfa621c551091d203e02b880e987f4e640c24c37809607040c14c338c7218ec40e40c9819203149c4449d8b7a583424e420d804e006409b820d01ed30a611c823104313066349849097631a2c30885f897470aa41d14ba185ba0b8cb234b9f84ca04241254b9d8c5e0a7a5c7cb8f06fe0e2c9854b8fa4560e049024b2f965e0e041bf921c965f480c1c5930696372c6c987838b24112c6e1c0837f246d0b06175951281170b049e9808a95b31cc41ba4ad38b5e043412549f9850a107432387aa93ef15cca73495b93ee27e42fc492192822482453cbd102e232c2447c88f02ea05b460c488f978a05c4647487f89b215dc91648658dae17e23bec34d01fa12ecb1794328d0f03fc25c86c70939176e0698557091d174e401880b0fd914662d595f289ef2104a3344db8d8e5c6224fd379038911f612a81f488ef097c25b965083df12546f540e186a604b2004c64b03de0384004907b0bb603840f78477070a3db221fc7290ea100260f780e108ee3db40049065020611a4751847d1ff900260f7847701c23db421f805f0b5616bc325849f001e3bb4b6d80092826417a24fc1ef08ee03847b6805f087e010cb6d40e189b6116c24f861f2d0e11dc21f970901c20e147bf40e181c2017c124823726c204ec27b84952e7a205c40285a90c963bdc8578123174e12d4387851889ef040c2d485af2c5a38745cd884d024612ec4af8ed70c06195226dc64b09b5138629d8754893f192c26d97092d0e3ad430f842f00aa3a0c0d6973d1d725cac7554477ae1209242d482370b5e192c008816901c211dcb43845b290e5c94a3e84e109ee3ad47588e9902821bbc24f8e1f096e391227bc64b03620042270c249046e310cb9c93fd0282403460c8355163511de325801101c210fc0f797090202017c835814b0baa3a8c01b81b12af6219443f8177063a3bb40f884f720dd10fe0f78101087e11dc2ea8ea305c23ff223bc2bb288910fe0f782d905c63db4b438e8c83df10fc325847703de229c447868703de11dc270843f0c02040c0708045029610ac47588e3110221441c286570ba61df2343c5a90b5a003c0738ed700960704343853c914f1804325803b114e003c7328ed6914f00ec02f860101c25b1cabd488f8c963a0c7468385001d07be23b84e1087e017c30081010206192c00885d501c201140a5842b11d6238c440886910a255ec32b8e830ef650fc0f781f10efb0f0c0bb447782020b7c171847705b2138421f86010c963b5c007803d01c2052c21588eb1102174c1df81768ba716a42d581e72e9a3b5c0f88f8889c310fcb848efd0c96003c01e805f0c02038421588eb10d2040427082d905c63e0c2ea8eb489c300f4abd8eb5070a17547c1443f80be10fc27080450c02038421588e310a25c2408081030ba61df475a85d508d23e0c0a790c68efb180421588e310a223ac43488e1109a040c03282e12b4630a486345d3ae12404a270c64b0022039cb8588a71f0510fe325843f09c2174c07385db1f2a0de4447904e8ba7138421f877d12b6174c7ca495b81c213844ad8ad3287a3e22569c5ab2d4e5b8c7bc495b887e138416c877d8646180402280e1085623ac4508aa91f29174e16a902489c310fc02f86010202192c00880e1008a10ac475886900a618842ea829306420aecabd8ec4887f040421f82d905c60b7c27045419c3e391425b8ba889c33d8c23bc5d51d3110fe02f86010206192c21f801101c2011421588eb11c621a44288655271a1bac806957b08d23a6221fc05f087e18040818477084a23ac471886910a2195c9c683c31efe11a4746803b2d5d11de300966e887f192c07084ff01ce014421f81eb06f22e7c823443f83d63e22080c64b020200440738f59087e0e1c7e2443f848a204c1d183790ba504061c48fc5087e1c4c080877b0eaa18841c28f58820311dc7d5860101c2017c569843f0c96040421588e310a21df47db85ad0b565a3c2a08e3909c239022a0c24510260e8c1d4853b17f910fe07084771f56192c08086010856238448e843f0efa3edc27688eb110216a42d58ad302ee079c2a0895b0b2e3ee2569c0e100be11dc7d5864b0202180421588e310a206a4a3e877b077e5a3a4adc0e108ee3eac32581010c0210ac470891d087e1df47db84ed07123f142a087e91f71150607085a90ae637d223bc77d1f6e10fc070805f0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x57d606895928c7320441d0948705dd03a607486390dfe5592adfd61b1c2d18e631c956501d118e6074868b09961b8431c8641063e0bc2a89c02f06e903a6a89944f01d2200c77695beabe70c7417b55ef8c7e111aaf3c34b1a6d555eaab95ad9b5e55e61e18c14aa27513c4018eed01d2555ca898daea2f756b4abc9592a2f345e437786eb22f545e68bc86ed2315544e1e19512abc3183c7bd5059821a12aa453d059114d572e2ce8568ab87072c7d555bfaaae3ec2a28d6e928a156f63168e70aaaf0ef4aab55b580ca568e01c93d683df1bb40f7559f80fa521aacbc26104aa096c5e255938d2a0c3aac7c5771ba1560e37596f4aa93005c1479548aaf709940798138aaf3009c1ba4ef384623bcaaadc10903460202aabc3bb18ba307c1a58bf2aa27544c60a5059a0b205d46224c478e861cf46235551985a544e1a58becaa1f2e8c1b5539d84624e72a7fc16d2bd153be19283e9061d534e60d824f1925529e1488624a7570a1c1418324a70f384c1a58d4b096a34f24cfcdad1b5612d46d140e9902203a407880ed2756404c9c388031032205c40594d318661b842f9826b08ce050412081092caa53bcaac8367133e529aa77c0e904d6534c23381410212521ca6dc31d05d9534e07480f304d62044a6d938b29a5536e0cd9559038a056c9af54d3838a0bd4a43802126bd4eaea69944f1032202c40b881127560bdaa69c0e90642513a9c5c199271503a609e846701d20bda9c3c5eb270d521e40c880b102e200ca4340e984d643f4aaf810d020e04241208eb11006519c4058283051e0c440749485038a1b842f880312b0a056ca64c3e307ed52b6349848c81d3557c08690fd278209ac0748755063e042409e880b100620443f68467290a0bd48ce82b8a71752149c554ab8e52510aa4fc819102e031e06380c5049531366268b3ea92711bc2988446a90f51dc15c4fc184aa3f02a42c6390c820bd2a3dc75f26c551e60e1824aa89f134caa64edb845e56f254ec15d02f90776017802d03ba528a539c421083e2a7476d8a72a8930a1c1448a9b1f4229baa1ed36d14a94e36118938ca873332cb324ee5821a02b47725429a7860e820fac79d0af207340fa4fab8afe3eac0fb541b850e0a14144962aa82f20942bd87cea8270a1414182eca81b19dc17b53d984be12dc2df53d588da04f29e5c67721754f062f485ef0dc107d60fa888b911651929dbc1cb10b54ec61d0839f03460ad29cec24102814e36120813ea6ef202c408836926ee0e9286bc58121ad4e2e15c82f4a70f17c43705383839650e29bbc23907c543460e690d12c4d4db61428289073d4d8eb38879f264f26443e5526f8c7219ea933c5812bd1496e05682f6a4af00e49ea87c090cb1b6c43252438afa05bc2dc94db036948d613a93fca4530a94040522780a205fa904c28908421ccc2fc5203abde0a8c4be51e1850e0a1475f4c5185ba31428eec1db043146760cd9559038a44860ad880ea23b095459551038e8e05d428950fd89a602ac09e50ef8e861cf467e50e38e86385a86fc56b0472149a86bc7cb21a3222c0fa50cd8e7a1d1c6a050c788e25982860d5bf2cc942fe85f926d057a4a6285fc2d5059248fa85dc4cf0e1542e62c7953ca15f34cc25b8d2ea15720ac2df50a7804e008408c50a1842a2e3a84dc70b08d20bda848c16d04ae3f04845c12108f922160d383a488fb05b46a3857f129625244429409036a088c23e4c4d8b6231323e7d5bf0f9d4206415873d2101404e0559012a10b065428f50818afe53fc6a34caf82da05c4657507ba45604948cb5075a95616f2835c2a305dd419612d8257168d3eaea0594e696372c6c7d5906524f52e3e5c7927123be0e0c92c4f7980ca5a4c3c0808e8437086c7bc506587060e2c92d505f900620443ca5059835205b4453505384ca2b4a0fcd40903f1412e82582e105aa44ca427c861109d413e2b4856303be51ba825d26d05a645e2820c82f0b7d40e641785b69f572c6c8f04b2f965e3eaa81bc58b0ad140d629794bea067011c215502580ca3bbe7779096a027043426594caa01b1104370500782c6092a801d38f28b5127e2f285e3093d3ffe01c87c100ca4f527fec1a707453fb60b68fc087e70fcc3a94feba17622627f2c6372d593dd60b18f749fbb00fc846969b1551086e145911d22520dfc8b241fba76211fa0fcc1f9043607ea7ebc04315513f4e0ba94ac9fa326443e44fc18afe351ca0581fa80f752fc03d83389f7b0eb45b34fb985be0b149204b6f96de0f0c1d68b1296df2dbc1d58b209f6f3edc1e183ad18013ede6c083ab18b92d065a48b411f6b12d45a34fb1983a0f0c6ee4faf80fa0ada7d6c2dd058a44aa7d5d26723ba0e0c92b4fa183ca0f8a7c7c07f05693dfea0b80949ef3447489d4db79b6e12dc6eb4f7587ba0dd27b9c6eb264d3d8e7b98f6290ff05b443f4f738dde1bb491a4f63a4521bac9134f598ec2063ca2f4f4da33a04848994f3d84b616fa79bd24323aa3cce1c1923c9e634e0414f48f5915223d49ec4f239e621bb47914f31a4f21bbc9374f238dd649b2785d1d302424632783c0b309193bf610a81809def4e640be40e981d23bce12081389ddf51ac0474eed84e24fe2772c4cb02813b8e15195449dbb21c4b6b40e98bbe177440c8eb102722b4c08586e081cb03a400180e49d8b) (ReplayFast.packedGroup 6 0x11c41d688cb27f230141f2822f0462304c1d0835b27864fac2b58c5493df03a458c48978786225c0fb86d31c2e570c8488ca4912f0f0c44b49eba7863e5a44bc25b10061fcc0748811166a2dbc9fc83e504625774a7f47f381d25bac3f996bb01d25bac9c587f381d207dc36996eb05761b04acb8bf31056303ca3983bd182e2f145f589ef13d603fc25b857f0e7a42044438d47093a252c4a389491312503c482898309361f2c3cc83ad0fe619fc31685fd112e3a4442e833318af01bc1504c0f83ee1b4c07496eb07862fceacb8bf318f6364c1dd963b21163fb25f3cddb069235320fbc0e903ee0fbcb2341f781d2200c4088be72cca4fe420783e507e2093411883a106b6598c6a293d318ae20ac0fb9701024a2f3c607888718bd35166a283c32c4632ca6a2c3c31a8a05b4b778da128723982b77c34d105e12ec68f88871aa5598eb3193d3161a2c545918c570e7a1e7c2bf9602acc7598c1e18b34acc70f0ca7fcb771776598ca7f566581d2591eb958b108df7160437d4d19964e2caa5a8cb5116e12f9e0748b6f1a320f0c1d68be69a334f4c1d58d191b0150e6b3295e89baf50e4ac64b4f9bae2d3ab13c36f0042589aa39cbf50692308269dc58d2a792a9660d9473163927464e88a4d06922a9268ac82d2c8d307e07f80fd1a7529466b183491a2918e660f8bb485d30ba431c8a5106465bba9c5c3c3183d266634f8998a137066c0dd938a8c7303a4401909b28ce18e4b7f572b87862d82b87c3c916f134feb608d3f1b85426e31c973921365c3c2078e0cae1f103cb87509b81d218e4b95909aae7b5b8c1a48d509a7f0d2469f5739ae4a03a431c840f17255cc6127962096af2df45d4834b16ad42ae34586bea1372d8484d840f1a89426e2078bb48c7318e4174909a9ad30eb46b44d8f92b259c43ce8d8e9d6b097c8554d2f896e34bc1a48da2977311447cb4a5185d257ca445cbb9171118e6528863901b203a4401973107de4fe41f283f1049a222c75a57318c7203a4b95c3c316215ca635e85f8ae4b03a4b75572385ee0bbc03a94869fb33f646d6563593061f1a6ebd63506aa375a31cc63901d2200ca339721ae362e5a608c2f705de027415c4a5185d202bcaf949d994a2276231cc0e90c722c849e98bf30da6570c5e883f118c12f461f78bd1104a221c1f28c108c735c5431c83ef2e355c760b887470a2518e6174863921370c74191909aaddf11a438555c3896e37b231cd71d2e2a096c2d882e901b2200c40883ab27f2570c18e83e507e208c45d196ef0c715c76b8d971483f307e44a4571badee36ba63dcc97069231eab8ac0e9172d5c4e200834912b2359c3b38dceadef0d2469b4d939aa60d246f042e98cee364c40182e9081e519c07496f718ae0f0c6a2570f869a34cab7bcd9310060ba41f883e528ce0fbc06c96f711170f0c0fbc82b2e022f3c6078c5f039615fc3cf888b03ed5c061a684bb177e2fa44438bf4adef364c40182e927f208c412683f107ca103ca3383ef01b203a440893d30756570c1d096ef86b65bbc6d08e6119665994a7f56ef869a12ec63d8fed1aa5570e7db8d19869a34626c9c67710060ba49fc824d07e20f94207946707de03640748d931d6a0f0c62b4eb590560f0c5868b232b862c526c9d3d3176e2ed459a8b771776598c4178fed0dda2662174c64b01d2204433b89c316c25bdc1d683c3077a2c4405796351746364c1748b5c9b272d841de89c307862c4440883ad287a58d40cd96ef2dca0364415825f2e022d9c2988bb30ebe16fc4a58949131250243c283891d6a07cc0e583eb1b255c061e18b110a622ecc25d834d04be20ac1de875f0b7e252c4c487850e86348ab7fc53716b9589e08c9626adfb59b491356f781d219dcb7ad6f116c12ebe2988baeade30ef45bc56ef81de5614a3a4b2786962c9aa4fc46d05d90ba64088ba326da55140cd955904de0ba4a4f81c500a2056cac28184addb059c27d56ebadd62e1c1e18b16add70eec1de8b20add336a426c8da6ada70d241d38d18ac6b5b4c6b24fbdac6a3ef45c35635877a58d2b72cc9518eb0d3463a56e39bbe0d346964b67897636b25a7cb67169e2db2b69c34d1a21229e4538bd1188a3184608825106ba499a5d6c82509392ab639e874317592946556834914a15b2e11785c6ad8f166c2e34e5b93a60d2c4e04dd78692345a5a7c34b169d37361ae96529a8b352c1a68e5a9a4b34d41a48dac97732d8c1a58bb897672ecc5d7cbaf16b12d766928b5c97672ecc1a683491b9934966eb83552d952ece69283551a892d765ae8bb2975f2dfc1a58baead77306ca39c34917dd307e6a583491bb12fce60f834917e5375e6eb83491a912d86b5d8b611bba0d246a74b6196c251cab5dd6bb176d2f9e600834d17cd4f4e62e8bf3069a2c82744d3d301212c46b638e89162e0d2c58856cb869a349a5b5c75f16d55b1e60e8b1f06922fc262bcbef18ae0d3458e4b5d96ba0d2c5c156bb96c22e1ab58c01b005203daa89c8112a1e0e84a8994a2ad5b4fe411883a2ad4b0054b52569bacda0dd2b32ce5b1cc215fc6595663976a2eec2bf8b3481d302b407450df9016204486f565b8cda1ae438556479042376a860c57f218158be1ae857f29fd58ae30c86beac4f206440b815f200d581e17283a28fe7565c5e28c210e7a15fc3c287f32c05)) (q (ReplayFast.packedGroup 6 0x2044aac93ab03361b3caa48ba30c72544c013974b0fda15b41ba86d32a8a4f0c29883f506b60a54a33882b077a2d444a5894712922314a048d2f120a503c415825f0e2602cc36084350e82097c07f86c1093a232c9f580b310162044735847100da2584648406d882a232c9f583fd04be1684ab3957d03960374aef885b07aa1e9c036827f2b8d1d0664693831b6510d66438d8d14da346c5388d892ace03f419996612ada0be4a23843508660c944588e910516215c3a08173071918e62f1863891871ff40fa88879006519cb8d47fd83ea200ca3380e92e2a304cb8a81f503b2071c1fa880328ce03a43fe8b711656072c7e98b7c8ffb0ef4b8a4639a7561784148917b06490e661cc83ad03ea0ef440194671ab90e6660581d9038e035c369880303ea519c07486392b862e9412f96d31b2a34ac6b3835d11861ff46e78767032a38fc4638399052a19dc5e447fd900607d4a338d671a56365407480d70da62e944ec82e9275606743fe94a31b8a29cc4a385b90afa221a539c6c11022232c482956d0862149c278960b1ba5230e0e5888787ea325a3fec6d1052219b460841d987d6071e06b86cf05d24eac40181f528ce03a4360881117de303c0e39549181a0a2c14881d92a8a5564b03951305ce0d6c9e194ab0e1614c4259888714a234545f3873d1e160ef43bf8d911b960ff43cf85a512b21ff446188d1071a594c0b4947519252946369880b0d82168412f882b077a36c439e8f0b0efe16fc4a389052ce2346c6c484012cc2363c521c47112c3078c2b548878c72221c12f8961069236543cf8dc50af61d1cb01496184be347c3cf8d41219a25820ecc1f51006519c60780e91486076431c4a4383ea200ca3381c7181e097c52183bd14a21cf41d68d551ac21e7c4b04a519006519c6b44a4384be07d4401946701ae1b4c07495c3110e2094b698d951b8a1e7c2bd87472bfa1f2a0e3cc0f01ae1b4c40181f528ce0ba40748811079e071caac8a5113b214c44e8847790161b042d0882b077a2a645498a731562290c3af879d08ee1004a784a5186d24eac5f941d9875a29420e3c1c703ea076440194670a3b0eb46ae41d9877a071e6078bef01ae1b4c40181f528ce03a431c95c3110e2e94aff825f038e5b4c0ec84d707d231ec2bf8d47129624a48818dc483b31b044088527086237142bd8bac838f303c06b86d32bfe03a440181f528ce221c31c95c310165b4c6958dcf1ace10040ca81c703b24f8c1f183110cee5c8a0eccc0f01d2200c0fa94670c72221c06b86d32b865b4c6e795ff1a5610046b38195038e0fa440181f528ce34ac0748639110e20942d086d32b86202c3608c7b0a3a351c23889470ad6585cb8941c784be16840e381d9112231ec4a98d4698270ef45c14c0f83ea200ca33971501d25bc2606c32507ee098c1ee4c0b81d207d440194671f792fce1ed8c0b29452fbe0fa80d70cee426a5e4c0af05e9147631c95c30c7231ec4438ba52bfe583c6a340d783ea14dc074880303ea519c5b08bc901ae2fcc1fa80e903ea200ca338b611792035c5ae83bd2dca14740e58fd317dd302e148832497e7200ca338b5d04be2f2c1de851d0f3e27bc5f7d6c11b850f7640c88170d2a0c3cafa80cd0495035e1f483eb01d2200c0fa946716c22f245e5873d16ba270c17493ab10220ef4b72857f17d655140cd955906d22e8c155836707b60c941ee828f052252acb03803110ca500406b8233233a462409091d097d707d4401946701d22f465b083ad169d2f2eb9e83552dc52f26074880303ea519cb7a4baf81d2200c0fa946703ee2d745b0879f077a2ebc4c894650af62df25d7c80328ce07dc41585a10d8259c43af8bae96eb34645994b5184be34bc2de49ef8e7625862bd960283ef2d445ba41f583ea0fbc0fb48a7869234ca0fac1f507e207de07481f70fe727bc58c41f783ee0f0cb8d41f781d25c3c5cb41f583ee1b4c17480e90fe607d44b093cb099e27bcb1e827507ca0c7c5e487530302229c6238b8f179604948db837f233d229e4538c0293df2fb41a48c1492c327bc0fac7f303ee25840fa4bcb83021d4c83d4bc986de009cb1341f581d207d45e1cb2d19160d2463b41f583ee2f2c37f86fd17922fbc5e18bd1049e1fcc36886cf1016200c0b681f507ee0c6418f83cf2e4651245398bea97972f2c3f94bc98fe62f240fb4befae4a1fcc0fb834917924f2c37e86ff07ee0c6418f9723148e292c36886cf1016200c5f5c5f906d20f8c11781e52d8d2f465e183c91b612f2e9e581f69793133cb2d4bc3ae365c925d2cba51a7a0d246dc48879b262eea3f9c1f70da603a43f988871786316458e8bcd18722fbc60f82510b4e10041f28c5b179a202c40186c1102230340e5879f17922ffc9fc95df045e08c44c883a128ca4f0c2b6856717952f263cf88210ec20d744cd88cd2ca52f0e44388978786383a443c7f303ee1b4c44b89ef17d62f4444384b71845221e41288030da6202c3608811110e2f2439e93d91cd6252423883ad13064fe45e083e5045e08c45e183a10f3e4f0c3e5856b1795221e412880310161b044088d47128e241439e88872cba2fcc07f849b08e20eb49fc83e5045e08c46058bf707424f0c2b54bf387ca30225e8c1f70da6570c5e84beb93de200c0fb86d310161b044088c61187620ac9ec8e6b128e) (q (ReplayFast.packedGroup 6 0x13a2a69c8ed127d530e22694c2a98f12f4377902aa98742949f5c0650875441e2d385a10d4a3e6693c84be9acf40ac6b38f990c1e169c2d086a51e1e238c48984bf06a63dea7f7c4c5122a2272787c5a70b424faa6b3d4c31e1e40ac2d385a106260c847f791070d021bb430386a91ace12f2a61d02b024a01042d385a1097e246c489887311c650c48838315211a3fba0e7c127205502fe9c780bf0602073c42554c18cfe11faa52c035011d4f5e01c80f702364f5aa48c8a10f8101a6317806300d151e62bf8e3aa8e754942ee954098b709fc62d504d8c324132a32c74b0e9a2192a2bc4070ede20729b2c6b32ac5495636a900ca4030354b6e51db8cd219742fc4b0ba6ca0ae2577caef07160e049004aefa3b60e0c92a4aad955a2eaa576caed15de1d0c5854aed8e8e1cf457654398d5e043c246472b8e5e1cac40e52738a16141493953f59bf61cf46fc410f821e4e229f8c4cf0e1d4fae352927909794f4e90b837f26094e2e127825116314a66410879f2b1a332c3e55279922a239293ac7250e462072920c6210ead48a63ce85750f8d47ce412857b0e8e1e7cb0085b6a3730414a83519f8d9a0a5c4c9519d8ed61da42fc517b8daa1aecace51638d6a5ca28a6c83d29861da43a587948def1b1c25c86f6a2930a8cae9913d862a0bba69fc25d01fe20c436384b928ad32fe139884727f1025641780948ff320a425d8095129625344c4897b0f0a1fe437c409584be12ec2df4093812a00040494b49966e32fc5a4834919bd2d5e69f8b569b1f363c16c82cd247533ee8778cfa966f44f41aa834b166d44f665c834d1679075e0bd8179081252f412581d72b09343eb358031297a01d419f4cfb99f61d1c6874ce199c22d2c1aa8d0a86830a141a0513784ba1bd2895c09d2451449612e840ca24715d426c93569db3169c20086cd1db20cc2886c19b0389440e39384f4a17f4b24974850d23e9346668c92cd25fa14448fc50b98a1a4b2a84dc5750e76525a845d2f3259e141c8fd5081a59a4bc428391f8a0f7202c3ff8708a073197c33587aaa06f19a432e87aa8cdb198433687aa8013002405d500d8cea3ff641e870e9fdb0b4c7564eef80ca1bac2fe82e11ddd3f6641782552e4d377e41788251bbd32462be856f19213f466808d090af231ba5f9c57d17e53e3e16282df253108762b7821c974b183c5d24a71842629c23d3c69f0f4d34564158d149eff1ebc81b4f0b8d9a55b2756c6091cb1374e3d790b89b9f1de47fe4db98c8e3e3a6cac6931d59364e2d397468a37169c28d4d8fa5160afc9274d8d86a20d2c65d4afd97ce363457e8dae9b1b0f1c1e58c149acf244c4b54d4584e6171a365c6cb08512bf61e28c2e95eb11b43854aeb95ea2bf426c8aea9a831a4c2444cd3a17e334a647cdc1191e15cc6df4d3d868634d2697c07516a1347e2c1894192822392549c5092371290e54991e28c7f290c31f9490981f303c6754d199a3247fc28591f09a33143c28692d299a7492c97582c3250d32b6269813c992f244c4b586aa991b0f1c62c4c87839a072c6694c7b905e32b481c4c61821604e262fc6410565316e34494f702850f5641783d498ab4534166913c988f445c166910c98772f6c66c83b11989304e8a482e305964a72608d15b05b64942607cce9096a339237ad52d2a2e1bd2606d4c12dc1302e28584ff23052fce2b78c6c97df01bca634beba6f252925f3cbdb19da0f2466c4bcd85ae44fa5d8cbaf176244dc166912a97630b6415f9146975f0b8c16582d724812e96303860124f12dd630186090c1e4cd25a8c64105692ac638a871722c52a6654c9123224a14148944a99953214442839182953345bc28491689527141c93a4a738dd2456a538c051153929b68ac82d92259294647088ed08fd290e52194908c9b47cc8fc91f10c9a47da521c5090a224b2a045c0630115276636b93f120b1270e4c6803b1efd258639996ec918f1a0405b95a501c51e9e303941e83eb07d43d348c3879230aa443c8312a3a54c23fec5731be51e9eacb94d28e8348b428292108deb20c437b463fa7ea47da31cd039093b543437a4477905e54421eaccad0b710da61308367906654ba174d5172a5907de1188241027507d6acb825904a62f32074c10b2b55035e0ef95ca80db07d429b806d0d161a7c40181f528ce0ba4074881101ae1b4436986fd0d761ae40fb849d2ab24db41ad920906ce147423b89d11a2a2f9c60f94a30e520da4a87873d07aa049409380af22350f5639e83bd1b6a36443cf83d51fa111de0fa806d01ae1bf424e851d06ce2044369819b0d721a2c3689559241214c49b681f70d76200ca3382e91a5e10fc23b9513015e294228ec28f014a0bda23bc3cf06d211dc2fc449d83ea0d9c401946707330ef428e436783ea221c0fbc06d01ae1bfc37e86d30da207d440880af18162e8c17b81d98b6a524a06bc80303ea519c0748b6101ae0ef47ec40d783ea035c074880328ce2d845ae81f7175e222c1fa8b7503963f4c5ab41c78c7e403206bc0e9100607d4a3389c300da1a2c40c881710222facaa2819b2ab22e8c1b4936d05560d9c2fc8bb10dc20a4417b80a500620784088947880db035c9e580d705d2200c0fa9467038e0e640ec87fd118601b421ac3bd1b550f5640586c1119624149f5849b14863742036c8031016) (ReplayFast.packedGroup 6 0x41b42d385a30b4a168409490690e2a1404273891f122612f43778ffa825304a40a7422b89fa544a0a7c5a1216e14a46fa41298bc241b409490790c3a3dac2878f2b2d1a415c3169513109a257c0a78ffa8253169c2d086e90b0612f48348911122e21344a195131cf6415c287968d1e5501760e785fb00ba08ac0948f99008a3c3c285842511c23ddc48e952c9e1f17842fd90f11e8a3c3c4888913109a238ca89842521261414b4690d89f3304a42fd950508523dde47088e3109a244ca898f0f21e2438484f850b0a4642da787c5a70b421ba425e41298c3a17ec3e688e1109a544c09447cd8d4a10942858f86825318740948f711e1e1bbc80041298bf618747bb81290f9a49cc8568f808f9b011c78795050dde4042094c5fb0c3a17842d385a10f9a148c4c688e3122612fc09390b71f32142c09450b78b4a37c27bbc5fb0b4e168402095050852238c48984bf0246049480887cd8a46169422b8df10a163ada115c05d039e17842fd85a70b4208ac3e680412a0a10a447088e3109a23b44899513051a12f437491070c3a3e047b890b71eed441e870909f217a42de2a8852309e91f360e785fb0f9a1414856d52d10aa3aa647384248f9b073c02e822b0f9a17842ef85fb0b4e168c754861d1f025a147bb8f991ee2544c7f1c8f1109a23f4470847b000610a27ccc5a52d1a148c78a85111be13aa60e7805d04561f342b685a70b4a16847cc95131d5214449d788e3122612f437490e1213e148c6f84f998bbe17ec2d385a30b4223c4426891511fa238425e84290dd2000c23d952e9d5317842d385a11d5212f437490e11e9e5a3484f4ea98bc2177c2fd85a70b46244448988ed11c6314c214800308f6531c75490ad2d1a420a754c5df2d0a423c22b8eb28f9b17842fd85a70b423b5430e8f090dd212f44888913109a238ca8993af084a1414a52422b80ba192c0e7828b0c4a3aa42b691071e1e1bbc094c5fb008e10a447588a10d3e1fdc110822b0fe216942d086bd0f8204a443b89830f9a38442948e049d5317ec02395050bc210a488388e1024a23b41469005071640447c28f20851b169c2d1950c80bb073c2f0805d051a184430b90b711c23f8c4768f991d863a2c23c8047085a3aa4759855129060e2c7424f9991c6244c47088ed0bbe17ec2d385a1007654147cc8479097e048c1c38ed51f025a147bb54c79e6a5a147a054a59df63b3cb468ef0a16f17ec4c68ec31d16011ca184fe391ce250c7f18ec31d6e42962858e7a9fc7238442685e10bf6169c2d2803b2a0a3f8c285851121b23d14b4693eb21253f8e47389430bf63e6473d9511024e405a7ccd517220e049c811428d8bf63af414690ed0a165444093901c851b17ec01d950521ba17840db94831e96144414641b78b4e168c2a890b7131a2384476847908f643ec05c80c31e0a0c6c7f1405d839e17ec0db869f00ba18940268f990a2214147a590dd03825a227ccc5a70b4210944718913097a1bb480e428d8b4616942d08e350a5238f202ec1b70bc217ec2d385a51f32017403b90a5084a2384473884d11da24744a1843b08f254b473d908f2106424c7c2828ca14b3e6403b805d0c2e06dc2d385a50a16144428290a511c2213421d94c7294a423a852c6a528623e1c78a8f81008207045388ed49f333e64146804b038219c4058428d836e185c2d385a1051a3c549d788e3122612f43768f609cf7168c2d090a4851b06dc78786ed07163c820dbcf990bf6545c02395050d4a238447588ed1142213473d861121c254740db838b1e9d06de73e85e50bc6169c2d1859f0096057401880b308f642f406580d301aa033c7848fe9036e0a3415d80b0aa3b169c2d2805d00ee10ec84f4e7baa2e1a94470884d0b4e16941c58f4b1cf6017403b843b213139ee2fd80472a0a43740ae804b1cf61a94473894311c223b42f285e30b4e168c2cf85a12a3a00c487680b308f642dc06980cf0a1616140db81e7153954762f285e30bc2169c2d1804b02ba520c0188551016611ec85b55058a0a5412a8bd51721f618747c64f9982363e6402e80770b4e16942d09107097e2444426843b298f426430b8f709f33046c2f085a70b4a1684aa485110a0a3e6488384bf1222244c42688e328620004a63843b0c2e3dc478a968d1f013e6608d85fb0b4e1684a8e8f990851552608d85fb2a21541621595052a5954be8788f09217a5a14870552d8b46169438a84e6aa3b011ca6395178c22185c7c955118b4e168425f92790849531e02280410bca178c2cf8e7b1e0a3d2c099812f27325582569c7151cda17942f185a30b4a13bc0a2814b1e560144109803101ee05fc0cc81bf15a524860928ffa8b07168c2d287150a02160c49084e68b07168c2d087c50a02160aa61c0cb006141fe3768ffa885b168c2d285050e2a41fc21654a587163cbc880c15d186d42963e28582a0ff54142734ec9909a10ea6b3c1232949073e6b381ce88f3169c2d1867f08f1073e0e794c72201359e0e7910112222134a8990a51ace112c83f41cfaa223b242d385a1298623c448a81cf097d530ea888ec91ace41fc2d385a5298554466b3907f2a2211948805511aa2224444268d6720fe544c22790a4aa27169c2d2969caa23531c2369100a98f16842d394c6aa1b02e423d5507808a141c21394ffaa0a53de2d185a50296)))) (q (q (ReplayFast.packedGroup 6 0x3ada212c5a70b4237a42d18e07158e160c29184f309e237d421281290a1601447a245838b4215566fa85050a164362261c439001a107c02e81cf096641b42618eeb0aaa41a4191858320f115562d385a11bd2168c7038ac70a4613cc2788df5084a04a448b44c3839e00342d085a31c0e41b426190790f8a38443d787ed106e41fc70644c38b4e16846f481cf063e0c647b58ffb2a123f3c306803f024a34cc8468fdd10da0d1c48984c2887316942d08dff09660034af885a50a6a14dc6d38e030792309a0d0c5a50b42169c29a8e2682531444287906c811b0434257400d8342000c02e81cf096624542a88775011a00343398677025216942d08e371c7233d429b83cb187904a62a887750ce616942d081290e86394a094c58b0f9902362d385a50b42389c29a858b1c3238a439d8e2a801b12cc0e7805d000624542a8877508da118456985a70b4a00348348eb3211e182c01d806520ce10ea006c4b3039e000c48a855115a658e402e877508da11842aa81a10b46167c2d2871517a610e447b88f310d22154a9684ef0a0a1424002800d028a39b47508f2b0252023404781a91882198c61985c30a79310615d846d1d4231041658fa8988319ec15a853b2d6d2f4e82b891b1d4910e62d385a5087210ec2e4800100ca5414750477595a6169c2d2909921ba1dd423190730c161414a82952d00022f4a3bad0dd15a642642d385a508de3af43ba80652a5a2f4eb5a843a95a7112c22b84551d7a41cc86e891b807624663059504922b06840e785a30b4a1684727814f0a6a1d0c72847cd8b4a37c43a38e048343073c0d085a30b4214a42978e3d097f1d0c72b41f7876e4ed46be41a18a521f340e7805d000612fc0d085510f4a14442828f4121ba246477d841f0b422b1c48a84b31236110423681f692371684a17846d1d65246610989118a6206023d2c5a11be9068629481a08ee3006c016817e898b005c3d241a1839e13143b881cf00ba000c2a889110eea12fc20f848503411dd6a74846121ba14247a541a1888214bc001805d039e169c2d185a5096641cc834905708da1c542848ea11e56019421d88f711e621a442a84ef02aa40c414489150a4e09040d084af00a249bc77582bb1acd07de0fb85268ee312fc02e81cf0a6214bc2628551083e16842208f9717a6090429387710eea17e458289fb076e2982488c5510a52244248ac63b0ee217e2488c52f0b4e168470e8e470a6211046208f97076e35da25fc4bf09061f3626281ce8ba320dc38644c58b4e16846f4858b0a56378c6f7873b1bd912fe29485a30b42381a25ece711ff5000e0e780030bfe246223dc055019603da0a7c5a30b4a38d2019c5a70b463f8a001c0030066053a212c865095212bc06581150061013e34785f88067073c2da94c5203e00cc2128ece8067112c02e804f0b6a169c2d080331d163dc40919513097e245447840338b6a407c02e804f085e00cc225847b0716073a23dc5a51d0a3c5479782db02463de2212c38b1da9053e001805d0b6a4d840278f9312363c240918ec28007073c2ff85a30b4a1744001814f0082265ca828429217a43844708425109a43c4a898551213e148c6fe414f8ba2000c0e785ff029e1414a82952d0076247c76188ef2a26115c84f414f9e1239f42ff859f21c21094878814f0a223d3c028821314e206a40e081bf03723b0c06382e301ee046c4e144258bfe15b42858f770849000e0e78003098a1a3c2d385a108f600ec02380410f9a0c8477086ef097a2444426951315a51f362ff85a70b423d8476a86ef097a244c47184250f9a1414b428f8088f7073c2ff85a70b4210a447088e3109a244ca8984bf097a1bbc1918ee12002048c22b8e96800717fc2d385a11c020c8418d80030852238447188ed1226120425e86ef1f91000e2d385a30b42000c023847b1ec223ec3778913097938062ff89970b4e168c7008429131a000c23d88fb15a63bd647795129c03169c2d088e3122612f43778ee0932f01044cb828c898b17fc1918ef50082131493c8428898b13148024ad39de2115c74045d18ba241e2262c5a70b421bbc09284c48ba30c8c7758ffb0ba20c7c7b544818b4e168c06186890901186e29484468c2b11e4a698e7a80bb01740e7861b0c2924860ad818292371694231844b1d86427c01c82db1ef1186e30d891b0dd21bbc811491b8c3617ec2d385a1097a244442695131232112c84f49198b4e168437484bd122624644b589650d521aac2e7873d0ca1185602e86150c3643ec259870b203a168437685a51c0214a470645d18b4e168437785d1024a3fba094c1271ff5017602e81290c3a3dac308907312360c8c775491b8b4e168449085d11ff504a6094805d039e169c2d0907912362b4c488907f09792b4e2ef88ed123a11e482e80cb2d0a4ffc24790690aae2b4a48dc05d12363baa490c89f1232248425f491b80ba073c2f085a70b423c3c25f891b10e63e4430b8f6b007e0e2c84683811e563f3cb5f90309f23017483c81cf0b42169c78784bf122223b423c905d123621cc48e884d0252177c2d185a520e61894a89905708ae3a84a168fcf01aa310c83487152a5a13bc2848145101e3caa787c05d1241325e3a38f90825301740e7812920e6184483c906d0f8a3fec2d385a10dda325c25e491780a23caa094c05d039e) (q (ReplayFast.packedGroup 6 0x4943768b94829342cc0a490f3089a425406084b3102e20142d790190e1a07ba0a4c0011f120c842269095018212542598249046e16bc780813f08ca5d0475c40c1a19605240604177864243ca0a4c0011f12119c008845b20de23cc283891321ed03068658cab2196116c8378467017618040008f890022011421488e10292104c0a580c121665d3c21b8fdf1e02040e13f80b7109503060a590cb08b641bc23380bb0c0200047c48011008a10a4471885111c2228c0a48103082639d42cf8177001209f41679659053e212c7628655035606bc07e80b901820d3444941778296238c42888e712ea23ac44088e1123a213422d906f00023e242338011008a052405d81030c0239d42d485ad21ee1c54495838302ee411c0d481af2e6a436c27684eb0a92152c29e84510ef642543288749087a208c6c9492b88ce02ec0008f890022052c475886908b641bc022816d156e024248bc3ab169d24567a3850721b5244eb8490da81f709f45f7400f82423bba000c0fb0176180c4898001001e432c3779018801f03ec48980bb001e245483785a90b5e117c26a8eb90236052c92b40fb922a1184837400f922a41bc007860308c202ea007c6e3122a41bc07d800101761174865800f1d7200e40a58aa9113e219c04781272031003e48a906f0dc603ec4958001801e245483784372166040c32a895f12ce21344508aa90f82000475c844f212a254424a845b219524563078f7b01f70b4480c400f9e0200fc007891301f63ae423590cb126e41bc3078915085623ac439891715a7038c84680b91fbe5d3c859493781f63ae400784651225245e0929018801f3c0407d8eb9122e41bc0079687071643da495c4650175003e232800e922f03ec75c8f01007e183c554889f11d2390c48ac8f321ee5c2486d850708da003a479c5110a0a35d47a348b3ab9a263207dcf01007e40641698121116642cc05c80e3029603ea459c5ab0b5e5d3c7ef8fdd0c125be4879414b8b5a16bc0318065116505260a5814911e5244e05d82d520311c5638b871511e7411cb9a90da8f9f20943e748ab9156482c282920691571444283930c90db02dc2e5c86d0b96172479882fe90db2aa443688990b9e4e3c17f48978c060b6c3e09599270921b67f58aa8908f2114384483f8afe0954b0147758aea267225fc5772bb5078e49b892a83bf528c38741a184aa548a001c5a70006077c2d184bf0b4a14a47124003834212fc00184b303c616443a941e38eea068425984bf2be2077c2d381e31072171c1378c231b460f246f641e3897e077c00187350fee169c11382210fe216940f141a1897e077c29581a08eeb12fc0ef80030e6a1fdc2d3822704421fc42d2858d0b16078e29485371c5632a470c81f7186906de0f181b689e70124a6144f18a5e1d5225fc1df090b169c2d08de8890757ac3e541df800612fc3c788970eaa12fc40184b30b4a16844798dff0eea148c257811503be12a4242848309e6000c3c78e0f1592225c2ee84f08eeb168447984b3000612fc40088030f1e16946ff85310ee91f363ee87528eeb21b429e41df897e077c423883f0a521f320efc4b3097e20fc2d185a10b4a393c4018801088214c40ef8774907f12fc45585a30b4a1684727883f1ca122ae29484bf0006168c2d0878f1cad225e25f88031002000c25987290e4e22ac489883f108e21b440085a30b4a39442d285a31b92225c1d995591af5244e2d088ab0b4612cc25f88011006000c39385a510da393a455c8f3097e12cc3ff880300061c9c4558567047612bc2d285a1088237fa479c4bf000620fc41c8752915712fc00187dd0f1e1d4a436c4410eeb003425744bf8eea000c3f484be8f9b14dc44b44bf896612fc3e685c704de21b244bc5a30b4a37241e48c4890db12ccaf885a51b4e0eec61348558fd257c23bac7750ef61d4c00147cd897e160a3dac59d2cad1ec6870850720f11dd62d287750b4212fc6ff4775897e169429a8e028df735b4331c3b7185513c62988ac7185617e4018861f0c2611bc05383cb19d112fe2d085290a6214bc222c897185510e6297875283ef1604af186fa83bf313c4b081f6809f107c30c804e839f19cc38741b783be00c20a7c2652841000e0e785a30b4a16840a784390006393c29784be80bb12a42558811001b09042934003801a000c0e784b3088a017456984a90956202c11d856a80bb111400684b3036e12a42228421029e01742d0858309e22b1c43241b78872000c0e784550896115c8398ebd0c16142c0db90ec8b0716942d08dfe8aab12a4255880b2bb1130e0f2956a888b053c0e784390b4a16842d38e270a5e1d0c7174439829e003402e84b3216e169c2d185a11c3a2b9c71e8ae9088210e486f84f110c9053e29a8529039e168c2d284451ca21d0c0a744458a5200340e785a50966130c41c84448987380c702873b1be111162c596cb1efd10e625488ab0a46111411d856b084b1ec43da85f8801b10e4294800c8253579c709400d801a000c0e785a1025243b421290730a1637d2212c00d000604a4876805d039e16846fa842f0a1e01647a5412988c2017420f84390b4200340e784b3098610942aa85a70b4237a42d18e07090a2b1c21c800d083e01740e7859f0966148c279855d09e237d443281290a1612bc7a28e771dfe08cc086942f29d6) (ReplayFast.packedGroup 6 0x4b47b9c1a5129a02527b4c6df083a107c08b84b09e8f1b4c2544f3183b657e278ad5b12aee566a787d74b2786058c0c34f018ede0e8411893fc9ddf17742f4865d01bd388e3ce8e2310421cec49a93268e5f1cbc27a4ee984c6477276ec581194130861e583c718413b4e3c788489caf395c6754bf397e63f4275cc81d0ab63a7a260d279098138a67148d21068a2de274fc72b09f539de73b8b3e834315f40d04e8f84aa15cc83a4e838afe0954a804e7f8d320f841874aef85a23ee222ccaef08b1288651d8a21069628a273ec68b0d1a207273bccd9069232ea73ac57b19dd39c651489b706922882497c5dd125d39b6307966e9caf1b8c6e18355167d394e3a39416974b2e941a98351162d39463938756995f20049fc4be386a22df25e7ccaf02ea2f3a58fcb1f17c503ae0ea8265049604fc075937a983b57dca568c1c9c570d441a78b949b872de47158cd899e733cc25b8d0496672ccc1a48c78983b1abc19d4c0198020eac6e14b1f963e0d3c60e4ba5961e2f641aa8be296eb2dd45d292630bfa498271cc74b0e9a17e271bce370dde3dca71bd3250dda4cd26eec4bb2c31370e1d38c1c890704942414ce199c2370c1a98351170d370e5db834f1bb92ea65d48cf9069e370a6b2c35306aa336a600cc0107763592692cd2517292e76020842885ff0ca43408b9d00160bfa713c4930d5d245e48b8b109c3320f40ef459981ae1662452c5ef1149263e4c78e271c3138d65538353138138ae1a98dac9c530d3c1a18b549c4f0d141a18b849c332d7c1a78d289c0b0434083848c9c071b540364e01900220443874dfd9b724dc4a8493b5297d37c6229870a9baf042c19f4dc9ac1a02526c9c2550ae616f26c6c4d3107a19cca6e490b906e533224dc75f032212e436380ff0936242c28f46f38f8e25e43794d7d83363eba442c779110935ee961837f23fd1d763ae8c5288b311649324d778aa225826bace8f2c09359e265808c917f09b488648af86161edc1f148a5860e4daa329d3892a8113960328419109a212c2729692853b0b24375862f0bfa310419488af114a214445f829d0ca60ecc1ab4d3d891e32dcb6f400f806a003a67ac327189532de9009509091532d606784a50915155e2ab82010b2932ae15b939500f24e22654c55109f527ae4f593b4989f177c2f7875698930b6c7ff4c418652312a61ec50b1c8530d62a8967e97df1bb46eb4bd38bc21afa5a7c35509721bd259bd399030606140dc94d4831f0ffc0c7889095cf30ac569d73b1845249ea738515124e252255bc827039a15e47ad49f38ee60e8a2a7c5bd2b6e153a4f8c38324a524ee4228eec926f317c9ca870e9257177448ac5e90ead127625d849d2865244e1a686c911e720bc04a84bb2e2d22061df886d878633b23a4d3f50e8e438a38ac9611f2d1a165478a8b0061172e4f989f1006116be1de83bb185d167e26c964c8a97204469783a28a9330541d58d5c89db3a0c76944eb89d6336469083471b5913ae6c68d3d19d511960f793aa88b30a2c57793d2886f181c300860b26b90d6630886bf0bce177c33d43418bd6178c33d429f8bda179433d41ef8be6179435f41af850e0d020bbc407033e401c0a1c76f0741037ea51870880cf037c7b480671d9a40ba06fd10500cf050c0338ff906c6036419280df058e0b2474f82c120e1037e0a18fcd00ce41dc7fc8177189622c443380d906c6037c74f8e7f00c6428a06fc1431f9a019c83b8ff902ee312c45788a506c63f9482a88bf08b241c437580df06b1050e0f78ff9062e3ba40a181211d3e10dc14f8409080a3f5482d806720ee19fc1b18ead0356226437588a320e23f940d74143828610de7fc8363057a07ba14fcff906c6101c201829f06860a5c6ae429f881210147ea905b00ce41dc18b8ee90cfe3fe40a1834d035607be1888f68835718249e68eac82870c5c7748409080a3f5482d806720ee0c447b48ead007e3b7444f40679ff20d8c18c8fcd02ee019c74f8063058e0c8c18f8ee91cfe21b47b440679ff2019c18c836306460c7c7748f69213a00fc0d5406786c60a54033831f05dd037e092845320c1019e03383231dd1019e7fc836320e20b2418c81771f9a019c82d8143115e4e3c18f88a511323da49c9893a80cf427406c8ff906c641c4164862f080a091c1fc8235080e102420184711fce3f340bb8cb7196a32e418f8f692d8a00fc49d886d1132227c44d806f00d6019c9c7887110a2415417f868503de046c09f80df0966128412981cb0a3632f20f7ccb9166e0ecc32941ab835601bc0d7c45920a906ae7e6836302ee0af42e5417786c60ca47e6414b84b2097458e41498d021ab2060cc9b1bf615fc6fa400180023e2418e80c1029202ec80c86ef102e2014259870f049208dc780813f210d052680c814908da3ae20a4c14b018205dc7808125029241bc02081ab11d621cc56941ab829241bc0bb8f01008200047c48617131a109c30590f72e12509448a414b849203042598177046e04fc7808125029241bc0008f89048a201440982bb05ce0bac1d193f91d72052c762860b21ee1e447de417780023e240bb80c120320524837860703561bb4472896d00023e2418993bb1fbd06ae0a4906f0c0e00047c4898d05823ae20a4c0c10966205c1248805046e052421b96fb1e0243cc80c813f0e1a))) (q (ReplayFast.packedGroup 6 0x29da2e1c41b083e108498f93470a0a4d2a26ec41f268a17049a5432b8836108497e92f10a0a4b3211cc53702fd08767e98ad083ef2b4442788210f3e17d42f1832b0e9e0ff420e8421043a07dc26e8abb158a1cec2d1857513de3e5c560875f22461dd449c893511a617042e189891322299c4ae87850f8e2b34360864b0d3e1c1a0fbc1f714190876427879f03ee0f3c56885f5005e087450c8a1115d21cec11c8fdf06ea3f8c65789de843b2b244168f3115a210742108abb158a08745608f9711a120b61958ad1083e10842c996cd101220b420f84210656164cb66802f13de3f2429e49ef95a223461d68a58905b00bc012802b003a10742108f970a4e29640ce83b70b9508e63cf826113dd07de0f385f50bc60cac3a78ad1005e106c00e8421047207dc2cd884f0f3e2b1455d882d2136388c0bf852d1581213e1958ad683ef0cac0fb879f15ad08e656b8581157507de427841d083e108462d82390eb62024408856b0ac608ec2b681f70962170465888d106562b4456b8abb156a2b34410873b0b4e27fc9b14c5b883e10843ff85c30ac508e6427832b07fa2b4420e841f084208e4afc856b0ada202c0fb8fe515ae2aec55a88210e76169c94c87cb05f2260ca948a4b0d9a316c4cd8f9720452346191870c83ef072c1958ad1005e0094015801d15ae2aec4e388210e7609440fb85370b9508e642781e70bea178c195874f15a200ac00e822f11a203dc11c85c715ae2aec4e385810e7611a44c34239883a108411c8527047a16ac68148d1883a108411c8527047a16ac4688d038ada156440e86c118b70cac5688ad715762b04410873b0b4a51ea468c22f2a2a213e195901d0f2e0cac416cad115922aec12a89ef15ad0cae19584211a0620b45064839909e0242416c32b1efe15b42c58ad115762b244158255293a2524a0493828b3f14a4560432b86562b143d4905507fa2b4455d84cf0b4600bc012802b003a2b3453385370a5224c42e5859f158112fe2638ab48657415441c832b2be2171c7ef826f15a200bc012802b003a416a195d0550b222b14568856d097e2aec5668a0d08662ad4ad78a4b0d9a04147d781d30f52168c1fe802f004a00ac00e841d084220b4129832b15823e5c2968a591eb2172a195c82d03a61ea42d183fd0ebe267449e88d311ba23444ae840d06560f6225fcabb20aa164450684bf1f5d299e414841d084227fc4ae8a318ebe1d847cc8ac0897f2b444149055158a074c3d48a3104a615b40178025005600744e38355224a316c46d816f11a6172c53384be9463102c371856d20aa2b140e987a915a200bc012802b003a09cc51880d91eb654c446d888911a652cc25f816f14ce172a7add43526cd28c620588290dc600bc012802b003a3d6c9b38351284e28c4054905b8792172a82acac515923ebc568841d08422aec10e8ac11f2e0ecc52c50478ade2aea817c4d92109408e3b08a58a03b107c210856b2da2158a80cd3912709401e20e841f0842487c911849524313f9620e841f1fc927de41589f6a00b20ec776500184ca03cc6304fff87de05f27d5c41f08422564b38879d1f552bce20e84210ebe1d845794af18b4a168c5784a5b883a108452d8f9715b53fe62618a869fdf1e743e54febac6a25227f3c5711589277e41f960304b6277a5a7c6c7169d3f9608684b09fbb0fec200841114993eae57d84c314fd3de619283e5061d363e418834b0df1316ead9912498af00bc012802b003a172a15ec2d3057a450211fc23f10392a3e3b7839e94cf162c29689d489df16942d184ee94870d24a464a3d8986166a50fc8251f552806303898c93ff1b243638a4b1ed22ad24f4c6070d524ecc4c649e5adaa02424adc63718ad22ae5778d8e8be3107420f8f4688b3097c25d83d48867107420f86d3099a12a2208cfdd1ef23ebc547827127fa287c20889ff08660eac5334433a40628f2208c01d005e287c0be84110786277a208caed0bea178c3a883e508220f0c4f444118bea00bc1f28375082227940e5824f02da482c1ae8a5d14d61e7c410858c882317d401783e506ea3da419385e3003a10742108f9724060a4c1e1841b08b2107459785f50bc617c420885eb083e108450089f5184a256c2c081751156290c2199299245e4884390860f18b53f8e1d68a04943f17d401783e506ea042c01285eb195e287c15b833f1613200c7764a1f8216519caaf8803062e54a250aca151612287a51ec3bf078628f22c5c58b1efd3f7e0178025005600743424fdd9ef23f46085957b08d2518a7e6c3192a15038612b808901c132be136819b195e0e827e4c19b2c253ee6408833a9f5f0fc45474af394c63e5c5794f999f2e29627c9c1cb2c5116de41585b69ef3271c54783ef1ef127961d689e49ef33de45474f918bea178c3ab4b09961215cc5804f89a57a4bf41c0924c9eff107c21096e69d071e7c7414f799ef21a7c7b48ab5141a0fc456b83e5081e29dc564879f096e3a0a7bccf69156a28347bc8acd09720f941f88a7715ae58642078ac89ef3103c42293d1159212cc1f28a7707e2586456b4a15942a15e42bf8afa942b28642b88a1495d33de42c0857f15d13de6508857b1431261e8e8918902424bf2483d53b120e261a2c6c1750e8e435a26ec58d1e61064e0c984dd0a3d0d0620d841d08de14ec1a04f7784be) (q (ReplayFast.packedGroup 6 0x4f9419c88110d82202c07c823b28360f8c2e387711a7614dc29a8ab314ea27145658a571586172c56785a707fa1ea40e9825710523d623b8c285005230722e3ca47050a00a460e8a472cd60a141438339046608ec40588030ee2171a0f1c1e313391dc652391e12cd60a14afb8287067203e4408941b0476202c2b68289050e0f8c5598a0b14ea271452b85a7039609443b88529157d1dc6144828707c629d41fe8ab90bee00b428b819528de22442b5893d133a2b0a2e3c5f7005a0a0c14285c70ad214dc294846708d213ec3b88bb105e228dc5198a3513c221fc50148838d3e4eaa427c6bb105b5ac49d547cb8ce650723cdc67905e51dd606c93aa8ac70a7c45540a183ca158a04bc01d04d61dd404b80a12ac256ea3bac01d027a532c0849560815300740548bea8ecf383c6f684b51c251c1e3c4878f103917d606595548be31bfc38292748bd718bc30182c30cad178e3078601249d170e97791f50716492a2c8c4c90b2116ee55891650e42460a2cfc03b2d3d164633986d31ff9162e264870e84a7095412982511705158e14482870f720f8a28fc25304a2270226ec98f169112fe2b585650f5e1672219cba91aca2f8c5a144219b8638ac72b441d974a2c7a20dc6110d7d1046305842a844711a412c421d8cea0bba0dac83d29990176b098562805f1d9c817402b8afa4e0a012c31305ed00760da805d005e0094015801d0a76172a0dac1b500ba593c20d41b580ba00942f581b504460eec20882b9043a096633c82f48447088c12c841b87763f7a12cc05d0bea00bc1ba8f00836b017411181a9290211b4234841b036a1dbc20e82591fbe21041f88f910f29096602e8535081609644dc89d1107a4034385879510161a7c35d8735203a2b5c7f387ce836b020c02e85350a5e0eac52f8a63137a29742d2819104b6088c52983fd077605c42088fdf036a29041f7888301fa4edc502441b8352017411185f5005e106c00e842107763f7c42093f907e208c41ba81831f22050c31f83ab14b9107e07f84b729f64f6220ec05d0bea00bc1518375151d0d0615f8bcc84470eec111432b869246e2134c76f074508e641294e684470f947ef421d87560efc512405d80ba06a45688239083a108429e8f97076e29620fbc03b13c9017611c8ad1005e0094015801d15762b241a085cb208e14c456082690ebe07dc4e3825f0b76252c496805d0a3e2834111821c83ef0cac02ec1f714ee0fb402e432b804a0074017802b0b9602ac08d8ad10a622b043af826904722b241a090471056108420f81f714ee130c20d841d141a16544fb933f265645fc4a58065134a262430586010f0908e6294805d04721644134832b156a14dc5068abb005e0094015801d0b9605fc0b790068657017411c83410b2228340e682691582162c5788ad1005e0094015801d083a107c7b490590956292c4e380f90802094429b85cb032224ca11cc23904d309a455d423980ba07dc53b823907da283211cc5c115760d042bb81e7005e0094015801d084214dc2e5817f02de48b202ecad700ba2aec2ba834080bb12fc2fa85e30e9e08e455d8ad10e760cac2cf84dd00ba10cc24b88210b4e107421087cb132228c44ac459fa1ea170486a4433883a4d0c2e0933c86572aec568873b10420cac02e85a703ee107c2108a7f1fba2bcc2618afb0f3a1f2c4c88fab0d9a29341de841086570cac21984bf8f3a0d02219cad1065608e455d857b0b6e20ac576960087cf1e6c3cc895686572bb42d88abb0bea178c3a781f715a2107420f8421150e130c580856f075a0ef45358fdf1f2e2bdc1f384d90b2e4d5a02ecabb15a220b402e8ac915ae0cac1a0c1f7083e108453b84c315890cae5688239157615ec2db8949130620ac7f7405d897e107420f84210656017455a432b95762b444168abb047217d42f1874f08424d34134c77513a908e655d82690b862b4441682690e0e17d42f1874f04720d04210832b26ad0d060fb841f084228545748ff8865712cc38382690b3e17d42f1874f086612540fb8ad1005e106c00e841f084213fca4b817f065629ec26188d08657107420d8421292e070420f8f690be212a41a0806d065508e62fa85e30e9e00bc20d801d0842213c49884ff0472525a498c02f003a10849ab850d047248ba427c02f003a108428585050a2208e49164433883a1084219850b0a0a4cfa219c41d084224e2134c7070b3e12cc2fa85e30e9e107420f84210866213c49882690b8e200c2548ab5092a24e69a084ff268524c6564843315ae213c798859f096617d42f1874f15a2107420f84210af64d0c9ab849511a217c482c805d15d612ec4e348d191a2136456e44338eea10ca468ca5b15b60edc29889f48867167c2fa85e30e9e2b4420e842115ae164c562873b0f3a10cc26c8ac11f2e14b452c83b718ad10ce00184b315a2107420f84212682439424a8ab50866017429b8acd1582315c53389312c991c1e0fb841f08421c1c568882d096617d42f1874f0836107420f8421263a4cb456284d9156a017456045c383ee107c2108a3d14ed167e2fa85e30e9e2b4420d841f0b3e20b4990459f83ee107c21087070bea178c3a78421083e213c9a485c3158a13642cf45c38bea178c3a7841f109e10849a484ff0b26170a427cad1105b1cec56b477583ee107c21087078986) (ReplayFast.packedGroup 6 0x874b338a1b07862772449c89307e2291eb0c8ad4912706bc44283490b962b2c4279619155d22162e58acb05f600a400d89b5139e214c4428beb13b522161e787bb07ed214e1f8961913b5172e1f785cb15960bec42989cf10ef0da44e0485390a621dc1b483f5160d21de1fa8aae90a706bc43b8ac70b4220944428a9107ae29543668852910b20940f381af2a4e4fbc73188db11aa15c443d890d281e237c5598035035e5984acd80c3274a59da43bc1af10ee2a8456f88270b4e1b3489288db11aa21eca0788df148e020c51c888507d229f2442c283050a59c43b08b050cea0bc243bc3691515172e0d783ef0b960d245454853835e10041448285110a220c54b8aab0ebe53c475a45cb93820e9c4dd8883077a275a17dc5cb159501ae0e582510b4e06bc07e840104f204ac449887510ee503c46589052812566c8dc96532cc2546c0f982fb00d60d7c2bc817310a623f4b3b45cb8b9600a400d8beb175130765e68e71068627025f5c6bb17c703dc9d54ba98b962ea25e6c1af064e0d147384ba98bee17943ab82890506255c2678b8e8b970fd42e58acb099e0a2414190a12b152e961fa8464817b186405e4b4f8c261d5a5a4c82f2a652c7e14a94770c7a0022581c11500611e6e3cf879a8a9f073412a854e960312ec12f94fc95f712e47da4af98b02384257bd05f0e112bce9ff84c291eb1e742b88959128e08e232dc0592d11196647a895a8b931ca4310974b06e20064151829283c7196c2e48658805f078c017401d803a3862075c01d01d52bc600e8e3895db00748b14aeb803a3bba574c01d2bf5229600e88a489e700742794425803a109206fc01d01bd06de00e81b683bf00740ef4ae1803a343a0eac01d03a919b600e866c95bb007481b4adb803a453256bc01d2339075e00e81d695a30074ab74acd803a5192564c01d20712b1600e91da958700749b24ac1803a2faa432c01d10c92afe00e8e8c95770074b2a4ab5803a3a1a558c01d2b092a9e00e945c950f0074ab049a3803a268a540c01d294529fe00e8e9894f70074a154a77803a4e9a535c01d27b91eae00e87aa94cf00749bd4a63803a4de23acc01d0eb100c600e80308bf300742fc410f8d5e32dc6a0810e94bf0e0494749f193e2491252ec283050a22aa52dc3eb07ea281a52cc28905060a141c58f3292670a24142893314a91f2e41e87ca94a7181c4d24a4d87520efc4f1480b90161c3a11fc23d047d275612a89d4943f095450f4a4b904e4492015c255005528863648d8e927324e45104069859601a2523c345233d2906089912a938f17dc4e3436b8bee0daa51ec60b187928d642293d0829709840a54a3185ca51ca512c8331bbd28660018f3a942f000c8054a158006418a509c0031d5d284600190ce941b000c8644a05800640f24ffc0031fb527f60018f7c93ef000c77c49f58006434a4f7c003215127b600190c493cb000c84449df803a0c9c0d794bc93b3095483a49d5904a43024e8c24f248511f612a847c9397276404649c78ee6543a4dec7271d2526e613f8e9086d71dcc1b5407baa1201ea4cec34124760b2c896498f835e263c1a4834d154d263e72d81ae858702bc1614957805a006c0c2493d82ea272a49cc1af06860d1c5534933a94227b21ecc9330afe0f62499ca130ae2285a1ecc57915f10f5e3cb879d0f3e512217ec3d705fa0f62498c0411f7522462bc8ac291070a241428a8e8f37072c2c6477185120a14a5043ff904a16fa17ec2fd0c690e5606c8882835f291c14282871d7e06ba1c9c82f083d0d9e401823327f10b0e14182850f35074e14182851ec906be1618a47035e074c44884d48587291c1c982c323c21dc41ca84b71122274a161ca4705860a1414391e12cd60ce440888030466506c9fc89c1074e26ea161c36707260b0c5238289050a0a1cb358339101608ec1f183ff144e28a41f783f11406586451f43ff948e0d9cb35881128360a1c14283390466200c1ff93f914a90ffe523836707fe0a1414182ed2de602bc4f683b70cf22aaa1ffd66b050e0a1419c82331006519c9fe85f7051200b414185e500360fbc1f8817d0ea22e3a1b3c39304be0b0c5238367112228ec14182852cd62044a0d8a6507620bb405789fc872b06bc142828727ca2b821b3c35506cd0e4e0e98a47035e2b7c4488b030d8e169c1448285050e4784b358339139e1dc4408880b01f208ec119941b07c6298453e839315424ff41d68b0487270ffc1448285050e0d54418825d25764a8c94383d107a60e4c1ca945e91230a1414393e48587291c142828727ca291c0d791e1058622443b889d3096e2b82448c289148e59ac4058287050a0ce411d83e31022506c8f082bb0506006c669829f126213dca6c940311220d4c4df89bb06ba0af492c48918512274c5408a65112227f2498ca472cd62044a0d8931154e0ebc5324931948e478449883511c6924c6141828511a3492c15f92868587291c8f082bb03a606bc1418285050e006c56f8b03139e0d4c3b8940324964a1c669808329b20b0c14f84f71a7e2a82448c35d011245823b8c1d3148e06bc4488771139d22460e98a47035e12ec25c8ade90ff49641bd91de8f5338ec9f78771896a27222e5c5f70bca1d5a2e3c25d169d06be08b86df035d074e5238289005a008c0148285050e006c8f0966b2bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5434f87c90f3a1e7c51b80a1144d0e560d787751cc50e4e3f387df057b13249d040e182e60af40708393147626dc0b58a288727038415e8a5d053e1e1c1d483b9287903861f882bd02e606bc2fb82890bca0a143a88a2d14ba192c54783a914ca26ec53486c901fa208c37c897f130221ec46e80e1224a278c27b8a54857b17dc2f282bd05fb1d44167c283050a19e417742bd8fce0fd4416412b84be04aa0b9c5f70bca05cc29a875484f31b4c421812d0f221c3a0b9c4b300d605cc13c86d3201a04b213ccacb138a12ec563417385120a140b981cf14ba0a7c3c3839f075229944dd8275897629820e7ca3b136e12ec51c4173896601ac369812d107a073a096c5f70bca51042e8875080d701ac4e2817302590876896961d229d07369408a5f247505ce29b8ab30be600a424685f7051200b401182830bca17b400d85350a522ae40c18acf0eaa111c3a18b2f092a0a24141922126120dfc934412d956612dc56340fb8cee5bca061c9b7035e0a240118283050a006c14b83ad06ba275c940923d09ee02c415e406b835e03ec03581cd069a37241b480fb0186073410e806b04be06bc1a686c92a3e1a1c0b98477035e04b42398475082e03f41a6827904ea50cc580877d09b6251c01a80650bfa18b449a86ad277e25a43d080bf09ca153213ac1af025a097c1a685730a8a151c13a95b1034a25348204275882e097c0d780fd069a20bc2d086c90802244c820841f0bfa251c9f9803500ca503c46589591aea0bf4198412d88ea097c07e834d105e1b24a1b8f151172503c4a7887b12ee364c09696250df200d42fe907c82e7073407d80c3043a547c03581af069a20bc3648165117225fca1b96250df217f40b9421d95c60fc454841cd8186276c0e681f387e227020e6c0c313b6272403581af01f61b241a587a92a4e098437a88db11aa2364486940f12f65984acd8a210bfa0fd44da857302e759dc4768922818703ec03581af018605cc1a5836882e727041f789b510a658644df40c381f601ac0d786c9069a097c0b9847701861a7c0d7857f0eea1df2061c1af069a1b2407e882f039a07cca9a81af069a03f4364825f03e622e419894370d421a8c41785a105060a1432580c3121e21f4096812b01060b3c031821d05e226a2061c1af069a03f436481f311720cc4a1b86a10d4620bc2d0840104f2547c3438417018601bc13a82cf043a56c43be88750ae21efc4ac95d70eca1d8c32c4275835e0d3412f8392843b233c0d7840104f200d41678d751f761e7c435895d017e0bf20f9c6a104be253c43d890d2ca204b409580352a3e02e4ad341cd941e0fbc5484165929e0252035c0fb005201ac4e2802d0046006c0b5868480d701ac07d83ef0dc65ac4232406b80d60fd4505406b835e03ec37186c902ca01ac4e489cf137e07344ed8823043a263c0f9421d84ea08744dd83ad27fa275a10ec771110626cc1e189d683e7072c0d781050b4e0a24142851f1382103446d88d51c7e503cb38818906621d6c1cb83a5137507360e589a703ce06bc36486e305120a0c13c87bb07e2263c28f89c112ae221c4188e65081a24f42fe88db11aa2224486940f03e65984785959b0d1218b446393bf007e0d848ec406b80d60fc40d780fb069a079c14482830052006c0b58957039a47bc8eb83811af61f9c5f141cd82ea2a52035c0fb02ca0734559806b081e2c1a035c5a704a206bc1a686c908020a241428823043a072c3cf840f136201ac06c93ab0d3e22d437b95a912fe1d6c71f8189072e0e9453042fba3fe47bc1c091d6843b079c2fb802d0bca006c53e9581246a05f44f38751150605b439e91fe839b00b4011802900361a140b9c0fb02d706bc1a680fd0d9244dc1ca952a82cb05941f58ad482cb03ec41180a1079e06bc36486e308020f944c7851f02ca27244e689c10b4e04140e6879d0af2561c20689070d46236c46a88d3121a503c4ac95031e16566c319816a82cb028444883cf005a008c014801b02ca1a120b5c719137105960d780fd10461b2413c91372a56449435080db01ba236c46a888910f62434a07956711be50dc198806328b622c442b84150d0e26ba07dc2fb1596172c427816b158e06bc07e825f02e60f6407d83f107ca29e454286cd0afe351c5d689471292503c48294092cc2559c10e8a27068a58c48dc80db01ba059210ec283050a0874b338a830786279a0b2c9ab035e0a0c13c828500de215c45488b1288e566c1a28a2712b60874b338a83076e279a07dc25f0b4206bc07e8401135a2a4453786cd01420fac54d8aaf039a15cc6a3882507ae03ec0b243d9835e0d249f7857f0ae629d405083eb15fd05ce0d78a0714b602841f28a1d14120f641a493ee81f72eb4b2e89470a9e3a3c33f89590e8a03ea0b5c84f0b960bec4da89cf10a626fa07dc73914b211d40b9816b0c6603ea429c0a1139a07341f283eb1382276c419965d07123a3a427c5cb05f6221442789b5139e214c43b484f910a172c56580290036224c427840b07e22f8c4ee81a5129a282c6a38ad493bb097c0d780fd025a27ec52389dc93f7020c141828513f5213e1e785cb109e0fda4fdcbaf0e06500a427c5cb109e2b2a449c2fb158d22162e58acb05f606bc1418285110a0d141a489dd112628e4550821d2cce2c141e189fa93bb0a0c1428a091406) (ReplayFast.packedGroup 6 0x459b4177800205da271c00115b1075e00081d6818f000406344db80021caa23ac00124e911ce0008b0a889b0004a2b441f800230fa206c001173d0f660008c3287af000439841618002058219bc001066d0e9600087ac872f0004a3b4395800229fa1a1c00114f50ca600093a2849700049cc424980022072122c001049508de5d08c5114d906b66f68b97096e383a080c4bb19e103ee2a184952e6e23c2073c123134902ee44d8851212d017e2f0867a802317a43aa400985ea5112000c805046e4fe400080e700120b041228813072a071402f83a10021017e00080e70012185c40d8817101a0924402805f163e0b9c149801500320ad4aa9974a80bf000411b80e700120b041ca8245038a20149fc8813074600463c88bf88003039c0048617058209241228805046e204c00882950746017ca1293f901760df418e813900023b9c7fa81011d39000607d91210001040609086791f7902ee073800900be5c2c00882c121d210647658063205a0a541248817067e09f42d682370b560c74188831f02723c447f89109006a048405b8c41065222c45ad8b5909c6215a02fc813048a004414a83a301ce00241608805046e071402f80bb1d960d0c1658bd5074e4fe45ec40bb81ce002430b805f0526014c00c9445102609140088295074616b42d5838906fa3cb47938ed12e0a0dbc188831f1e860f3c78e8f510a0a22b202fc237048a039c00482c1038a204c0088295074620149fc867917f10046073800901f6000402f838906fa00441c991211f49004630b88170492004478d405f81ce002430b881704923f14008c2e70c7a0a4c00a8629056900260738817049202ec0088389035a0024080805f063a0c4418f8f11205a4e24884800f14623b2a0d6c0e7017600441c481ad063a0c4418f8f111fe240b414e9108835b03ec0d6800083e71e44b1941eb809602bc2eb40e781ce0e541cb40e781ce00240f581f281cf0914409829507460e5407d8001072e1fa4b8485a90b5650fc3c8859701ce079c10b838506f63b5c7c18f67007a1ca43ab8f1306e2187c7ca83db1eda3d7428385b2872f0e5c7cd83891e2d0e5e1c283871ea90e5607d972d000107ae07d81eb00010d0e1a18f548727185c1739424868706c476542fd864a0c2c1fb42cf8756358a0bec04b02f90b0e2b88c6c8533048c459406b80d6387214bc06918a509e625b8db283e7091411b879128fa11b40e240fb81f60fd40f94275877630aa10dc5af2b5907ce2d485ab03bf077c7038e110aea37d20efc1df0af615bc70541df9bf615c46f941cf839a38447038579194107360e68ca70ae2327a0e6c5730afe382a07dc5ab01f605ce0b9857d0ff905ce64f856f193504b6a48896681f716a465085a915ca37d2061c76b0ed22044561959c8143596c54081df0e1a1984561406b896e12e4722402d82b62af2014d69305c64062011c27501f601ac01486d30142008c00d84c90e1a030c058802d039e04b40b989b702460c8c0f9417385960732016c023003603ec06180b100d600a426480a1051200b4141828504360fbc0b9817d171e049c4db89b3136a0b1c169816d23a9030e07d81af04f2086c1f2877101860d1451640c381f626ec06189be84f303ec05081cd0ee206bc52b8297145909d613a80fb00520a241428801108a0e7c661427580d61644014421b835e0c9c60e417381420a24016828300363ffc10d416b8da61324ab440fb81f600a2070c86b1f7500a601480e102d6504c23696f282d70a0c1428563136d03860148289050a03844d98a8f075626ea070c02901420a24a5c84f71376263c0b5402981c22b3c0b98029077a0f0c499416b839a0a24141816a82e705cc014c02907e21192014c029003608761f780f6839f0a2414192bb25de0e049254173871e03845fc80a101c20e3c4c78cc3035e073414c829700d6124c1448283050a06a4057812d05e205cc0e7924501b20d7453a83eb08c907ce14482832332469c1c091b4839f02840e6806b09260a24141817324a649148cc838323ae0844b5841738072024442f8869109a23acba986a502e60e0495c844d256d05ce96f844d25a503860b982c301c105ae1c892c3070e4912070c0a101c2263c0e6828902e652e40d7816b0a72073c14b827514c905ae0d781f3052e29540b58a6483e728a40b58a3a839b0a241418285039905ce070898f01420a240168283003605cc92992450706060c8eb417382e6060c6bd417387020e2c0c191ee825b0a24141821c81c30fc427b8883149a0b3c27b80a1035e28ec51f834d13c200b400d8a3303061d1c0b891fe814306bc2fb85e5014203844c78173069a0d140968a3a82e7263c0d785f70bca274c1a389b7025b0fc417e40e18bee179409680e10ea2275c1de81f281c304b405080e1035e05cc4db83431382220c27b83ef07ca0fc44dd89b3136a26fc4ed824f2c5d04b605080e1035e097c1a2812d02e62f3444184f707de0f941f88a2313c2280c513962f147d04b603586d30259038603580e1035e17dc2f289cf068a0d2451c8aa102e60fc43a840e1899a09e2050c06b01c21b4c050812d02e701ac36984c92019028607080a1108a01ac36981730b150286070806b014229740b9c6d30ce604b6264812c814301ac0708173136e28a439a8393147e209c89288d71306)) (q (ReplayFast.packedGroup 6 0x273e67b8cfd143e31a24bbc97719d10ebe9ed83ae89a72f6c1d58cc483bb0eec1dc8be0812f273c19184d303ba1bdc04b89e3273a0e8256ccd15104a378254bc3a126da299a503ca07152d278e4e7813506462bd24f0c9e1050a0e724e7c9cf012e0774269938d1c020e8249dc93b077a0ee4676493b99b20f046d7409789a6025a416c32515c60c3a04bc09715b22a1204bc4d3012d058e4928630812f077449d819b15b20a244f186f70e16025c00c80270042058c416953f0745255e281895726592b8e1ed832495bf1abc1924ad986462b62504c6fd0e0218f45044ad9a1fa1ae40ee82890d6620fc56c893b155e1ca4269801c95b31ae414486b3107e101c37e87010e060f5c9c68ac30c7a0e8a49dc93b13c62bf2503ca07078a0f2c6ec4a9799ba341c1e48be093c72a5c4f14ad1a6da2b4256ac3c31b892b3e1de83bb18892ae61cc8d71074e36ba21ac4351c1d07760ee867703ba2ae4a274ac7862253224fdc9fb185d2ae60ee8ab90642496a1f1c30907c5201633a86bb10092ae64f181dc859f0b3c1dd83a717fd2ade3cf8d1b2cc236220eec93b198619cc0ee4a9187d60c3a0eeca91127607746614ab382c60912514c36305960b1474a497792ee33ba1d8c3b117b9077633981dc875f30541d78bfa857f0d8c15f82c51ebd24de1e283af17f907760ee832327d1077649b93e91276330c35c84d306320772511ca23074e28a20eec83d1c02202c658870f155e0f8c0ee944b06e52abe41e8794926f4fa41918cad27d224ec1fb89372e06134caa39673115633141d68cec8fcb018c31787e4926f4fa4191883d1276134c87e8d8d126e04f4b8188ab15572f6c1dd8cd8954333241d68d06953705ccb104a978646513a54ac57b1b612a4635d93e89517329470b96191b3924f6a4b893d295e162a40dc5b11035147e0b0851e903703042bd857d194d16f64128feb0b7919b63368248900b5bcc41b881b2cbe2bac40283a515e10e5e14a8363050a20f449b870b1016380452d83970f2a1ca49d84a858ce61c2a541c83d15d51a8e0b486a28b9735f413585ad0b960ad253fc6d518bd0d06168834091a3034c24546858d0a234253ec5ad056929ee23a969694f336e42374a759ede4eea537c7790a7929b6b2b84f9137529a614a82b314cb0d8c1cb4a61ac9231a252fc7b9148d297601396e0820b041476c4a5b907a380400e86190f290ec666d83b1198d29666d283691be9295e2be857b18e505ce0b98e071bea15dc6504a5599d22936633857d19cd291ea37856a947f1b546974a3999da2f6c51bc3b7198928ce92392d307024ada516cbbd17ca2f6455b8bde944f014420f4a1dad0e1e5250dc5dd299d283e8b6918f0a0a4602504c4070bf220fc1eb93b0940f323460d4a0399d20da466c49fb875a2fea4f8d3690125279e30085fd25a1278e0568cac8f570e844f0880110224dca37ac7ab0dea0e1c91549e1907e0e824eec83f2ab1276e1d58d7e93af099c70d49d3846a090c0e249c193820bb24e7c4d327a927362f8955c86db026c1b648219056208472e489182e205d45df47a78c16183c3d3927c8f670f8c3d9889093930eb45e049c5819612c24e0c63d08e526fe19a82ec8c8b19143ca876f057126ee3dc8fa0937320dc384454d8c3215343ab49ad8e7a3762330c9ad0cc126de41e8af6936b08d41238138936720041d0480b8ffe202a4d8c475288526be2d682b0935b0e6c17a49ab80ae4df43e448538fb2214a4d4c137026209124d3d04f09e9269641f8248931f01e415b4981906a11324bdc6d5064e06bc204883d15ae09224bbcc672792333a4abc50d0b1524f62c58511292d0b3e1678c1a8e571cac6ec4935896e368a499c25b1ca515d62ba8dd0920f15bc2bd8dd491b3096c58b48d390864fc245acb092a51224e578905e80531e0c01448918f6e17e2443c18104da107a442cb9b096a2e9a441c5070a22473a43ec16128dd21de8c991970a0a4652429c7e30491213e1db8d5c907f1ddc3b985f88d2f1a5c124476b85c21daa416c40914c6172a40ec235048e050240dc80710321c2240bcad70f29204e0dc81bf04892036233813c900b417cace47fd852a0d8c1eb839b0a8617e23e4c4bf0b29130630384c113191efe40487ff0f291eb6713843c8f571bd48ef47a9aa1213523d0c62d0ed51dd63ed84748ee311d42fc476b8c023aaa09fc271027d1d9633c925a8ec70754122475b82b600c2351c6a313e11d16a29908c8e831eac3f64739870a0e249294731870a492a395c3ad1ac51c660db85668e0f08d4123813e8def2004408870c8deb0e141c492708d470e2c6bd41fb8cfe07ea343d08d020621aa342c2c505a248fa330c3d706e5157e2af823e8cb310942b44633870a0de4902462985a657822f9c3c91ae117c611995728ba320f433a94cc8b9709ac08582448b672524a0496288ae30a2c2b882d305aa46322d7c60f206516b603e807904890a6601d82988b570b8c0e845a98bfe4dfa2c8c027030513c6828872709e1151602585448b17162c2c8922f0a16483a2c8c4ff0a02485a2c5c7412465034606882448ae71e7c41f4571a4a64c0416d915c8ac7123424586970acd153e19a959280030004ae0454d800217c22a3c0010e0d15160008ef68a87000473e453980023ae228fc0011d3d03ae00080ea89cb) (q (ReplayFast.packedGroup 6 0x1a6a026c0eb01c605f4572804d0582115c20e404d809a115c572817d01c60d1c075808308fa107653b869a82fb038c075868f17522c14075868f2e06038c1a38af707de0fc40be962b0de90136071834701d646b49648041009a046ca72813f18ae041c62d92a32dc24bb430386ca809b0d1c96491ad0082107497686070d0a10a402694f311c64bac22b885118764b5a20ec3472e06137c92540e3883a5494310804d29e62bf482f80e308ae2bdc570808d0bbe03aca1c84ea883b038c22b841d01d62bdc550441d88da03ac3478afd15ee038c22b8347183a17ac9c686db091a009c61b841d0de92b7e41a8794954313ac53bd63915bd17ae5728c8d2dc1038e53b804d29e62bf4a92862120be177c1a392eb2e06279c2f5811b235a4b2402080eb08ae10a404688eb10e63c1c0714a7788da0d1c92592eb05b2288eaf092c88bd70d1c96485eb15fa2c140269525291202c42f086210a5e01cca3792ef04d24b9c28283b08bd72bf43bd83472592492c35288e310a217ac23692ea8d0b0d1c92592c92bc230cca4c86848bd717ac1c29287293247d236dd639011a1b6c2a5905f144629da1a3c46d1542115c5cd840f15ee0d1c5d34aa19736103c57b8ba718ae2c1422b9639175e0134a92948901620fbc310807300e205f4257854b20be3edc5b78ba109762a825d7cb9b174e315c22b963901d62c14572840f15ee2cbc5d788ab10822efc03a95411a7a4ea45324ba79736103c57b8ba7126d32b63948756973732b46588b9a996f0dec9224cb1a71a115cb1c808d0a960eba5cdcafd15ee14d45cd4cad95fa14d457b8c9f165d0d1e62b8346993f0efc1dc8c148d370c9434d8f78991b115cb1c84dc98e32c7c3ab4c5b87ca3f5258fd3c108e91a5e3498696868f58e45978b1f172a0d1c5aa4c57821a04fa628d5250bbe123249bcc3d126d2f7e5ef8d18988b33dc67c84bb16852516a56894497bf154431f403d807a2f76022804123212d660b691f881d72f7c075846d17ba2d64a72964f188a31364408bda988b30745188f8e96b303ac2368bdd01062d64622847da9123e3c23e4c4581d611b45ee8c1d010611f62078ce917b60fbc1f88c6708fa33ba61fd3292bc249c261ed411172a12dc6f54bdd88c6115c5ef92eb235a4b2497092d7008202e4300842911d6238c439885117ba30ee26f924b2a4a5224310928725de0b3476344df870a137c8fa4bdf81d6115c1b3840f15ee2d645d3d64f16b51ce639c91d7070e47fa5adc88115cd2d66075845706ce103c57b8101077e2b9a1b3c4ab06ce12a2383c37f257510763f3962a81d711b423180eb15ee10742758b5908422e9c5ad9547030205c47b1441d95ee03acb818bdf083a1c1cb81841d15fa30ec37a81812a8e13aa61dc78f0f1218642a196bc983b0b7c168926c883b10cc20e84df077e05c490695e123bd2f7e57e853515ee03ac22b8bdf20b22e6a5efc4dd083a12b41df810081d711b457e877b17be2bdc23184570a6a4eac1d7840718762e6c97591ad25924b5c4f380410852238c428968f059a307416c92870096137c0c0924b00ea28c408580ea983b2bdc57e853508ae0ebc61d8b9b183a47d41c2967b249530ee25584a92c7209042a54c338e6247d260ecafd20be12a45cd92ef071247d25efc46317bd2ffe1c392ee97bf2bf45ef87e717d7417c3df8981075d2f7e5f5938d15fa2f7c61b815b02860eba5efcafd2e062bdc29a845717bd2fae57e8beb0fce5c0c26f85c30a6a2bdc59b87eb1a312fae57b970315fa14d422b84df17bf2f7c5f1cc4f2c552f7e82f85c309522e6a5eec11b01c52f6618183f697ab1d341a143dd895612a4b1c823304820f725e9c8410ede5ab25e6cae306e92efe59783a9077e0ee45fd8f0118292ebe1e096368d472c6461684bb18550bee35182fa975b20d440b49a5880e26925d4ce05027d25164a2824897432e84980838923f52e9e6758c2d078a36b25d0c2cd23ca0e249474b9f811a2e6e573899f078a303a5adcda519ce0d446fb4b59985a30541a88bda926f2e4c6f484b91c19017e2f4805e87630ec449b8d61076a30925a0cb41059a422a5a0d1e52506141c94443af875e30ea49ccaeb12712cde6fa8b8d097637da570cae5160a2b8426e4afb98e2343468289d519ad04065a08cf316822bec080403da35200f48f84b2f99d62cfc25d8ce8963f0d141a98d34962f01043654b0b9bf2339c3278df6867b59d403a967302160cf2584c83f15a12c1e2f78bd2960b0064a3f4aff9b72191c03d4af788d2007257ac7730eee2b0cb2f41d784c6075a574d66b15d122962ef88a4956b2bac55a416380ae058a410c8291041290612a9414833306645204aeba3c2008a54dc5510bbe123c01385e109f5299614a8a648de7208c37948b3807622ca4f4c68113d102fe13f80be947f2de449a8daa8c93313467445698d72025c0118ac3150219221cbcdaf1b621cec6d2401d95ea0c7c04b846d1016380457a86b90d762b940118aeb147e20f429a8aaf003a0e5c387872911561b4ca568a8f15ee0fbc9fc859d07ca0934117856917b633bc6628c671536333a57bc8ab187528fe2368e0115fa2114ac48a3f11565ab451c4af19c5239da575c6d508da562457a86b310161ae44bd8afc95cb005ca114a1f9bea378c25b8b8c93c747c4923837f256d) (ReplayFast.packedGroup 6 0x57849694a239446492a178c2a305e12a865508ab295cb33f467b8cf91686336ca3c8c6895c3412c92592eb05b6455255dce6d24952ace92695e125992a8692692f905b6455a549cabb2ab92a3ea8487a904d613523d4cc610f5112d625a84bb16f529de25c8db492bb1b244ae44a7894e11ba410c821104a20bc730411182222c0a52ed3231cda49aa4c2cc0d2df113d627a946f14ba413a104c4110c162612100c209040209122c8c0170b2129861ec94a88adf36ac2b78da88e5f1ebc3974a5b98ce16046774a3b981645a4280916e945b298467b49f383b615922bac5751bb5272e6318c6b18da00bc63249c5ac265b32156c2ad0336075ca3a49bd956251d243cc8790d51267616b82e324ed1e1e16682e32289134e212856a81df03bc29d80ef09a60bd4b3387869107220c1de83a71af123466748e7519cd21de6b48de0907f20fc43b48839ac20eb46e2483f91062a4c8e047879986025c0118af52a891cae264941c8def206c76e8e1089a7119c269468597060ef45da456990563b044158784819b0334409454384de4432269c67709a5138e39583a7077a35fa269c0ef2cce330c04b80232a8a1dcc31d8ac30ded0e7641f954487330e646d740d1819a0342103d10d03bb056c27140ef81de14d410382f503b9081e339867703bb2bf420780ef812e008c4ce883d138a0bd40ee80ef0d721acc40b83af080e2a3c134872904620904540820707be1132077c1dd138a03bc17a899d107a533416ec09715e107764e282f507e20f941f781dd0d3e0c7c11b878c83bb267407783ef07ca0fc45e989c505ea1c2c2598685039b0b7416282df228d03be4e2899d107a025c011839d151e1dbc3ca872901de296c228856881df26744e2839d151e20f43b787950e5209a41208dcf080e08c44de96ad05ea025c011870b0e12037c36786d31396081c310823715c6036407796fd1b2a2bcc0ee859d039a28b432681b122ad0e761ce89c505ea0c7c11b84d2873b271417a83af133a271441e965f0f2a1c244e5870b09660bd437183e507de06043428bb10a86304c188831d24821e1c1ce87270d022d0446846858d0a27cc1d58cc7198247cc6664a39804204640fe49f399920eac5f049cb812e008c36786d111252716339899c93670d241b4499d933a0bd457e80970046386c11880eb15ea0e8a4cec67715fa025c0118845133a1844359831f06820bb451c883f2d59267633b884501d6119c37b96ac92af03144e2493d968e2c945a689d5167504b609690969273084caaa48d180823d4a461c0cf091d21e69d984288f1b33a46778c6713aa333a3c3cc5505c60b2c93f46db910231341e08c2e8d3736ac4618e0e8ca7097c12a8b0c81d703ac51c42c38afe0b0a040c23b010103d62dc8879025656c407e8cbc81df03d40778ad0818f031c07b45e5951e0eba2cdc59b070e0df4897459ba2ca0de489d4545999e319c677961919d1150e2a182c505ba450a2a1d15105964a0a168c2d105ba44ca10ec21d065112b666383a719b512a612483d90dc1045625781152a7d11de92582d722a90d064ce83411f590ec61ec85f8836f06dc685439d988e0b8c16591a0868f18f465543438c2619ea0eec1dd19b90cf62d6953e84f31e343c3834308ea2d3a10ec7250fa62d3a107c6c908ed082e1be9244840f07f41ba40eb877e0f04075420590ca12a20dbcd0709762d2a0bfc543083505de5be82791b8104ce0db88d0825f05d40b88bc681631b7caf7409b895a52fa03bc20f040a0912000c46d000101360db856a8003000410e964f0002013404b80771272026c543821d025e04cc0bb834680ef118c000821d009a036403b80b11d9a59f47f9967b06f2344a058c12f0266081a03bc21d000214d4026812f0266026c09a833d009203b422b8077050659ec543967d02ee058431f83b080ef01dc3c48ad1075d01de04b905f173e170a00ec4250acd00060268049016224f4234801d043a14d40268049016201c403b8b05041605fc00084091032137425789372011082e231804d009202c4b52804d009202c4038807301b20c7479282038416080c122433d843a01340248075016204bc0998285150e05dc18b833c85f7101c0fe9610843b0bec10e804d063a0c5c19e88ab14710d1e0268097062e0d1c275421d809a0124572821d15f90bee17d804d0db604d4203812f026603cc2a2809b062e0c741ce859b033e07f44d98eec8b370fc404b8a87050a179414485f70ea22e3c34d8b1b0dde28ea1cec04d01da04bc0998097080e012449c8a8714ce07f41ce83a110221ddc329451986ea4f0427142fb8db601342038135013604cc09780f30a8a2bf41f880ed012e012418e82fb150e299c28c859b08ae272c5ad8c328a3f1d9c28f459b8b3657c217dc5e5051217dc3a882fa927b0fbcb5246db809a0124058807500462b945338b0513e60e741ba83e92d49081e108854483fb057c5594001809207f410380008d97092c0c1458b927a162c28789568d372c6c16a82c91e6d1a165f08bbd17ae58645f245eb8082560a2afcbd90649147e5458e0e89bf1a5c244447da3e213fc8fb441d988617bc6544347867a3afa0bec55f0a3d0136234804c827f1a5c24740eb8752300a071ccb723ad0136231804d01c604fc0838c5701d631440be80e3009a5394075813f020e)))) (q (q (ReplayFast.packedGroup 6 0x356cb0c8d84836f0c7c05e86b302021d4c0db867705860bda0dbc023036e19dc17b83ef03d619dc4058e1b108a562411886d50f5632da161c0af043506de33b95891c061ce2080c0bd063e2ef205dc0bb155102f618c831f017a04041fa86bb07e21f9c35a87e10fae06dc29a853b03021ce426e8207aa122f620dbc611004649bc4d28cc282ff0b4423b4101817a0c64011810108ce11541ac878b0f2614d40bf840318e50406233846d08c21844359865f0e021bf4077834714121ff4a8582410f5502f60808001036e1f9c29b87d70fc202f418c831f038211a416188ab14ca081a219cc1d25d60b6492541b7836e040400080bd0a6e07046558319063e24bc10382c3965e1bd2103c8ab2a82542449b8c1d0b8506de2348101817a0c6418f869f004608dc10382c302020fd43f386b50d7a1f8429b8817036e54242e341b7965e13746748369149a18e2080c2070a760b0c103831f017a0c8c18c854d035208dc29b8cab086604040db950921de0ef426e915d236a048c59e4433886633ec977454d8586081c18f8237017a0c8c18c853709662a3c2a642c3840e0c7c11b80bd06461a7c1f783f107ca103c13693f9103e24f416184f719562bec67d8cb9188a12ec66a8d09171e31ba161c20709ee0fc418f8237017a413434f83ef081e0fc41f284f7127a0c8c2598fb316de33ec4c38a57145a160468442078586081c1f7831f017a08dc29a8b2f0842280a2a6c4dd14050b0e5a28206855b1644246420780461bfc2a683f70d72081c18f8237017a0c8c18c869f0a5e14d4572859d14da0ab416147a9870e3d323c6cb2f0a89081e01182070dff1f9c35a86bd0fc2205c1f88afc840f02f418f82370d721bfc3bd83230632114410346ff89660f9420785448d732bf42a6c31f046e1a7c1f2840f0f19081e29a8ae51f6609dc10342ad8b3a2d2a103c7a914b613745c240bd8d7602f40008cab0a9a008c56b83ef127502f635d82071956081c2a683ef0d661ae45a280bd0e4a1ca44bd8c51075d081e01186b90d6615341f783e915ae3034131820719860e7488682ad18d5081e38286ff1986101c10389dc981b008c56b854d168b0fbc57e454d8a9a14ecb33893a8a9b1acc35d86b9063e000411b854d101633143bd883d0a6a25ec387859d168a1b4c2258649181a1f92662ccc50d761d4a662c02315ae2bf42a6831f000208dc20795890da61b543248b45203e1bd22a6c0010d7633142a6829508b603ba2a6c3630a9933160118ad7063e000411b8afd0d760f9426784b30a893306a2583f69697296c5a54cbd8daa2d4265cd17d239a04849774cb785ee0bbc04f8cb194ca0ae2655c53b0ea532a61aa8b18991b11b40774c65928e503c1954b1d963a0eec5c14ba7a15e0d2451f4b4b969631945d34c7b82f20e5263ad2f10a0a4bf2639c61102fe081420484dd20112b5e35c86b30ce62b5c5574c6d98c658e24cec99d230a0b6489a4c6ba03e07045a2c46f1b7203ba565c18127725564a4347e5a67645dc9358897269d0bfe16387e485930b2417f45a9859a16a2541d6a51689297e3c89696904316c441045ed8bda2a0a452caeb11491d6e144875a91eb008c04b8aca8cc3200433048878b4623d23f2c6eb0fc91ff614487fc83cb079452f48858806221a2b7c56f1b491dae01d876a8a8345dc9a9934f2676471c93580350f061834a36406b8a8201ac44246598cce17e2257c6590bc251c2221c443095d01ae25d806a98c7115c6314c65824e049488a4c6388aa0bda2e3ccd919ca33ac2e38b3e98af2d9c5bc465384b6194a62ac2a31b9d16a63c185a898a317a43b993b0872b0a541b18394989b0a54623d49f05dd30ee57e869117f1304e53c8bb0981b296c0604c0b85c64be2601c001046d2fce0e080008c7318e466f4be1846e526c1a04a6784be4472348ca672ba64524af6880910221a4433889a497b3135449b86f497af118423182f697970b9c1539492947728eca1d441f80ae107a533d5d305460c1418a82ed0746029c5334bbf85560e8a5dec4692c852ed65cc8db106aa38525d7c35518e92ea68a591a302464a8a219cce108661d0c9aa917d239a49c43018e72974f455c09191ae970b2e1497c4659ae0e076c32c493396ae222c588893316b92e7e2bd8926957f0a9455f4b85a2ae493444b92d8840b008c5838f57040a24da5a6cd2d2cc236ea257c111095d2aee55d92c8896b12d45c24b47a4e239b499444f3a59e578492744ab822213cc2554b45804659b427940ad815a02ac0004b05960a36aa592cbf314592c4e5b0873d11172f2c4454b0f824e049488842c3961e2d345a38b25168a41940b682c3104a43423fac7f516262ed21eecfd507b912d625a8b8297370054a7945718ae249ecb6c913a971f09443cd4b13966a2eecb0c8b768feb0f0c58943d58fea0f525b7cc6518d231cc8f98c6e96b714449644a5794ae28b25a7c9df06712c862bd898694bb06042ce858b01822972589cb13075a2c825a5d2e9238e04848bb4a99802e0a4a41fca99024220fa5a1ce611bc20d545dd4b4186aa369259dd2cb25a61404966409b813611ba58fd0810a0642e258dd2272dfa055c0ac89a8961b2c7c3aa463998f618e43648d2b0c9e32e2582cd330696383232cd4712e0e17a432c4b038a4613e257bd5e125892bd63a48af3a4a6) (q (ReplayFast.packedGroup 6 0x4a60948dae83431cf472341739b4a37dc1a58d30828b186c237413b99221842078c52510f902ae30285fd2601022e31782a0810336c48f98d8680bf017cb4b40078156020400380f313990206003817902f6001c04b80f3174a2a4a017c6092a6e3ab2003c0ab000e207400380ab08b626d406c8a29063a019caf08d12800f404c00385310a6e02ac1358097023600bc22d84610b6a3b6c04080ed01e20c5ca62842f046e17742ef85e1093e303c2e593ff28e212fc2ca8173256a4ba48bb9351269e0bfc94b40818b6a112c230845b000e14c429b80ab04d606a404b813b020e17c4a7094e90bba177c2f085cb091a51c45d884bf181e16540b98540805f404c00385310a7614dc055826b012e05141f883e51dda16743ff81d301b203b4078831d062e0c8c45a81a11db6550c1b6939d0be2022c9af875b26fa0a7c22a833d2c22158c0408341005d068607880ed01b214ec1f88753000e14c429b80ab04d6119c0988237110a068456085f7047d074e80981451dda1ffc40083f10a6e0f9400380ab04d6025c63093f727be11947588ef30966119c2288107021217c40e982370a89074e2ce8057284a058c9be85dd28aa158c040854502e618ca0a2c007014714ec49d408b815606a404b811b08de2dd457f8bb1181e022c51195e11e4633aa003c0ab000e04f40548323014502a62da8bd68147001caa18107015609ac1b680a30be2223476d9405027a3b9415d85310a7614dc0d4811b29b60c74a5f82f70d1a19c4657836b0eaa15dc05489c30b3502a604b811b0152459c994931524be01942c440a9933e28cc1de9386800f09ac23381d30a3a001c0768131144e02a2003cbbd063e119c28e81d301562a4c0a2955f020e55d49be8eb104d631845de845b08a23b9415d85370352025c08d83b9000e158c25f8173041210dc4e1911522ae46148c39173147617aa104c53b0c1a32aa003c41301561474aba888d26fa3ac4aaf82bb0a7614dc0d4811b0b3a26ac3dd8e050cfa50fc21b89c30b760824b4f86ad000e01044b48955222618b488b42098412462a1dcd55f020e02ac28e957526fa3ac41358ee50a6e171c2b184bf02e60ee496645c781561474aba888d1d62557c1358ee5057614ec29b81a9023616744d587bb0d5e381433e943f0b8e1ad404986a710c646a494f886f006a4232104d119141e463c020878304111ad68af837d22dd1a9e049885f10c625b435a841500ca1bd435386eb237a1ae495746f580ca10548df92b10d7300d408146b5a6323e9c98d4561a59a4cbc3759330877345ac98b91bb265e003c998423f93a621f42c540d38946034c2b0823e87530ee41d48d608d6702e4a6046918e2a4ed2346c9c105ed022e92f916701164a4a2bbc7a7283d06864e78cd1039631a2017cb250aee00bc4e58821190e06822bbc9cf190e31a2017ccff18de33246808cd50aee00ba306c6210c19197e21b85fd0c0a4cda329c0d3091918e614a8363221a522c23945618ac2123a319c787230a0b2c94d40118bba0042308d58f192518363ef8b0c8bc710dc2e3c5c7266e181499a45c78bfa17fc99c45c3874e0ef46c045898c1a568a2aaca871de50b0e0f885888297052c1614477829611dc12b8b828a9b1d845b540818ad6020402644f5906e1fb4564907a89b7455c97d92cd13d24a9225ac053052509d613a8daa88ef052c1618c1a88874e2c3298ca081eb097c07a441b8bc6491c30192ce86b30a8cafb4347896a36dc25d8a7685a3369454a8daa8587097c46c41b7a372264c5c5416b8a1613fc97b4119aa16263c19d4101a2a2048c8d440bd818a0462050c023017a01ac3f386b50d7a1f840508679102d028605e831f17ae008c05e806b01421a441f88ab8814301ac1f880a10a6e086a050c06b00461f843eb831f017a311c5328aed18c6040435e87eb0d6a0fc435d83f5057602840b5806d144610d4b1b83bd18ad05ae14a836314ca269426d82b9130a0054010844281430aec050806d0dc22acc2aa81728143008c4d28ab880d702f418f8bd7017a01ac33c831f036e1864050962b21560bbc346829506c6151a071c413082a4c4a050c06b0a7602f4035883d02d6008c0db867905760c7c17b8535013e029c23492551016028465b872906d63c042c88207147e038c1dd8ba71631081e319887e840b36ac4538b92836f02f4035867905760c6418f869f036e24bc17b82ef0f7e2ef429d852f0a6a027c05382070586081432289330572200439c859112422a5a102cb0706320c7ca84893709ea297461f83e904090b0e82f93fd108208cc9c48644840f01ac29d831f1dfa1ce403581b70a6a16741f7853b1dfa0c7c18c869f040e24ca0dbc06b00462b5a071c9e32bc2038a035c06b036e4132102c6f5070e0df4318925880d702f415d831f17ae2bd416180bd063e318c08081b7040a0b0c18f80bd17ae04040db82bb06460c641a380af0a6e30fc58982d12a1201aa1a3c2c3036e0d1a102c347015e14dc17b861104090d1e0118c3b2c8d0b463a3874316850b0e18f80bd18c604040db82c3015e0bdc30882d11eae0d9a168c31f017a0aec0db810117ae103c168406b80d62d1c55d87a915590b4649b8749187d0b0e20783e507de0c7c05e8c4718c604040db83190a7a27ac161950906ce1a3c497841b207d0b0e0c08bd883d7) (ReplayFast.packedGroup 6 0xa64209868103da07a401a969f0dfa2634459882311c204749c78c4b0d921be44bf822d028e0184081449f8e521fa43ab441d953610bc00b801908390a6e9c0829a847b1fa42ce417d847a05f220cc419103900be304802e843b3cfc10e42398af608e223bc843093d105e26487ca87e71b541f943e38d3e197a0f0c1e107c5052e23b85b10295038e20b80e2930b09842d881f5000e299a13cc61304f119864088660920f0aec5f044ab809212aa0bec22f02f9221e41288868aeb241c2ba49738f462c6a10ec21d287d01ae268806a80632e8c018494181421c2211cc25b047124f602c937c9267025c03546598ce219623b8c4d10ee1236697783872495234e33282f6914f02b44da487f8a760eba43cc0a1015a20c619194de8cfb19f405080ad10620c7c17b483181421a2e00383f1061119f62e580a08c531a2c370461182162ad22e1d15902464baa18ac0a10e1508361068831104e3852106cdad104636c20fdc5c31b5905865488324825b5a142a885ef196a13ec1068160817702ec0968455246d04b6314923903f6485c05d84570cfa44a205dc87f243a18a491c81fb242e48ac096846d062a48dc8f186e9017504b643c8629247248ac096912923fe1bb43084879a456229c23688790279229e0fd80ad08dd21e623691290c5248e40fd921723fe1bb443c487f88d244a40fd92170c5248e4233867d246d1ae61e181f68cfb1ae48ff462983f6485c18f91e3008e183c3148aa9113e23a45ce8323232d18a618f91e323fe0b4c16a867c88bf1804469444980163b120fdc4610892118c894402f81723ab40fd867f0ac615e40174449a3fe1124093845e889348dc22491970c52312445346298896487222fc45b2455112691b84492472036422d8083089f04f40504449801e4874375812101b2020c0968449027a2e52096c45f225208fc91c91ff025a465c22792370e16003c90e86b910fd113e22f912923fe118490b844f0c52478a469cec5001622ca227c4610dc608fc91c91ff025a465c22f9129006a048490b844f0c0e29d2096c12d114f0c748f1412d914e485c230823f08be44a437192370e1604b4224921c914f47fc22f8629225122164318b9888bf11b404b88a7243a2214050845e914f11b404b80a11be1221618a91e3242e11b491b86e3017747fc023860305aa02ea43cc607007621e434091ed0626478c31491fe8cfb44a423692368357180c374939b03550c5618a8463242d117e22f870a862b0c5418e867c862b47fc2369237062a48e4375860110f21a04227c31123d90c5623692370c020c5419091ed232e19f421488eb10e6113c846487f8892485a43ec3790539003686f96cd09622024006486f97ea0d24591470f900e206438748639a720d246d848219e3e141c807481d85025b0a1cfd4bf073d205e1e189da901b4d648c486b980761ae2405c5b501dd1ff664a8baf16551fb65c8903b1a491fae4008809102218ca3f0c46306c60a5423082f48faf08fc38447ab86c60a54236846101dd1ea610885f48f470c743d147a7a9c203ba3d1c7a70f46101c201853b19851e9e3d1840708060eba3d1cc4d06c51e4e85a90f88f171fbcaca953c86cb1e8c1b295d08f0f0c1419a8811137e0a3c56847758bf20aac1ce4771821605022e5c3230b951daea5d802a8ec31fa456f4701864e0ad237fc1ad147e0f1c32446f5800e06fc0dc80c689374e1484b962d2d26126cb57429da5861c04987829d0dd64c4437a844f8236028214ec29d24ba4b0c380930f05aa180c2278f7b2609113e380930f053a497422786f525864c2c0938760889f113c983812d0dfd113e3b586f5258611249858127089e45923b5c29d24ba4b0c380930f05aa1daa37ad2c3053a4974380930f05aa1bd43b5d5e126091bd637a876188c6459237ac29d24ba1c049878c490de91c06961846d22ca1c0414e925d05a6183c233845526164c1c09395b4825b180c16d812c84d7180c16d806504d51d063b78ade8e2b21c49e3470188c24c1214ec31f063a0c4498891b725864ab4340829d22ca00d4090908d10d621cc9c789731882312c7df9291064e1c04987429d863e4c4418892ad0d020c748db92c305824c3c14e8fbf252225a4518938f19e91c061738b9b2a7d1bfe22f91648dfb181c43c46f588964c1a35cc6eb0bfa1dac2e788788d6b02b405046a78bfa1954abf93ba8d1b1a0433f92b28cfb011402091968c6709242a395b914d518460938b94874b13541d2848c8c1b373c6dc89ea895b24dc25645f7984a2b3c56a45eb9826303a2f2cc571b55172e056880c895b4b2497691f525c2011475343a9875212b22e3cc5f272a1c222ddc0110c421dc22cdc5e70bbe56e43a0459581e209122c4c941085505ae59d816b18e90bbe17780008aef1efc3f64563807e5a8472c4541807e00e488744cd8576300a25fc84529990ec641b86130fa21ac437e8775076112a69f196572c29127e26693a088cb0a541b1828517a90fce33b88d28133001c04c80008773001caa7800102790506003800102810dae1f98180867b1a5c2544309993e2aaa180c68106010bfe2f28afc85d30d2c1748a2085430c9418483f6853f02b4aa5428785ce0bac077426b80723a22066c17b02f20a1c01881d5019908fe04b80a08413466488782db2361074e047946b2709))) (q (ReplayFast.packedGroup 6 0x50241f294b11b39100e003964f05bb079c0c0812f0e921d4c05d412f83ce05b40978c24847312cc1dc4147828e08e409482dd0792051c3f680072aa10b760a387ed047204a40039578828f025c26187f305ba19dc37188f505ba08e40368147040b1aecb2f8406828f100c0b482390e92025c44284d909da0b7415d80a1279611dc3858205096615ec2db894b118a24a428a83ad077a57846ae819b028d144e05093ca89db08e4b904403812e100c11c8daf09b21d243a980bb02ea2f0c13182dd075a3574057910c8807025c11c83bd0805136679c8b8c898708e40d4821a88ef025c33b80a12cbd101e03386bb106e19b43844405899e55a211cc40708ee025c11c8bc305ba2de40508417279628fc29d8205182a42444028db08473101c11c853b182908e623b80970a6a08142038b7905ba0fd4431840507ea19d404b8da505a205c43a382391296251c49489050a26135c2978da709b2028420b8da920f628fc6d190c72d99101e23b84050692025c1dd840688ef11dc202834b0fda001c1dd8c2c88ef1fb400384051b5a305429a8b05105e11dc4cf8da31b4a3cf44a58947125224141d596611e163574238843109da36c416891f32e3a361c26b8f9709865ba2276c535160a36946d6882f07ea322c3b584eb87d6361a23bc7ed021a001c60a8dad05ba36940b88679015a132cabd813d03023d8c19082f68813019c63844078a762c62202c4051a410b7616e84ea880b14ec1dd8bec88075bdc5cb43d980ce0f6453282f486ff17dcaac888286c702e433f8a50839b0734455435f8e1624da175c537000107360e682eb06bd073615d967b03990d7e1628ba085bf14c427c42c5839a118c0e68aef05be0aecb81835f058a4a721afc2bb15de0734b81967b0bc60d7c16f82c5252a4684020842911c223ac9c78873062249fc625834521190d7e18e8aee85d70aec5f981cc85d30eb465941cd839a0ba417182cb25150ba689f82cd22b10b26188914a857f1ca43a88a812b390a6e0ad9694822b1b4cb1c8114835706acacc8eac84fb4e3c45182c8848f0fec2008d2284870f0c70b42358802257210fd2eb0c5a4b5a10ec37925750716003821a8283182430192fe81b7050406d81412cce2f6c339886c81b733bc65d8097167e319c1288cd915e207141fb882711b623541e7894f111221ec486940f01b608749fd8ce8843b12cc04b8023108611dc3868ce52b3646e417c82950cd619cc29b8a8119da2f6c9bb8a3681b7209c04b8b3f04a228ac5178e631a8e237c06e80db19d211dc6728f0b2cc2566c032868928b622c442c88572cee15e4ab3414199de319c04b870b096608741f281c511b6253c6a38140843b1c2c25990bb0a89071666c8af11bcd050685d8ce880cf07140338247046a1024201821f043a116c0a0870f09b9087e3f08066838b071480d821d88c2019a0e2c1c51fe65b240e28ff32d660a6c78f41c586c60b343258067052a201c203881507221e8c76f81c5143a116c17a8e95136a5ae459c41c5843e0714325821d06f23d7a10ec363052a101c20194e325560bd20e2c3630722071410e821f86fa40a20e2cf1f06c60b3432581c4843b5a1c033c2bf00ce3b7c18e82e8838b0a541218235080e0bd474a81c51e19019e10e8363057e019c10f82971d29087e10f82bf05d640a413e94e300ce010410e8363059a18bc2038403015e2fe4196c77b07f109f615f82eb20525b2413e42eb80ce010415f821d0c020d8c1be85a91fe625947ce96b311d22084215421f80ce010410e8363057e0b347af821f113e23a419642bf8f460bac05682be85d7028410e864b0812206440384030e121fb215fc21d0c960d8c14a840908060bd407789b509b908761b1829506fe087415f835f0c2e0c7445382eb050e549407742eb848608d420384090806137417581c5122d0d7e79280d9114e102420187ed08123c9406c88a7080619dc57842bf843a3c7c13e96c905370e24814427d9fe60dec78f421d80ce0dfc202821d057e3d7a10ec3630f460dfc2028edf063e408430b942505765acc7f9839106223f1c1608e9500c60a6c033860708261a0431a80b705320104734881906fa0d7c814811f043a27a413e901485370a6c625435f8e8a0d7c34344058f561e8c453840308121fb21bfc067203613b41bf84050f263e2c15fc2bf2bc11e4e79f90eb00820d8c18f90f90f260c443038fe1188222c49c7887111d225a4498842b0b021ab2202d01b1032201c2028f8b063e1c242038409080659f43e1cbd1000e2fe2202d0ff06fe5acc873437f880a3e2c7a487c321fe5b241bf90488f8710147c5838b1e91101603384ed0082406c1b1840508060c7c18890f91fc2181c62088b1271e21c44b48fbb2d060522276c7a31e050fe630095c487a72fe40038fbc865b18045ce42e98f4613b213ec363065a09f420283f9080e100c1748d5507a60d7c9cb884b0f86248a4dfc7272d1926ae1428a810daa314453f49a58c322a042a3498f8a460dda4c3c78305c64e12459ce03108d20768d9812325d91f2eb3c80192e9518de3e591b3024618da3e5c467024d18de23392ec824f048409391ca858f019431b82c72e21197e22589e4866332e409181272369074e03281d283db48c4170912683d31b241984147abba0e3208ec5c1042e08f2030c0b70c0e) (q (ReplayFast.packedGroup 6 0x229418887730cb241aa0cbc0a901ad04ce15195d3060a2b4208bc67905ed035e6008549077632a2054c1190152035c0fc940c8227019c131876281af046405780db023202a429d811309920fcc33b82f505460a94b3386d5000e2bac102828f0142076483d8027032e26f42da87530e92035c2ce810f026612a456340d78b32035c0e79333101a4d6a089c119015219dc00383148153001c08c80db15d6044c1268117038202a429b853b09aa09441488257114a0e741274257854a2f2a128c53b023209340e0811301b60bb41518ab8849f07ec1cc83551f79045e12680db2a120c1457581192bee0a945588067022e06fc20f8bbd18d9093629b8007022609345da8cab0a761d2405d824f16f20ef45cb424f849e0d541de8e12849f36946d5817516ce47cc64583e91b0d093600381130232036c0fc83eb049a0bdc17683f5054609441278dad074e35ba127c257049e35746c38c8b06ba05d48ec838707321e4405d424f86aa093a12bcb4117190946089800727860dc4394836f0bc20064b36842f04a236941d38d6a84a320fc5bc824f874e2da2126c0db049a0c44a84424d800e036c0fc85f102320a4455a85e90b6a14dc26a824d05ce0c4419c424da9260a9417a41f9815e04620eccabf15d1044ea33883b09ee1d2408c80af01b6046408982f728ce20ecac084f7000e1d4c08c82bb01b611845de8c63187e58e449b4113a8ce200cac08007062254249c4833b09aa044c17382a705ca076208cc11903f20934127800708420fbc1f283f107821e32127c1190ef61b6a126c1f901b6103c21082730ee107e60fc884501b61b5404b8941047e07e4422816d01b507e608c816f8ef624ea0b6c46727a104960509570823305b4092816f023219cc2104119824a05b40fc8673024a13dc0b7811904ae0f941f784d906a6328c6cd938b098507e60b78119024a05b45cc8cef06a619cc70a416f824a593c0b741ed993e336208cc68b023105be003830882330fc4092816d01b62bac21086d50cd2197456e897b13020c1c08c412599da04941288097172e0d3c126412599da036c0928097021602b4709957b06a236bca0383e509a2132c28f41259c2e036c5cb8353069e384c6d7840f108a599c1f283ef1c1e56fc6ce8ca50886209454584b3024a26649e8416d81b607e40b68ced1c2e05bc5cb8353069e384c6d786d52b1212fc20783e507de12cc34f8e0f1b3a3a0c652416f82da07e406d800702160004abd82dd194905b60fc8405000e00040b7824f0a6a120c0c0859d02da328464d881b02e207b20b6c59d02da07b4060881b15f1120e003809701b630b46188bc718560d4460a940727c212cc09780d91f81093e00380012002036a0b7c535080a001c5ed800101b6042cabd8c67049e33bc04b8ce90afe120c36f8c0f19ce351c0b78949281252c466783e50611120e67780070002036c085957b18ce33a42bf809719d6208ca94955305f2333c5f78976880b036c2418cef080a095e59f842119d613dc1f783e510462f6c6338ccf04ae1e6c67344838906108427b83ef07ca13641a98e15185a328c6cd82570987130c2c08df6898713dc616816d2c3e57a42618d6e89b313dc5ca8b99165a2dcc411938b0f3e072c2c68b8c89870d6c780448381b6101605081b483f307e42028445906e1aec38444058d160fc42104345862208da0fcc0db0daa07e4128ce1319da0d44126c3f11b5d07e606d86dd0db22bac44940db828e0fc40fc80db04a2025c5cc8d39068a33ba0fcc1f901b609440a3809707de10149fe9235100a0f941268b99194e38446cf81cb088a1b4c6f784b7103616cc2dc4445812e0284ace4405828e094404b8677014222ca0fcc0db04a2051cb338c31100a1aec0368677108d036e12881472cce211420280db03f20fbc5e3825b00da55a42598407ac320f94603425b87de2f1c37188f50cea030c1f28aaf080e301a0fcc0db080a16c43dd82510dc623d40a3825b03f20fbc222867501860f945578c890e6a1e7cb018e67018111160a381f907de13620fcc14704a2101406d844502da15fc8488a41024a07e2222c6e311ea025c1f78b2d07862e5c33a80c307ca2abc2038b7281b709440a383ef0f76025c22280a101b511161df814704a2599c2418bda880b130c20285350889130e2028251028e599c36d444584a2025c261440584a2051cb33809707de10146158ca1088605b422293fd07ca08c46cc84ed02860d6c9338df489db0eac6b64445828e09442029667088910161288147108a48d4036840489872e4c67483451a65120e0a382512cce025c5f683451631101e39a857284a3051c20384c3172a13b470a840f1c1a09441f78ca284a309442bf84831c2613dc9fe8c2d04620f940b68d9b2bd25cc41ad81431add120e2bf882504a21cf41f28d9b0f3e072c241961889db0fc40a344c3828e130c276857987e234e2276c4c3080e2d540a384ed07de31da276c4ed0a2b0f9468e44ed9bba103c69944c3880e051c1a684c3165a0f941f88b731732103c5c996190dda2752261c3ef028d101e0a383ef028e101c26144d987863292261d64f194a001c1e18bc6880f051c2038cbf07e2001c618964f185e1cf461583f1000e30c41f28573180d101e0a383f12c9e079c12783c31c2e384c0b68823197e56fc70794e71292) (ReplayFast.packedGroup 6 0x285473d894311ce16bc18e89fc807f163401f8a190b6a0e2c4fe403f941a0a342c6846114220b0c01f89ec85871694a96891f08c623bc509844b2d262792146c58d0a02142c28789ed142a286401fd4e90bc251c4298865a801f003c2c685a913ea00fc50687c50be628541618a19051a27f431194e885870a344fe87c50b42143c161894312de268418889fe851b0a341c58a18851b1f142f98a150cbe10b44f687c50be628542d38461220228442908a12807f003c2c685a913ea10b44f6860313fa00fc50a828d13de35dc20ec38114090a3630285a70c6a0a3201fc42d13da107401f89ee8c07003c2c685a913ea10b44f685a70cba180c50a841d089627bc23089e52c82284477a88fa8c0710b44f680d90846180c6bb838314091976007858d0b5227d421689ed143219360ae880e807f169cb20890310e610b44f6803f07163f0c3268a18885b10b4115ca1508c2118c2da8a11142627f422587c104562792216c041085919360f3893c8c6b181464b45218a421f02007c5a90c6a116c233845108d241e482b90731d42003c7fd46358c9a114431a858d0c1616a42d284690cba427c0148ec28cbb182c4cb804128622384473884d1286544c841865d214a424a32ec5a30b4215442e08e068c9b114402085a908ce11a484c90fb1d7a50c49e284fc8c6b163402089190b524384a1888e1109a18d4228908e8c6b544c27e90dd08d63aca319c0a7142d180e4fb89ef142a182c288828c8be7168c2d08a3d0a16347a1dcc3b901410a3614688f91c85178e2288ef08b53029c2d445bb88d23a822dbc4691d6d16ce20885b1a78a544a2d4c5a90b1916b62d68e8b05c63e322d6c2d905ae3af22d4c31f070e3d822ccc50b0a223d122cac04128610b162fe82c51f9513f62d385a527d50b4e02385a70b4a0b4c0328aa909fa10ea2c6c0a72055160626580a08a8f0ebc0a18afc8a7311b40e6451f8c261e4433d405f80be1d4a052c0070046277c182851e813b001c01180a5013a044a28fca63048911d633984c92b11045622a8461022a3232085c007184a042c1e284748217042c673451989ca193226fc3bb074e2ff2085cd311fa202b426f867905ee137c698810b20be0c44a94410b89be34c423a840b05f60c740858291156a1ca439284ed9d622b1a272c12f1935137e0038acf08eb137c6984139800e11d402580510271137e6d2810b04e202b409c83171169017e02f88370809136605d878323f5019e03389a4825b019c09644c380ce1faa241c06720a511d603386ca88e7019c37a40d180ce0342221c0670b75108603386328763019c1d843a580ce0e9219ec0670679033603380cc81e3019c078441f80ce29f2063c067018d10360338a608403019c10041dd80ce0772202c06714f509e60338278827f019c09f41fd80ce07f203bc06700ed080e033820287f7019c4a243d780ce1a5a1e7c06709bd0e76033885286e3019c4d8435d80ce19821aac06713510d4e033881286a3019c4d7434f80ce16b219dc0670a8d0ce603385388653019c272431580ce11d2181c06708e50be6033840c854f019c1eb42a580ce515212dc0670651092e033824a8493019c124424580ce091212bc35509760da2126c0670b29090e1bd829c841b05d43a180ba840b019c28c8027147107e603380d1061d0466553952881d34d4c3f28783269d036e1e18dae814f029c12b40a99c1e0eb46b640a7814e046406d80c301d1029e053820504b602a2053c0a9049a07e410680a70232036c0ecc2a312fa0762106c5f31ab902a612680a7012e07e4054820d000e046406d8bc7185a30545fd8c3107f60d64151820518463afc61785a70d8e0be41818c070f3e5634466899b0ebe315461340d7978e0eec64540a98f76035a053c0a703f202a4121821a84a30284aa640c380ce2bac06186750ba220f436a879508ea2b0c153913d27c9090e06d81190142174206bc1f904a2035c12182a503f20e9c6d842a583f20a941f580071b0e0eec60342fb8e9a1d2c30842a581b604648bd81f9054a0fac6c383551b350a961f58b72848708146ab83eb1ae5035e0fc811901b6090c1268257040a45ec06b8b69054a001c5fd42a584ae081412dc1f9035204ca12bc1f904a302a410d424f982a001c5bc424d83f202a41d583a71829090e1e781f907ed081608c80db05461dbc4be871103b2029a0fcc11901b6480c1f280a903f20fc4b2789fb07de090cb27820513f609341e18d9c849b593c1e18d712e6232fcb0d420599020eb465241f9815208141f880db0232029c49985d103f108161f880db0232480c4fd8c31246a30ac12d80a683f3046406d920328b20f0c6b841d982162bacae982a305f60c146eb87590f0d065e1d38bfa81d3036c05380e9023104ce1dd8548814f029c1f780a701b6103c08c9203015204cc4fd88170232036c053920307ca0fc40cb8b691ade355c6b98ddd1901065e09980a90232036c053920307ca0fc44fd8197096630f4a8496390622318a0cbc3b7151504ce05383f107ca103c05484d9026630b46188c07178e37746154133814e036c08c920302660eac6404133814e0fc406d83e509b2103c08c9203075635bc6ab8d6d1bba35ca06bcd5d06aa35ba053c0a901ae036c0cb88110232574c09980a70f0d065e08c80db15d6065c15195d32baa))))) (q (q (q (ReplayFast.packedGroup 6 0x3c39a87fb0fee16942d0858f007e37fc0538e0d1c22110409b90bd0de618044cb4137806604c402085a70b4a181ca18899711c2350c09b9082807f163c2428633099215b40f3800d006604c402085a70b4a12842a8803f0c0e50c4470884d1a86002c21d8f2f2a0e423a01fc00d0262108c007873500061fec3fb87f10b423d3c84f87b1007e391472486f112f21f1a006c00f001a088619c822b0442374c393891128e10886007800d0e4e10e4a38400d86720ab411581690c66003c2d385a10b0637a46fa8221001a1f4c2b5823b08a2437c258400d82d208ac15683390b4237d411085a71bd2160c319859d08a20032110c5a1001e1cd43fb822704421fc4b7389f31c22435c65043398b46168470382ad8c66169c2d284c70a523792115c6330456131c11585a70b4a0ab40c0852d1bc90ab6007822b07ea14dc62782ac8457169c2d08de904560ce42c185a1276a35b219cc633094a128c00783392cfe156c2ae800f0b420cec1a986631c1d0ce631984a10b06168419c85270eda383c1db853118550ce62d08583033a30ac1db852f1c1d0c5e30c87db0e0a1afa162c4510c6508ae319800f0b4a16849b7822b186a1a0c00b82c50942131c7cb8dfe858b12342ef849e8457003c319936f0e3a0c5c00b822b0e5251c416285a70b4214bc29885291c5e0f0c61c42c5801e4dbc39486330e3a0c5c00b822b28e21de40ad85a10946131c298852f06721d4c41d869a8457168c2d285a12cae08ac25084c705890c5e38e888d12420fb465542d98e3a1ca41f59240858b3e5c727422b801e169c2d185a50b4212447168e250a5656e209bc00b1d9104d60f885851286239c2134131826208ac09a8f2b026e0b14220905708d2119c75080cb20e623dc43485aa858b121429481378456160c2d385a5098e379209ac45b045504c6007813500661144007813129c2415a098c00f026204d6a708a148263003c09881350c260b6447b88a1058a41e409b870320ba1f9c7ab42d989fa0b62162c131058a0b662358ea0858b04c4007803500ca13f447b88691ff604847f6808f1ed60b0e15d94e2826f23c447e848106323f3a09ac131026a02b409b80a120f104de8399513109a257c47b88a10c5a17f409b8f6b05b2396209bd073001e17541628ffa826b04c4839951311e223f409a905d109a257c3168ea1026e12f483c4137801e1a3c11f8be30b020284246800707ea131209ac5a7090259047e7831920f104c6a70800e8197544c27e8ebc80a71c840aa84ee807f16c47254033814e3b82007c03f08b6003c2c680331dd60c741c38f6a8067014c019800f0b1a142c77f831d070e3e1a029c135026200cc029803b0716032c16187a9026d0b0e0198053026a00ec1c58131019616a416190f0826f1634305842b11c223b42d48381217a120418b8fe8819700cc02981350076163421685a90b1a3d141c08f4e80a704c4019800f0b5216342d185a11dd641e483687c50c2a41740658137127e161c0f385f501ee014c7954137909a00fc09a84fd08a2415a09ac13508223a8209ac033007e163409a850b0b6d04d609a8131006616a409b90f11d6e114c7a2831d1f0e011c161c2c30f5242c2229c033007e16340228453212616cc23590ec882311a401f4137826a04dc18e803f027311a47454137807e16a42c68047070211a476141358b1a182c019800f0b523c2477f850b1cf6250c7544131826204d400780ad1d0104d609a803e826300cc2848411007e003c7758f2b026204dc09c4411800e003c2c684790822142c28285991dfe4364280c05104222a72208c03b007e16341c08451212613f49e284108703182c1c044798b523d3c2d4803f001e3c2402881310106001c23c90e12af62a7223cc91b0b1910b6280842d08f114261c4858c88f300fc2d484788a0313f49e293ae88f3114484f442d8b1a182c21588e7128600fc73d8451212504d609a80a71d2d0e2e2c6860b001e16a47848eff0703162473d428d88ce41ca029c05307163daa019c03f00660a340968f2b0b1a0e2c18e8f6a80670a3401f8033025b0144109847312e500ce146803f08d200fc2c6842d123200cc2288478806716342168919007e17040198381025a3d021c0c511275e0e0428088e08067163401f85c10c1600cc28887a48a03213427e8eb280673a1479a803309f911e601f85c10b521634797908f213e14441c082c3210510b601d80451d090a360078eeb051a3b3c00780450b1a144401f84511de216cc2338f048703168c2d085511c790b0ebad8478851b003c161828d1da90b0e007803f0b1a193477d85052a5a247c47782c31d0213f42f142c3842a07040c0428d870e163201fc00f0b5216344fa89f70c0a00fc14682c313da0e0450a8511143210760288eba8703163400789f7007e16d44fe838b1432084c00789f7051a00fc02a858d0b5227d430282c313da11cc53842c38a0a142450a8a1900aa11842da84630896084c50889fd1426279423982db00ca13149eb428d807e003c4fb858d051a285402a85b513fa0e2c50c8213111a1072146c03f0b1a16a44fa8605001e27dc2d1828d13fa011c16189ed08562384476847913de15446f942c38b4654b4b9f838b13de28641c080cb12722814003802c851b003c18e89f6807f16342d489f5001e27dc506828d007e) (ReplayFast.packedGroup 6 0x103c65042c7863254a214dd2eb05c64552144c5e90e4a0cdc15c420380ae49041fa8184817b159c0c3892b084901f644784df06962242039c46900fa19dcaf94071ad4a01cc038407d847e19cc0da883d012e1c24369845b08d203bc5a880bd2d4a01f410140bd80f202f2143c7950f7e1dbc534426f814e2aca102c8a51611071e57183f682c30924212813e824f049c40e415f854e2f32038c07104050516028815b072a175a08ecbaf164d046e08e82d30e523dd4144811b028a0d540af81a3150d05163ea87df05a6047408d831d000e025c0a2844d02720e6c3bb8eed188e02b41a1823717cd05163ef87e9023a3514169811b063a3e8c0038097015a05142ef86130e9a11bc29e81c7280e0bc457e41458e520a2455380ad273a20440038eed074605143c8821a828b0bdc53c411b823a046cb4394de8237029c08e800707ea060408d87291eea1fa43f387bb028a05840c3803f2402139401e91fd23d246448f88607118d05861f593c2828b1ca47ba87e92a3225843f4811d07ea001c0c087291eea54640b0411d823a1f9c1f587e91e1e4f0c38e82c7055a0fd40a28325240207f60538161807e14620a2c11d0e520fac1ba801902be0fc4169862106220a4cae9814504d2086a0a2c2890e521f9c3ef82c70c420fac1ba801905260a1c08e802107e20fd416987d50baa29941cd82e70bf204e436b82050636051413b411d8fce1ca41f583750032057c01387e91e1e1c7416382d30fbe0a243dd829b03fa09bc0b0862105260a1c3ba8317073604e409f86d7014e047218bc4c30745058616987e7055a1f543ef872907d60dd414d81fd062e009c144832502c2564c2ef8420862f1ca41f58375004e1f9c4be85c907360c942a7813885371f543ef87291eea0b4c1f5837502be1fa49e1871d058e08cc2f88321062e029c14d803f08da0c440e6906b19cd0c861f5871d0faa1f9c3ef872905a60ab42f8837502be009c3f482890642113419c967b0b36058219cc3eb0e3a02bc2f843219022564c2a5960706490c6e2e28276862f0e6c19b4287850e037a169c3eb1f3d04d60538134858f1ca41f5837500322402162ce31077a0d1a156c3eb0e520fd4b4d429b9f720e8a146ca650569099eaf09250846b025c0118a80845b240400c8376835f0c9c0d78aa684571f443ed83b10819000e001823480c3000c03042278006517a0c7c003031d088600193628427000cb384207800608b20f9c00310b5076e001899a83a3000c4ac41398fbe1f541244137a3ea087c8aa92d72d221e040e84135807e2962098c4b306bd047626a84ac82271d6c54b40cb84c60864614823b013a522a033c17b0225014e9e1863e809f066c089403f963e11f4840403387ea0602007c6d518a2317c077400da3921bac8e540058fa2019a001c137000a000c4f2800d08b6415a006c11d000a000c7b889e5001a003c849812d0065003e0028003023a3dc40078033870a3cba007c00f044200140019099007e04747b882db00a6423a001c03f01060474001845113fa2b842258a150066013c4f6805389fe39b2027c00f137e0e1450c403388a2284401f844b142a04744fe8003001e00cc4f68523137e13e41034033806628641bc8134807f00140298ea508a2284a019c50729fe2652002c633026200140199069202200fc7c0860f05a611a4759403f800a00cc8088633007e43842348eb309fa21344af95bd08ce437201fc321001900ce09880330c66014c75084fd11ee217447888fd007e41e4426895f1ff656f4146403f8262003c393800d1ff60c6c7e782c709023ea482e82852d4e1a3c027855b062e2992019c63308d200fc019800f0e4e00343aa879101963af447b803b10d204e4b5781d1035214047a54139801a0aec25a85ac807f00cc00787270c9618043169513109a257c0298755007e1dec2d68656823b0c74006405388d218ca01fc00d001e1d5425a877b0576195a019c633001e17ec3098621023a213447086a5131a04e2002c131000a00cc01f8f2a806700cca7b891f11de0014029411d88d2032a019c005142a0034007803f0066140c08e906c80a7076c50a403f800a285426b8431001a04b401f8053123e23bc0edc4fd0b7500fe0b4800f0b4616942d0903126de056c38e8f97007e595c29b8e4e8263003c7d1800c807f003455e8033801a003c7d18f2a800b001427f8507006600fc0294033806604c427e884d11c2314a09ac00d140a0a6c5064131801a089c0288131025a084c4468a048263003c87690450c2607ca019c1310066003402481c108d224845024131801a284c742812d1d6d00ce2348a18800b0014470884d006500162d185a5007e13a427380050b9a10aa01fc91f11de00cea89803309fa032c2338a12806711a42368a10801b18cc01f85c1045600cc09880410b46168413381db026a18cc00684511e5d076e006863303b60ab42338f4a855b00cc09880410b46168409a422b826208ac2868267858a424c09b81db21d908ae00682c51e5e076c113c1371e95076e0988601006601042d88428826f119c319403f826e00fc11e800e826f00fc01985a1014e328409b81f1202d04de053800d1e4100fe00685a30b4a168401f8e071bfe076c774821904ce14bc34d403f890a18cc2c085a30b42381c2428633099215b40f381310066)) (q (ReplayFast.packedGroup 6 0x187c278429ba5d6087c96480690536492a165c21d23ea1184a7a924b065a2ffa14dcae11cd90876398817f068a1c9c31094450eaa1e44183417f82fe23640bf92ef25ce087c8aa821d23ea015c2da92c90a0a01a4975861706fa4aec4908293072606a415d9659250d08761a2817fa5ce05fc10e829b23ea141c2da92c88537538410f829b00d24baa10ec17f25ce1cc48fa821d053711843c892c909fe50fc974421da49602c496480590c3e0d24b19821c82ff0b6410f915502fe0a6c1658791250e0cdc3949696866f0aec310949b1356017a16cc2d9066e47d21a4c53b06f2248495d4337a9c20cb6183879114be1c8c3948753006655641f88882860f4b2410f92eb00d202c216cc2d90f225a5c394835e85b3087c97582d900d22aea16cc5b50e61087e231821f23ea0d7c10f91f508da4b241aa80b0843f02b40e080010576008c23192c908da115c975821f05b24bbc058831d0c4246b40c0859107de130c020832d02850b661be836d257502c621995e12495026e315822080d301a4325846f2592026c8fa80b125de1414973815796064aec1be92ee8163015c14194e3137e188416c818309864b9c013802102b2055c54b84ff05ea5aac97480b107ea27e43ee8181037e0cda058c7570ea61c9429780b10675026e325846f2592144428392ef25ce263c0b3835e80d301a403dd1f506aa0d7a034c64b08de4554964899500d24a1c323807f11c62144473897511c2247414d828300ae0d2497789bf0c424b9c16c84c325765a2c79485170a7e060c0138157054a01ec04d8307091d060e0c2818307ea32aa1a4c78326ea0df41a492bb22424ba21b6c38923ea056c61b435f86f64aea1aac3450e52046c92043498f8a0c7c9764343815a5222199cd19290605aa142c36d0c3509e64c2825319250936025818480bf18f4142827900bd085e0d7938881ef0d2489240e9851a0732062c04d08c604f2046c04d08c20ee4385404d88c6118402685b5081e14d429b82f715f90136046805501d25cbc062804d042e11ea062c08d01d25cbc9d680550aa6085cb3680f70b3a51bc06283f10a6209dc126404d809a156410b87c8809b008c02696cd2d4903a6230845b01d21c2c04680a081d3118418e82f7011a0ccc23d83f50896116c02a890108c208dc59788d101d10cce1aa831d0896116c0468461046e0ccc02a89010686084407b847309890d5623095f2868b0e249774343a98a16d41a288d106850d1602a83f50ba603dc4dc895717b1023618e800700aa240423082f7011a0fc45f58afc811b118411b805512020bdc22d8345000e025c2258355181e0234086905f27da2bf21aac0f308c208dc02a890105ee116c1a2844b11a21674074434588c216d411b82f7081e14d40038be6868748941c49352867345d424a9170866719247a38b2e86430e1c43e431baab6067e0cf8554862f0c8c75842d385a630ba16dd63907b90afe27b800084eb14cca3742238c12158a0f0ce9b2c5906ae90489e083130b6c0d54047808200ec023910a82e3048c3048e592b46227c00587148297133c29e407793ae01dc10d4143851e0b945688bf8826b4c0c3c192fe81034ed42238643073d01e611f870a80ef08fc41e831b062e1c2cb2f94cd0e1201cc3678077174601e42c894ef051e044a03cc317063601dc4db8097004620f438486d30d821cd438580730966533483d89d707ea4f2c1118bbd02960a54145829124820a3c15f8727138e050c0f08189185215b4b67847100f202045528b1d0776307c6938dc11b2236d420081710a365984484890f118a22ec1c683d1066502062dc8947120a02045a68ab72c05020641983bb10de580c3cf8c091cd62c5203cc27514b24fbc0404077862e1c2c18d8223062e26dc41e8709299a521c8218079063641ec65b959f07ea4904393870b13ae01dc25993cb08b604d218dc9d7062e025c01183f500020c6c41e823f0e16597c83d85ed136e53343848073075e1b3c9d8872924822a0430f80ef051a007ca77431b93ae2bf218bc67713ae19cc57e42f398422f941e48ce285e3305c1d58d5e836b025c050867303690b4e04b877b0816144c57e42a78cee202c1794251a91e37e206bc09704a1001626486d3012e02844c54003854e322c002877b01ae2f1c00183c118cd0a9e1de800481af0f0c002c00519020a9c1d58bc6800b0a9c5e380d7000a0efc633400585a600146518ca5014e593c9018b2d18ee02543648947281e264c14a8bd281af035c153c53b194900166528005054e32643698474854f001404b8b2d05a6329405384b7054e020c1788c671c3619dc18b82f50466251c14a940f237231dc7e685d085e3025c596808905e10a9e00282a705e3599c5e342a7994a001404b8b2d05a612dc12f80a7283221d4a0781a5129a0c5c63382f1190206a470d8c67107a282c0538231046609a40a18295237231dc36a950b089a0a9c0008699158a0d1218bc2d3012e2cb412f8ca5100a0ffc65342f19c3609b41da8bc6800b0bc464c8c8b05a6329450580a70ce6105c002881b2919001656d86b10d6e17a40028bac85e3025c59682d3096e322c053836885a7328429a8ca480073294b338531193a1d7c651882905a60fc46539467075a0f94400880319023224aea879f000631da169d6671946001c596894f012a) (q (ReplayFast.packedGroup 6 0x9845cf832b1b890986130825f170d0cae6988bab1c4226ca18dc7470f8a43345d58a431b89093e1de873d000e008c1548ab10166075c0b481e7020a36940d4857b124e097c12741058d3e10dc6a140f78a6e0c6c003868507ea070403382ed052a0c1c1518c7b055203340118ab1016605e40bd804f0222033c0d080f90ea6075c0f38531020a38bc6ec8d4b0656209ca0788d501ed041668a83bd15462a7c6938db51b961d7c08285fb085e0f8a082c68d020a0ce48be8d4308b645ba082c6cd0242048c4c98105116e22e43ce879913122434aeb878486371d1c4d683bd1c8d06863a981d7057614dc0d4831b06421d1c0d0431b8ea6075c15d81690a6e001c0d482d3065a0cdc3a3831b2386474c88d91a504c259a420a862d0bfa024c13f8b8716a627c4430877f0dd60f9c082433797560ef45be432d8ea605a412f831b1a620c843e294e712a6237407b873d1b890c8634691c323a6446c8e280650bfa07dc0f091c108b651a218dc7470af6470c8e9911b124e01942fe81f6860f0bb40e083f50ea614dc0038fbd1106138c18d8c7b042a0c1a18dc877074e0ef46c243078e8e2c82033c53105da06e40bc817b000e008c03f8067297d0bb60e081d705e9019e0888066858b00a414d83ad2c6d075e33c86770c9614dc00381b908ce14c422a819907ea0fbc0eb82c511162d5c5ae8b6117661d1c2bd8a25077a1d7c3c283472e3d0b16162802883af05e40bd8263000e008c08883288333001c011819903ad0b662d5946b212d0b4e4198ad8825f1784097411995d604620bec5ff130d026611d817c80e302640384241812e144a078c24101e104de04b81368597204456542b9814e280a141c28308850a7e41a857681a70f5c0694101961e0402121c05108e503c611880f0845b0df41c491d8843f090c05d412f8bde1ca44ee41259086025c092410d814e04340978c2b043e3054116963f291908b6097822d0572099414f80a7043e3054097836918550ae658c8c2d043e305412b8c2a843f087c138829f07de000c0978c2b021a101c618429f825e30ac11684b3053e2b4a10fc3e5180e0434618812f185608b4351961907de000a097c535025e000c08682dc825f04bc1f78c14825f14d41de8c2e821b087c08683eb180d043629a83f51856000c12a81cb045a30b441780a7184a15f4097938313b2502425986a315ce235c056810d2a4e4fb460a422d845a0fc415c8c2b012e144c29a86da857308b41f780971632097c618822d000658fc52089471292232ca0483e5180e15ccb298383296108b61168c2b182a029c61282b929ae30c215cc22d184a30ac60a80a707ea52d4001422d982a14d416941b7814e2114501415f814e053e22d8028827f029c0db40c588c2030643c80a708b600a438580c1018a118c2da82f702bd031629b8463018221e422d870b014e00a400d85b5099a0bdc597840f15f9030622d80c48037116c00d40bd8bce0f5c269408d8dee030200dc5b501621184026844b08c614ec2978535011a54e415c8d6720b2053c408880320be187c480822d002e006c09f8acd0b3a02f215cc09715ce0eecb27899e811b023429a853b01621a8c1df8bd7165d0a6e5b48d6d097635ba137d5e1259d09a605384690051094627184bb03f5065e7d883bb077a3172099c5490266065a051c0a304a20fbc0bd821a84a3028c1f782510cf205ec184425182f6012c02b82f70611087e1f8821a82bf08dc59740a3830214dc0288057043e060400380a1064a0fac0538019002e028c3f487e304162f340af836f0e5a153caa240a38006015c10f83f1014e012c02c826901460aec33c826f086a09442be83bd1b49028e10f818107e2028a134c2f7046e2954550421f843e02840038180843f0164053805100ae012c00c80170302087cb3384f704d1087e0c080590096015c10f859d00a20a6c192801b002a0fdc2af81c705fa0f8415c95592972277440087730ea6189432c828c85730ac415c82f70bd2196214dc2ed0682234413742698ea60c941058ae3179a071c1b785ef0bc209b49fc830f120e57b467d8af284170c841059252843f14dc0c0421d90fe330a0eec8411e0211341ef81dc82c3128c0b04203808e23048988035233505fe056893682bb0c6c134415784e2501caa7939d1db63bb4a6d880107420c0a09bc6d50da6429a05ac0b50a35043e3cf96088163029c014407b821e5aa2014c029057604dc03d8461144501ee09b807b016205fa09bc13700f701ec619413782fe01a4977813709f20a6a09bc17f00ae14c4b44406982ba1c9c101402982fe08740148461259201a4974850b026e4bba034c06902fe10740ab821f089d055e0bf8029026e4bbc0ab873305370df495d4157a5da01a40148461259205fc10f915528e2520c7c285310a7e4b845388a0106c646b209bc7912d3101a60148461259208740bf91f5217e1444b5192ee805300a409b8069249647d40bf852309f21c1a034c13725d6087c2258068826f00a4975821f22aa30cc0ab82e3026d055e8fa821d25de51145ad4137805230cc10f817f0c4204dc28b968106ed00a60bf80290163492c05882d9259100a6a71802902ae05fa014d4e325de4bac10f85ff00ae05fc8aa92d70052145c4929470843b0b2c14d9445043a47d4165829b02fe492c16cc38725de) (ReplayFast.packedGroup 6 0x41636480a728665c6425d80fd128e192c0af8b01281e158414b81e8800b06d40bd840f1bea0fc46fd882502c6029c04b8677000a12fc5c68de3020a34c20dac17b03de34c40ed8df708ee06d4388888283b736940f2810d03b6236c4a785371bea001c04a8b8c83df05ec0f2810d015e369405381db11b623544a7940f03de035c15384c9052a46e46f141ef8a6e37d40038b8d012a37da0edc0a72a4e076a0f2c3bb1b49076e29b8df482f707940bd8535021a339c0ed83c51b49077e2ce808d22ad076e00081ef03b637ec1fa80a703bd076e0bd964f171a21046fa81ef014e20940ed81ff005213243de8de283df05ec67381e5021a02245c681ef2c9e36920f7cce703de079629d817a8343599c0f2417b99ce07e404b8b8d02f607d4044810d2cce06820facdf9014e00a42678df5105613246f180970f7a2e320bdc1f902f607fc29b81f483ff12cc04b8a1f047e4e820fac1f519cd07e60d08ce703ea001c0ed83f11bf505ee673817b03ea001c0d081db107637ea0fac1e51bf107be1e2810c83cb0f2c086417b9bf2339c422817a834306846d241db83b62e3467380a709ee0afc086808907de077e2728181223d076e2078b0b171a37dc6fa8df90f76029c3a487f883af24dc05841d58c4232b20e8c537021906ae027824c824329cc8ac400da2f2048400641a199ce0f1c6fc4199a966502ca5b411d8ffa047459941798a6e14ec23080a7005206640bc81a11a321c9c01f41a18a7614dc0538029033205e40038461037206840ce9667058906862f085ef0bd2001c011812f035605aa0ceccc309c619dc62b963707660a6a0bcc0a70a6214ec230817928e25a5c0b54199800e37e459b86772cce339c0bdc3c71b4905e6053853b08c25a5c68c41778a6e599c3398677012e1bfa0b4c6770229058e03580a082170434075c3c32c6d0266ae98305040901ae0568831063e025c05685cb02c619f404c90ab058e0bdc497806b021603ac003815d899a0ae2035c5cb015a01ac0b4846e821712cc2f540eb8cfa172c0568007197e0f941f7831f05ee133419182390a89026633e85cb015a0c64003869f0c3a0bdc0bb84d102ba14bc04c8327116a400408584cd03ea023467682f3140e1cec3e7409982ee057429785cb015a1144268861d05ee058c04b867d125e18a407582b3034e2ee4348877902f6212404c93e702f105ee1f2860c81d7057429785cb015a187417b80071b9e03aa0aec17709a2172c056861d05ee001c0ae853d2c9e001c1d7415d82ba05dc26884b30b9602b430e82f7012e19f44978319000e0c5c26682b904e222d420f4179856a0be41fb415d82ee11442e580ad0c3a0bdc04b867d03de001c191815d1de60e8c4008eed15f905de056956482d309cc1424163815a132cab2415b8f2253420a5c12f09c104fe0ad9733009e0612088c21f070e08b2082d3d9128e503c36687bd1326020c14a82a681ef264cae4832e81a312ec4e882291601029660882e105aa44e2039c0730295019e11f80730e15013e033804f000e028405240cd809a03ba052c2110649019e0bc817b04c6019c0ff80a480cf08540ff83f507d2098c0668c4f00cd03361f480a704c603342f78066819b0fa47ea804f02f214dc1318007004618c406684af09f60674068878a819b15940ef8f8880cf06e40fc404f842a05e4027944529ea5c34a71817b052617841f783e902c6019ca508311169e001c66183a9136e09d426e816a80cf05ec02782930bba05e41318d7d134607fc122404f87de013a02ecbad0d7a529a027c53b0a6e0fd40b48d1500ce06e40cc82ed052a05e40bd80070046017408280cd171234b46b482a9009e04446dd93d90d9a251ca07813e819b0ef40b4405d82d214c439e8177077a03dc29b83f502d2345403381b903320174176817902f6001c0118d271b961d7c27182a9009e075455880cd0222033c6da86cd034226449148dd1138a584c52384f90bde17844ee41a19a4e10040e882130f3a36446e889bb149e07920bbc1690e7a001c29b83f505da017403381b9033214c468a83bd02ee15ec0eb8b7f0ebe3ef40038b53080205e40bd80230552013c0ea8ab1019a04440678b7b0d9a06843e3898303b506863cb879d0f3e2e040d08b7083af01740b48531077a05dc2bd873d04be1f3a0bbc53707ea05a468a806703720664176817902f6001c01182471a6236f45be88830ebe097c154804f03aa2ac40668111019e05dc6d98eb50d9a251c0e8888704261e5c6df8d8b0343291c52789ba82d305e40bd853704c6001c0118329022206b40538e0f06d236ba07bc5371c8e0ef46e0405d85da019c0e083f50ea6075c15d817902f614dc003802303520c1c15182a918f62ac4066804f0166044406780f703420414169805d02d238cc5dd8de11aa612dc73141698e860c82082cddb077a397a02ec0f7000e008c0bc817b060e0bb4154804f02220a8c14a83f50a6e0b4c02e8e33177637846a98c6527b1017600383f505da0c1c011817902f60aa402780f70a6e0b4c0d08ab1019e02cc0cd875303ae05a40f383bd0e862e24298825f020a249c2b68575095e01720d0ce4d077a371a07bc00700460bb418382a9156205ec02780cf02f2044405981c1019a31ec151829500ce0fd43a981d702d214dc0f381a101ee0b4c127831b020a)))) (q (q (ReplayFast.packedGroup 6 0x4f200ec3d50b7900662338007005a0064108801d02ee00b600c880910021344056800700620bd41ec802d04ca03ccabd90011d620424181864514dd00b602980ad0032202440083d9005a0bd4148872d07360d7430890c280a700b418e802d003220240298211015a13b2018c02d00322044404880100a60cec1b8402d815a0bdc00c8211000e05dc00ec76f075d0066029806b015a00b400e957b2002041c02e80311ca202b4016801900ba3ac403593ab003a55ec08390010062014c26885931256313c21280a30ad5017602984d10032001c02e8efd0b26116c0538bdf00090176056802d1de6006402e87ff00a6134404b8211109214bc00396cf09f20e84099405d88ce1e5402e40318bbe1884a77401d80321344029859c803300b40038019003a029c03e81810006014c003810d014e134403687ef006101f603580ad1d623bcc029821108b61344003809704ca55ec80084830432041ca778157000a05ac3108ed30811007600c80ad003a55ec08380a2803b007403e811101da03540bb821100a60fdc26581a30a5e29b206ac01901aa028a076c01d00fa02b40168053042201ac22d83250abe03b43128e7f0cde014c10884d1012e2124265833c822301ac22d8671294d01f600e80ad0c26188417b802d003a188403580530422071c0568ef3000e151a00ec07d2402035400e85e9003202b40168eb11de6014c10884d1012e04443088bbf061e521425487b927ce2b1c4698848822301f406a801d0422001c1d78019015a00b477989e107460abc1ed830e80fb0074016806b064a084402983f700fa26ec2548019015a3bcc5df8293002e028e265848c80fb0074016806b064a0064003848f002e131414980a300ba02b475880530422199403e87bf158d028e0298915003b0064035802d275602b47588053042217e40518727003a480466040a3803200b4029821100d6001c0c080a3038e0442051c007030201ac9d580ad1d62014c10884d106220fdc3d992090f6a01f2036c053042202b40ff83f68063073c5ac40198bde02b40168eb100a601ac268800700da0c2c457832507d2514400c87ef014e04340e79157036247e200cc019005a01ac036830b064a0a3c0568eb1115e4eac05184872cae12a40b38030814700b42f7806d06161edc0568eb1115e001c035832528a2014c268809704220f5c4248693067601f622d89610b160012036c5ef0bbe179c035802d275602b475880530422116c003806d064a0fdc13282192482055c00e80a706660012036c5ef0bbe006430880530422134404b8695061a5654124884906221d9200cc5df00a6001c00c94250146029c6278921041500662ef802d00a6084403580ad03fe0bf414983f7003200542f785df0bce02b40168eb11de60c2c45781192bca0dca016c31d000e01b4053802c80db0c7410884d1015a12cc003800f05ee0572029c06d0422001c57e80530e961d3403e81af00da0844003811b017b0ebc40893b10c820bfa03ec0530f1204e4029406d800e014c10880ad00da01f433c82f5017a11941558132817b014c03e80ad282619e417a82fb023602f40cf959e817b014c03e82fb015a521404b94130cf2045441a806d099650043a582f505ee0664370874d07ea0a9400f831d000e060422d84d1015a3ac405e87c902b50666078837709f2008415241158a5e01f600380ad282601b4029821117f2067c08d83a080db001c0368211043501b63c4805280bb08440e24053800e0fd40c0821100d6116c05683eb00ba2bf45fc85f72826067c02994952852162a029c007042201745fc8afd03b202b4a09819f0bee0fac1fa818108b61344537839d074201b4029405d80ba119c3a0405d899608a43ec856d07d6001c1fa821100d6116c26880ad0966025c08a8c01059e0ebc33c941305ee1d84a53805d20be0c443b486110d3a11c411293ef00fa0d2c0cc83bb17d1089608a8b49128e2414417888f05e208944ec422980d6119c14f41a38912122c2ef8a98833f068c0cf40d381a6194a10fd1fd042b0e14928421187de4014b27800705ba000a102c08d0b3a2672076c0ed020e4f7c15041ff84ca55ec079823b04310296052964a83fb109438c417b82f624820fcc35704fa22f20fac04f048507be07e834d160106761c4837d23dd05e618a924082b730640fe415781465a22065c04f019500b639c802d0415045608a8bc5074e2f0208ac3bb075631fa075c2511f79003e23684670f22184c007866701d60714b1981568217103c10d40eb8046003c33b81ef08ce1e44309811501d62154b1b810b02960eb414d410b8f2219dc08540eb822a103c655810d0f22003c33b80eb03dd04563c8821b004607bc3c886130a6e052c0ce400f88ce1e4408a800f02f22bf2007c00f0f2205dc011822b08da1184233861302b603bc51a9633272a314427086da82ef001c36d415b8f22184c28f926f0c7604e208ac7e9001f045423684610f22184c0ad874f087e210c0078314822b1e440f7846702b6025c08a81ad0c920f2c0bb810c83df029c233802883af13540eb41e5812e008c56e825a83b72b3409c41b5809e51d20bdc04f1119057e31783f8820b116c06b400582c605ec0da83f107de103c6fd808d0b3a000c6fa80051bee100c5c69433020a251c69888cb24060f946b58dcd1b2d) (q (ReplayFast.packedGroup 6 0x36bc2988da70ebe36ac074807d1b5a20bc12f85bf128e017c69080a71b620e5c1688569003a1b9410995cf1b0d00ae0428005015a00aa042c08503d9008e6d780e91b5601f412f904107fe16e46d68db10ada008c13e87af0add02160428247022e02c2042c05f1a420d64099405f848e36b40748dab15122a3405380bd021a1b2407e840104be4104133820f122604ac4a38953010a021ca07943713261a0405b805f017e032c070405f831e07cc704805f1151032e07e80ca817b36b436480e901fa36ac417824704be2a2454680a703524104133820f122604ac4a393f30bfa503c4659437132618bc03180bc8197072c0e480f6817b1a0405b8035012220e442f938f12aa0d9418040ad848e09a203ec93502d208aa015cdab01d214ec6d7807d1b4605a46d6802b012901f607484b70ef63ad4015c949073250240cd81b5000600ac275405d80ba032c023c23d12760aec02a845108d2003c37184350006001410d8ab90afa052c0ba92112436188491880470f4101763a98837030201740de81ab049604dc202844480bb1e9c9dc8753106e004403e805d056901f60c0883704ee19dcad0851d111a0b2a00bc00f07e2005c03e82f70e961d343ea833b023606bc29d80bc802f16d43a6801705261d2c1fa883502361f54056818127722f24a5c8251196102b63a680170faa0a4c011807d0fd200143a587890272076c0d794852802029c056803f0a56269a00bc78903b604e43ea80170fd21d2ca5681a30a5e269a0d1c7e900b6029c02b803f000901f603e833b2d0e1fa400283f50a5e14ec3978181014e00fa03ec4690e9a1d2c0d182350a6a01f2011c74b0e9a08d40f28163004501be166806e81a70f5c069428382c6242a13ec163279d09e6af6827782c6564213ac16320f509ce0b185ec84e30d3c1444143815e050a0b0c16107f5090e04183308263058c09841cf822e00a2095c4bb1ee604aa09fc1cf130a04fc121426789763dda132c4a3094d098636f948684bb058c25f425b8e4a1efa129c1630b8d05a6264816884a306bc19d424f82c62a120b4c16900f109360e2953e840315447c297070bde14942ed8c43118608041a984c4827f097409f424982823f5a0fec26725a103661748c828047008c06c41db8046076a029c02300a50176011805c81d7008c0fe4007800e03aa123c0070bc904be011812e8297008c0a5416180460582121c00704f104c60038130847f001c37f423b8046130a08ec007023908e600383a4845b001c2a6422b800e315a063c007018d08a600387f4844b008c25542198046134a0d6c007035908460038648840f001c49b41ff800e2cba0fcc007147d0766011889283af001caaa41cf800e094a0e3c0072dd5071600396a48347008c432419f800e59b20ccc0072c6d06360118a6a8317001c13b417f800e2cfa0bbc007167905b60038b6482cf001c5bb415d800e2d8a0adc00716a9055e0038b28828b001c59a413f800e2cc209ec007176d04ee0038b6c824b001c5af4119800e2e5208bc00709a903d60038b7281d3001c5bc40df800e2e62056c00703ad008e01180078422001a00ccae707861d9a003c019015a001c1848117043500c61fe803081b320f406f406d97ba01b206ac05702f5022e05c8fc303ce19fc47088e511da25b423f8e410a7e5d22037c39100de022a04bc07919d501ce20994f90b2901561f880550cee0fd441b8097004601ccb528f19024a2b2429b828d000203ba039c31d00aa20dc0b1816d07ea015404b96a50cee54fc039883702c60af2039c0970cee19cc039846b0dfe02c2039c677012e03bc1a0845d0c9202c202ac0730fd20152039c07302c626e40338e0307ea0c7406a80af2819035604b966d244e1ce2039c163106e53341fa80972d4a01cc0b1907b01d101ce0b1809701b201542b68837299a1cac03c84b3099e029c67480f5167d015602a8677106e058c04b907b00f2597c9e7831d055a03549da955900e5015607980970046058c1fa96a5023203bc02a890109e9046641b816302761f5408c828c8277025c011816309e9046600794cc822b066c07981b48223058cb2f4109a5a61f1496641078276323a07dc63f1105018605b860700c2350a079c46d08d201e2076c5370482000206ac1632b2219dc83d8cb68197003c03c40a38f9a56e4141405980b204fa04cd2f9259a455c01d80988143032c03b4099a5b21e84966407d814e05fc014406d80da2134470895f28624b74b4792fe80db01b4a1888e310a201f4945968f250901f6ba9815f25b501b696e9753251901ae29d80b10ef601b496792c50c5a01ac237800105ca0aec941806f00fa46a404c89e725a2195c37486a701f6257c94f92c7109a1eb204cc6b508dd01f618e806b80f201b496792c50c5a02c43bd841b248e133432b895f12ca2134433806b22a20bdc032962d007233ac25c808e80d701b496792c500d647c4266924701620bbc05680a125a239e48d48379028a4ada036c46f0002035c23780ad0a6a02c449b80b10a6a11bc00080ad02c638dc00282bb2c7201b420583ef06ce316c0c08bcf23d6484c90a81f923ce0d0c541832480db2d7458883bb18ad01ae1c2924680bf062c0c6885680bb1b5402f831515865332029c28f05220a8c04c40318396081a016c73d0ae5006618e80ad0032) (ReplayFast.packedGroup 6 0x226c428889d12da227c433889911da003c30492cf0dca00e4963867f044600bc35986ad03ce158429f87bb1d4500e600792cf1fee12cc238803908a24b1201cc84d04f60194b4996af2c5a31240c881b301fe02d424d4033803e150401286090516443c8da800f041246c417b8aa919d61ba4014845b1cde46a2012c03324a2016c012915b00960de40bd92c08067016c012915b006607041a14033804a456c231805b063a46cc9688041251a0704236800125fe07340af877b026a188411d836b0b22050a012c05b008e538401c805b008e01a497a862100ba01643bd805725a200943aa875304760fd41f88033030a0dfc0dc81bf025e056427f82710fba4bea023c059008e04d202ec03901aa016a012c047039a4a3401c831d004a46ca02cc04725fe0164968803918a6238c42882e32d1e4b7418e91b308be1144093405980b6538402392ff05c64c0c2ff8039063a46cc01a804725fe116c093844b03a64b7201cc05b24a2017401c928d00ce0de402c92c080bb011c04180a500ba4b7422581fc80bb011c09a92510282020c052806500de1ae496840398106011c17b805d24a2050401c80a525fe33b403b92dd0c5a074c1fc812708b64b4203bc083008e0bdc02d93711b7240d4a84833503ba020c02382f700ba49440a080a508961144968812713860eec0bb406fa9c2016a033c05d2366011c04180a5004b009497f405d808e020c052804d03f9011e230864b00b6115496e8047057653d4230864b008e0b5c928405ba3fa019c8ad805b05c64bfc00783892605016e10f91fd00ce456c0d8803700b6017447588692d5e024c96e8451063a049a02dc05b08c24bfa02dc05b23fa019c8ad81b1006e112c96e96af10d2259c0be89012605019e236806f0002118c033805d00de494400082bb23fa23ac450824880df47f4057807708da14ec676813500de085203bd1fd08da59141c4930300df02bcb3d406785764b448fe846d25fe279c172928d08ae4b7403388a911d20172033c62f008a01bc4ad92c1071e4f8c97a85070856238c42883ad28c1017696891fd008a4ebc981800f25fe279c214405586a63bf2023d2ff00ca4b4400793030c163b141c39251063a18da012c62f006a018c4f3815325a1008e05387490ea6167404692fc803f007cb3380550ce600940798023003e211412e82870f1205a481a83f100ee031405386e329da09cc129807b040a07549d8401f80ce011c233801e808f009410e401f818a03cc0888023004a01e440186d10daa1b3c02e93b1003e011c0438afd050e07640ea4087814e021c0024047808e058c416408785be035431f812f0c42138203cc0c501e6044403b80a700ce12cc01284450fae20f40db823715fa14c4aac84f9000a52ac06a863e80ef133c033c02502d202c4033840f0422093c0d081ac80cf019c012830880cf05a405880250a6e14ec11f4047808e11a403c846d008f011c3398067008d01760128cbc808f011c02ac0250db5011e012804703ea522c02e804d01de0934012804703ea01340778db92916017405380550dc6071415885430b3a02340ef8c0b01310176012811504c60d4406640478daa032402380a700aa1d4c2f8950b06261ce2023c04f03ad0096079940d063a029c33b80f305ea035c2288677008e09741f98163020a007401289e701e6030c14184b305761b8c1518bf900ba013c3a98369012e383a023c0a701e6090433b8275054e011c02e83f500ee02840da804f04c65b3c07885e90c7101760b180d708b6114433b82bb0dc601ec1f88805088a017401585d30ada523421a405d87e2017203dc59d011a0262023c0f3054e090433b811104ea035c0b480ad00f60fd441b88050472034c00f80cf1962011c0c58245034e14f2023c0f3054e01ec41b867704ea044412080d702d208e400f8cb1071e034c1e7880507ea02b4a0680a7004a0aec0b186e303525564228853109f216d406a818713ce15b40438047012d021e40283f5004a0aec37181e312ce23241e6805d17be5234723407b81e6503404380bd107a02b40b480f3281a0a9c05380bf00f601dc050804f0aa216d43a980fa817b05a407982a70cee09d43eb94ad003e32c405e80bf822a01da05ec0f3010e5032056c0f3281a21141f894ed010d025e26c878322ba0b6496f408782d21abc05380f30482058c37185b50b3a023426d4025804a03b40b48677026209a4012c0a7018a19dc0b186e302d200948d892cf25fe456401a86fd13d219fc95386af25c5021622892da804b029c062867702c61b8c01292cf25fe45644f492a6810302049b8407d85ee08dc04b405f82d60012015c02b03a20072015c0db0a6a0072011c0c501dd00760118daf003a05ba011c01d0a7607b200ec0e9003a05a46d18dab00fa02c412f80a70046251c4a681a5283200ac041810d08b602146d7805f1a4209e4427405fa81e017a042c0e91b5601f400e80b108b605a46d180a704be008c4a681a52832020c4a3940f0186348402fd1b9052a03ba011c0e91b5601f475a8022805706a415d801d02d2368c0748dab00fa2a2454680a70a7614c40028daf1b4e20ac75a875f0f7a252c4a3894d125a503c0d295b1006a00ac690959b237202dc0318193107100ae29d801d0cee04447718398803b03a46d5807d014e073c01580850a76))) (q (ReplayFast.packedGroup 6 0xa400592ce801300ec00485350a6e008c2e080010026103c18e91b10b86071a01dc001002600242e0802f8046058c11b804c802700242e0802902c6007420785370a6a00e2004c02302c600940178001063a03540098029001200ec06285fd000a015421180c708de238c472807f10a225b435586a90b9e194432a873b0576538c040915d048603ca02ac055018246a202ac00100aa03048a84055818a03ba01dc163005e0c7400980290002008c01291b10b86002c06092ce80170c748d8800122b2181c14c800b01ce0efc7624013805e16d406a831d0002058c01280230026456496791b1257e00ec30380c700fa2384971884d08a2011c100800525b6124c25192f30a0a019421e93010832189c31080a30f121e3c0598160802700bc2da84510026011c2ab84a500a9004e0b189e7005e0c74000802501c6004c05c80c711c2022c42691532c5a4b5205cd2c722a246a4962867f01720782009c0e302c6279c01780d5063a000401280c91fee4b1c8a891a9258a4adc33f8035017218b4032849709320a04070886b12d25b5c7e193bd0d5a047c0f386e70f76165c29f86b312062164009889502a2053438f871b044d038614080650c5a21344aa84192d261c4c965851728e10326017831d0002058c01280c711c6022c428915325aa18b403280c925ca538c15d86b90cad0326000817d22a5031e2ca898d221d022e0b180250cfe035418e800111c22394426896d1c821eec03e910f234e46ac140862d2d26255428b87130e2e1c849209471239d01f647588730082022a017c163004a008c000807d08b604b4228802f2492493c8969247233201942ca88e1109a2544249804680fb00040b18023005201f411b80c5009b493c017804d01c103160b1801c8163011c014409f80020bda03ac3e5199d01c61a686c9117225fc4c986f9052a192c036c00105e901ae2ce803e80bf15f439b8783093a3f6436193be809330bc02483ab03d6321202ec0c9077607e2024c81718b10076377805c800309a402f80c5000202bc024845708d204340358163064a0eec16d83e5003901ae02f8001015e09a4024845708d2118c23682e5021a029c062849302c60aec1dd83c3003a02f41f7806b030201b202fc535000202bc08540018002017c134853b0a6e0f0405e405f84d20bac061404988d202c4024840f009214dc02f4049809201d405e8071037602bc0e180c701860fbc1e3801c80e301d405e80c508ae11a4038810d0792007203ac0c508ae11a429d810d00ea03dc1dd801c80eb01d404f8539018501c603880f7844a0fbc0cf402388da119c01140f389261302078c0571dfa5a240b540ef82460262076c03f22063462074c3c9021903961fa875281c357cc0b1802500520c7406b86e909e500260e6800881b714dc207805f8a6a086a004c2f501ae00a418e800900be035c9678163004a181c01486e9024246c42e18449053103661f88caa803f007c06c4019803e0062003c01f000d035e00f8cea81a7007c0fd40cf803e1022066c01f0f85032e00f95568193007c57340c5803e081a061c01f03fd02fe00f8fb6817b007c0cc40bb803e368205bc01f1a5102b600f8bf08157007c6a740a5803e04f2050c01f0275026e00f81248133007c08c4097803e3562049c01f1ca9023600f8d48810f007c63c407b803e345a03cc01f1b0101de00f8d3480e7007c6c1406f803e3542033c01f1cc1018657b9248808b118c022828b046e0bdc0308067009a46c2033c45b0b8605fa030c01f008a0a2c11b82f719d6053c02fc16300bb1ba401240458b6a116c014804502c60094374846300f9016e8ae87c522ad014696f87c525b101162da924e80870b04021835b063a0c44028803d006e0e248f8911f232201148f44059a3e2447c8c88045062247a2022c59511ca25b4475887311c24e3c30288ff162e58147dd8149023e57a2021c19d006f00dc0b18024806f01741ad80590e7200dc96980432602180405d831d25521a049698045236a016c05b969f0dfa350c3cf81f12ca6332ca26405d80b24aa413f8739006e4b4c02193010c0202ec022829d02c60094340831d236a016c05b969f0dfa0d846a188230dca01cc0f8809a80b74b4c02291b5115a05d46ba405986221ce2021c73900a200dc30b82c1008612d48da915d0c964b4c81380bb00c20c4495440438582457401b80bb05760b9c0d882c122ba4a3c031804300a30c7c0124043a2ba4b4c30381f6806f118401b8163004a02ec92980432602112c22d846325be00a42b896da806f4c0405d8463288a457415d831d006e116c014824302c6009405586e9204a112c96f404b88de011e00f81168073007c0cb4033803e04740b9820d0251008e230800f0066015c0538029072653cc12c80230072086c027937d00bd00e600f880f1dfa0354b088537000d008e1f783f1081e008a019c0a700660144007817b041500ce0b1802500521154230802f040644b492391992492048ca18806514a623ac0d4887301ca079c0c0402f870e0094019802f22ba00e496982d72bc100e68ae8461260206240a7402f803e0a2c012800f046e0bdc675802f08b600e2017c01f0516003c11b82f719d600940178039805205c4090402f8516003c11b802f2bc24542017c01f0516003c11b82f719d61504af080251d5a) (q (ReplayFast.packedGroup 6 0x3400182f7051e0a4400383f1081e002c009884127fa14bc11787571256010400281790e4e2404132823d0432029c0764013800e00341f887528017000c17b8311000e0034147829107e2103c00593fd046601340028727014e2404035400b80060bdc188802d000e0f94017800b07e2103c00c8229017e01241e183ad13921bec6028ddd17ed003600182f7014e058c00640038026001c1f8840f07ca036400184cd003e0c44a229679143600543808003099a00c40168dfd0095004e0b180a7004a004c39c400d80260092003c009014e006c0038027002e008c00686210eae1c9c12d833b0a6a0004002803f2d9e099402e80b0804f058c01287390002004a00dc01b000d008e29d80078012001c0118021052a071c01c803501fa07a445c894f012a036c34d4023800e24ec05785f105ee0a44011803b0296010c0194023927602bc17b82910a6e06a40038163004a004c655814b07ea04fc0114013863a011401b803d07120df402c4007800e008457e802717f10036266809f0005001e0b18029127602bc29b893b05ee004c1e980d3000e0c74023800c805324ec05782f7002614dc0038047005100860368020808f0c440168046803b0c9c00e4033864e00ca009c0530025013610b801280830c9c067403b864e033201ac327019500c62e48012805f480c009402daa12004a015c33f0025009e1518012804724ec15d83d301a6001c27180fd12261b2404a820f04ce04ac4a385fd006a503c4c980630c5e024442f88691146259c70483ad0cad00860e6800395560fbc001802119de008c55580c319d2586403a4023814e14d4010800919f61d4c01b4021821a0fc41dd802a803f0aec1f8884107ca007c9fc81cd046e08c4119831100424e2432086d920be1884b3c801503aa278415b40219082387c14387cb1e01007e15d82be80170aec0d49467003a0c44401800b271100760e88013021a007400f84f7015e0084054401f815e00841f8853107ca13dc1f7801f0046009c07e802d00ce0eb4039402d84aa00b405d809300f2072c08781950062233a016c02d075a025a013c0a5075a0282011c3ef09ee0f941f8801f015e0084a33881f0d92009c06f8023017a0fc4057802101be15fca33881f0a620f9439e822d044203d2011d61902ce0eb40b6401f815e0084a33881f003e008c013c4bb02ca01c2011c145075a055a00ec3ef000607441f88ce90026029c0bf801d01ae1b2407e84bb19de15fc6a3961908b21df40f789470d4203740318091281e217c801832e803b035c364817f1326548404a4013802600ac1f2801c8027004c1de8d3680270eec009401d8046043427b83f1003a008c08695811a65008e011802707e2103c6a640278046009c1f8806e804f0fc40118d1d004e2524a048d3107de31f42be8f92804f02540ae402387de000c68e840f004634ccb0c84bb02b5008e04d808d07de021cb0c84bb00ed0076011815b003a34b412b806e804715e400ec15b00460fbc00e8d2b04ae02aa00ec027005603a4013802f0046013c01d8041012a254c46e8a4b003a32ec02183ad1a21010e027826303360274886404181f217c4041826680770ef405b402f828e009e1f78023800601dc01194790055008e0118ddd0a29008e05583c3015a007465d80af075a008403d401d85760072010c009117d00760118d3300ee056c65d8027021a02240108003003a029c1f88d390afe03446984027803a13dc0538cbb02b6008400180231a6634dc03b864f1492291425d88f30ff234c4362873f0e76017a011ccbb0a6a34dc1e581d080430fbc00ec02b197624ec1e280138a760432008c46100861ce2005c5f10013029c004800b00260044017801d08a2058c010803b13ce0094000805b00a218b403280230eba0422011c783078607dc9694021803a00443dd801300ae0004011862129c6036c62787532482060c0c682f5008e1e3c01380210226098418a403b804a000415d94e305c6016a00ec02f00260c74000800b02c600a401289e7003a026408080c711ca0c444b693bb175100be2da80128023004c2da8013063a0004005801102c600a401289e7003a0264355810112e223a406340118026036c0088069000a03c40098057009e4df2008c013063a00040b180250022454488780412d3e1a0416440118026058c012845100224b142cf868106224a82008c163004a002c0098001063a11444f3802f0dca12cc032800b0c5a058c4f382e300221ae43ae401180160b8c032862d02c6279c009831d004a3fdc8d492cb006a00444af896512c62134433896d2c5a5a44048808f0d5a4e7c07f81910366176405a401180124b3400582e302c6279c0098057270a05f43bd92d30c4203940088753277203ac1f883bd020d00be355897112d623a442880c722a24b14171909680270004005802305ee08dc06b80c5005200bc22d845100c257848a88897002609aa017c023046e0bdc896800b01ae0314014845b08a2106c92392490c5a01943ae81f700271dec440400b8002008c0058013249e08dc22d826e8027058c011800b08b64b3c18e9159004a181c06388e111d621a406a92bf010a01942098023063a46c401a801306fa06a498082c32d5d004e011831d2362015cb4492f302aa0c4408192a68017008c0b1802f008a0c748d885c3004a) (ReplayFast.packedGroup 1 0x9014e000400780108003002400383ef0002001c00181cd004206a413685f1003a4fe4401802a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38082 : (runProg 6 (evenMask 217) (s38082,get4 s38082 0) p38082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R Z6367 u88 88),(R u1 Z3 1)⟩,⟨Z704,Z4120,Z7097,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4988,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z139,Z3420,Z6568,Z139⟩,⟨(R u49 (R u1 Z831 1) 49),Z4502,(R Z7307 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R (R Z5118 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z5955,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3668,Z6707,(R u15 Z315 15)⟩,⟨(R Z1048 u22 22),Z4708,(R Z7565 u88 88),(R Z1048 u22 22)⟩,⟨Z2142,Z5303,Z2142,Z2142⟩,⟨Z2896,Z6088,Z2896,Z2896⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3832,Z6872,(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1297 26),Z4854,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2367,Z5650,Z2367,Z2367⟩,⟨Z3082,Z6211,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),(R Z6394 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4194,Z7151,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5011,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),(R Z5821 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z178,Z3496,Z6596,Z178⟩,⟨Z941,Z4538,(R Z7402 u88 88),Z941⟩,⟨Z2004,(R (R Z5161 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2755,Z5991,Z2755,Z2755⟩⟩,⟨⟨Z365,Z3701,Z6735,Z365⟩,⟨(R u86 Z1121 86),Z4749,Z7747,(R u86 Z1121 86)⟩,⟨(R Z2214 u44 44),(R (R Z5455 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2932 49),(R Z6115 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3883,Z6929,(R u79 Z551 79)⟩,⟨(R Z1390 u92 92),Z4879,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5705,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3136 63),(R Z6240 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3297 127),Z6428,(R u1 Z42 1)⟩,⟨(R u79 Z751 79),Z4320,Z7185,(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),(R Z5038 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R Z5845 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3547,Z6628,(R u1 Z212 1)⟩,⟨Z973,(R (R Z4600 u38 38) u102 102),(R Z7499 u88 88),Z973⟩,⟨(R (R Z2053 u36 36) u38 38),Z5235,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,Z6022,Z2806,Z2806⟩⟩,⟨⟨(R Z404 u88 88),Z3745,Z6766,(R Z404 u88 88)⟩,⟨Z1181,Z4776,Z7786,Z1181⟩,⟨Z2300,(R Z5492 u106 106),Z2300,Z2300⟩,⟨(R u26 Z2980 26),Z6147,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u108 Z606 108),Z4006,Z7000,(R u108 Z606 108)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z4908,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u108 Z2491 108),(R Z5734 u106 106),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3189,Z6288,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z6542,(R u1 Z90 1)⟩,⟨(R u15 Z768 15),Z4454,Z7254,(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5056,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2680,Z5872,Z2680,Z2680⟩⟩,⟨⟨(R Z269 u38 38),Z3632,Z6667,(R Z269 u38 38)⟩,⟨Z989,Z4638,(R Z7539 u88 88),Z989⟩,⟨Z2095,Z5266,Z2095,Z2095⟩,⟨Z2855,(R Z6047 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3794,Z6811,(R u65 Z447 65)⟩,⟨(R u26 Z1242 26),Z4811,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2341,(R Z5601 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3025 63),(R Z6179 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4054,Z7050,(R u79 Z658 79)⟩,⟨(R u94 Z1482 94),Z4933,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),Z5752,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3218 94),Z6338,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3253 127),(R Z6374 u88 88),(R u1 Z7 1)⟩,⟨Z710,Z4146,Z7104,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4994,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z158,Z3456,Z6575,Z158⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4517 u38 38) u102 102),(R Z7314 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5129 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z5962,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3683,Z6712,(R u79 Z331 79)⟩,⟨(R u86 Z1057 86),Z4720,Z7611,(R u86 Z1057 86)⟩,⟨Z2146,Z5309,Z2146,Z2146⟩,⟨(R Z2907 u88 88),Z6095,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z512,Z3860,Z6880,Z512⟩,⟨(R u28 (R u26 Z1304 26) 28),Z4858,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨(R Z2374 u38 38),Z5655,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u108 Z3100 108),Z6220,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3269 63),(R Z6398 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4210,Z7156,(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5024 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),Z5826,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z184,Z3505,Z6603,Z184⟩,⟨Z951,Z4544,(R Z7410 u88 88),Z951⟩,⟨Z2024,Z5166,Z2024,Z2024⟩,⟨(R (R Z2776 u22 22) u38 38),Z5999,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z374,Z3710,Z6747,Z374⟩,⟨Z1130,Z4755,Z7753,Z1130⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5461,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u113 Z2947 113),Z6130,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,Z3907,(R Z6949 u88 88),Z565⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z4886 u106 106),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5720 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3140 63),Z6255,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,Z6438,(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R (R Z4335 u38 38) u102 102),(R Z7206 u88 88),(R u79 Z755 79)⟩,⟨(R u100 Z1845 100),Z5042,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2645,(R Z5849 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3587,Z6639,(R u65 Z226 65)⟩,⟨Z977,(R (R Z4608 u38 38) u102 102),(R Z7524 u88 88),Z977⟩,⟨(R u100 Z2062 100),Z5243,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2815 63),Z6027,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z6777,(R u1 Z414 1)⟩,⟨Z1190,Z4781,Z7807,Z1190⟩,⟨Z2312,Z5503,Z2312,Z2312⟩,⟨Z2986,Z6158,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z619 15),Z4018,Z7019,(R u15 Z619 15)⟩,⟨(R u28 Z1413 28),Z4913,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2509 49),Z5738,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3199 u30 30),(R Z6295 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z6547,(R u1 Z101 1)⟩,⟨(R u79 Z788 79),Z4466,Z7271,(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5066 u106 106),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2684,(R Z5899 u88 88),Z2684,Z2684⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3639,Z6672,(R (R Z273 u22 22) u38 38)⟩,⟨Z1006,(R Z4660 u106 106),(R Z7548 u88 88),Z1006⟩,⟨Z2105,(R (R Z5281 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2871,Z6062,Z2871,Z2871⟩⟩,⟨⟨Z459,Z3810,Z6842,Z459⟩,⟨Z1274,(R (R Z4829 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2345,Z5607,Z2345,Z2345⟩,⟨(R u127 Z3045 127),Z6194,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z676,Z4076,(R Z7068 u88 88),Z676⟩,⟨(R u94 (R u86 Z1534 86) 94),Z4954,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2531 113),(R (R Z5792 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u94 Z3222 94),Z6343,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3257 127),(R Z6379 u88 88),(R u1 Z15 1)⟩,⟨(R u94 Z714 94),(R Z4164 u106 106),Z7133,(R u94 Z714 94)⟩,⟨Z1659,Z5000,Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3463,Z6580,(R Z165 u36 36)⟩,⟨(R u86 Z903 86),Z4522,Z7331,(R u86 Z903 86)⟩,⟨Z1923,Z5143,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z5968,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3689,Z6721,(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z4736,Z7632,(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2156,Z5432,Z2156,Z2156⟩,⟨(R Z2911 u88 88),Z6100,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z519 15),Z3873,(R Z6887 u88 88),(R u15 Z519 15)⟩,⟨(R u28 Z1343 28),(R (R Z4871 u38 38) u102 102),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2390,Z5659,Z2390,Z2390⟩,⟨(R u108 Z3111 108),Z6226,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3273 63),Z6411,(R u65 Z34 65)⟩,⟨(R u79 Z743 79),(R (R Z4220 u38 38) u102 102),Z7167,(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5028 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2606 49),Z5835,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z188,Z3524,Z6615,Z188⟩,⟨Z964,Z4552,Z7451,Z964⟩,⟨Z2029,(R Z5176 u106 106),Z2029,Z2029⟩,⟨Z2781,Z6004,Z2781,Z2781⟩⟩,⟨⟨Z383,Z3722,Z6754,Z383⟩,⟨Z1154,Z4764,Z7764,Z1154⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u113 Z2956 113),Z6136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u28 Z579 28),Z3959,(R Z6956 u88 88),(R u28 Z579 28)⟩,⟨(R u28 Z1400 28),Z4895,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2454,(R (R Z5724 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3162 127),Z6264,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z6446,(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4364,(R Z7213 u88 88),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5048,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2668 u36 36),Z5855,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z6644,(R u65 Z237 65)⟩,⟨(R u28 Z981 28),(R (R Z4616 u38 38) u102 102),(R Z7529 u88 88),(R u28 Z981 28)⟩,⟨(R u100 Z2074 100),(R Z5251 u106 106),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z2837 127),Z6032,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3763,(R Z6796 u88 88),(R u1 Z423 1)⟩,⟨Z1200,Z4801,Z7828,Z1200⟩,⟨Z2326,Z5507,Z2326,Z2326⟩,⟨(R Z3013 u90 90),Z6164,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z633 15),Z4036,Z7033,(R u15 Z633 15)⟩,⟨Z1464,Z4919,Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z5743,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,Z6312,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,Z6558,(R u65 Z115 65)⟩,⟨(R u79 Z792 79),Z4471,Z7277,(R u79 Z792 79)⟩,⟨Z1871,Z5070,Z1871,Z1871⟩,⟨(R u100 Z2689 100),Z5922,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u86 Z285 86),Z3645,Z6695,(R u86 Z285 86)⟩,⟨(R Z1019 u88 88),Z4676,(R Z7553 u88 88),(R Z1019 u88 88)⟩,⟨Z2121,Z5288,Z2121,Z2121⟩,⟨Z2880,Z6067,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z475 26),Z3816,Z6855,(R u26 Z475 26)⟩,⟨(R Z1283 u90 90),Z4838,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R (R Z5623 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u127 Z3056 127),Z6199,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,(R (R Z4086 u38 38) u102 102),(R Z7085 u88 88),Z689⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4963,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2535 113),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3235 63),Z6348,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),(R Z6388 u88 88),(R u65 Z21 65)⟩,⟨Z719,Z4176,Z7139,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5005 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z5817 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z173,Z3488,Z6591,Z173⟩,⟨Z934,Z4532,Z7380,Z934⟩,⟨Z1990,(R (R Z5157 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2744 113),(R Z5976 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3694,Z6729,Z349⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z4742 u38 38) u102 102),Z7738,(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2203,Z5441,Z2203,Z2203⟩,⟨(R u49 Z2926 49),Z6106,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3879,(R Z6903 u88 88),(R u79 Z543 79)⟩,⟨Z1367,(R (R Z4875 u38 38) u102 102),Z1367,Z1367⟩,⟨(R Z2398 u102 102),(R (R Z5676 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3125 63),Z6231,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3293 127),Z6418,(R u1 Z38 1)⟩,⟨(R u79 Z747 79),Z4238,Z7172,(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5032,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5841 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3542,Z6620,(R u1 Z201 1)⟩,⟨Z969,(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7492 u88 88),Z969⟩,⟨Z2040,Z5211,Z2040,Z2040⟩,⟨(R u86 Z2792 86),Z6016,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z400 u88 88),Z3737,Z6762,(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),Z4771,Z7768,(R Z1176 u88 88)⟩,⟨(R u108 Z2287 108),(R (R Z5480 u38 38) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u26 Z2972 26),Z6142,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u108 Z595 108),Z3992,Z6995,(R u108 Z595 108)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z4902,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R Z2476 u44 44),Z5730,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3166 127),Z6280,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,Z6536,(R u65 Z70 65)⟩,⟨(R u15 Z764 15),(R (R Z4436 u38 38) u102 102),Z7220,(R u15 Z764 15)⟩,⟨(R u100 Z1854 100),Z5052,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2672 u36 36),Z5867,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z247,Z3617,Z6659,Z247⟩,⟨(R u28 Z985 28),(R Z4621 u106 106),(R Z7535 u88 88),(R u28 Z985 28)⟩,⟨Z2084,(R (R Z5259 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6038,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R Z6803 u88 88),(R u65 Z437 65)⟩,⟨(R Z1205 u22 22),Z4807,Z7850,(R Z1205 u22 22)⟩,⟨Z2331,Z5595,Z2331,Z2331⟩,⟨(R (R Z3017 u90 90) u106 106),Z6172,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4044,Z7040,(R u79 Z647 79)⟩,⟨(R Z1471 u30 30),Z4926,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2520 49),Z5748,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u94 Z3213 94),Z6322,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,Z6563,(R u65 Z126 65)⟩,⟨Z811,Z4482,Z7290,Z811⟩,⟨(R Z1892 u38 38),Z5099,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2693 100),Z5942,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z300,Z3661,Z6702,Z300⟩,⟨Z1023,Z4694,(R Z7561 u88 88),Z1023⟩,⟨(R Z2133 u106 106),(R Z5295 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2884,Z6075,Z2884,Z2884⟩⟩,⟨⟨Z486,Z3827,Z6866,Z486⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z4850 u38 38) u102 102),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2358,(R Z5636 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3063 127),Z6204,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4100,(R Z7091 u88 88),(R Z696 u30 30)⟩,⟨Z1553,Z4980,Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3241 63),(R Z6362 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R Z6368 u88 88),(R u1 Z4 1)⟩,⟨(R u94 Z705 94),Z4122,Z7098,(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4989,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z141,Z3432,Z6571,Z141⟩,⟨(R u113 (R u65 Z847 65) 113),Z4506,(R Z7310 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5124,Z1911,Z1911⟩,⟨(R u49 Z2712 49),Z5956,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3670,Z6708,(R u15 Z318 15)⟩,⟨(R u86 Z1051 86),Z4710,(R Z7566 u88 88),(R u86 Z1051 86)⟩,⟨Z2143,Z5304,Z2143,Z2143⟩,⟨Z2897,Z6090,Z2897,Z2897⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3847,Z6873,(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1298 26),Z4855,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2369 u38 38),Z5651,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u28 Z3086 28),Z6212,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),(R Z6395 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4202,Z7152,(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5021 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z5822 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z179,Z3498,Z6598,Z179⟩,⟨Z948,Z4539,(R Z7404 u88 88),Z948⟩,⟨Z2006,(R (R Z5162 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2764,Z5992,Z2764,Z2764⟩⟩,⟨⟨Z366,Z3703,Z6738,Z366⟩,⟨(R u94 (R u86 Z1122 86) 94),Z4750,Z7750,(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u108 Z2217 108),(R Z5457 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2940 113),(R Z6116 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R Z6932 u88 88),(R u79 Z555 79)⟩,⟨(R Z1392 u92 92),Z4880,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5717 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3137 63),Z6242,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3298 127),Z6434,(R u1 Z43 1)⟩,⟨(R u79 Z752 79),Z4328,Z7187,(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),(R Z5039 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),(R Z5846 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3563,Z6630,(R u1 Z213 1)⟩,⟨Z974,(R (R Z4602 u38 38) u102 102),(R Z7500 u88 88),Z974⟩,⟨(R Z2054 u38 38),Z5236,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2808 63),Z6023,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3746,Z6769,(R Z405 u88 88)⟩,⟨Z1187,(R Z4777 u106 106),Z7793,Z1187⟩,⟨Z2302,(R Z5493 u106 106),Z2302,Z2302⟩,⟨(R u26 Z2981 26),Z6148,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u108 Z609 108),Z4008,Z7008,(R u108 Z609 108)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z4909,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u108 Z2492 108),(R Z5735 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3191,Z6290,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z6543,(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4456,Z7255,(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5060,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2681 100),Z5882,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3633,Z6668,(R (R Z270 u22 22) u38 38)⟩,⟨(R u28 Z990 28),Z4646,(R Z7543 u88 88),(R u28 Z990 28)⟩,⟨Z2096,Z5267,Z2096,Z2096⟩,⟨Z2859,(R Z6048 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z3795,Z6812,(R u65 Z449 65)⟩,⟨Z1251,Z4812,Z1251,Z1251⟩,⟨Z2342,Z5604,Z2342,Z2342⟩,⟨(R u63 Z3030 63),(R Z6180 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4070,Z7052,(R u79 Z659 79)⟩,⟨Z1499,Z4934,Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3219 94),Z6339,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3254 127),(R Z6375 u88 88),(R u1 Z8 1)⟩,⟨(R u94 Z711 94),(R (R Z4154 u38 38) u102 102),Z7106,(R u94 Z711 94)⟩,⟨Z1606,Z4997,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z162,Z3458,Z6576,Z162⟩,⟨Z864,(R (R Z4518 u38 38) u102 102),(R Z7317 u88 88),Z864⟩,⟨(R Z1919 u102 102),(R (R Z5139 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z5963,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,Z6714,(R u79 Z334 79)⟩,⟨(R u86 Z1058 86),Z4732,Z7617,(R u86 Z1058 86)⟩,⟨Z2153,Z5310,Z2153,Z2153⟩,⟨(R Z2908 u88 88),Z6096,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z513 15),Z3861,Z6881,(R u15 Z513 15)⟩,⟨(R u26 Z1308 26),(R (R Z4868 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2377,(R Z5656 u106 106),Z2377,Z2377⟩,⟨(R u108 Z3105 108),Z6222,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3270 63),(R Z6399 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z739 15),(R (R Z4217 u38 38) u102 102),Z7157,(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),(R (R Z5025 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2596 49),Z5827,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3506,Z6604,(R u100 Z185 100)⟩,⟨Z952,Z4546,Z7416,Z952⟩,⟨Z2025,(R Z5172 u106 106),Z2025,Z2025⟩,⟨(R (R Z2777 u22 22) u38 38),Z6000,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z377,Z3718,Z6748,Z377⟩,⟨Z1133,Z4757,Z7755,Z1133⟩,⟨(R u108 Z2274 108),Z5462,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2952 113),Z6131,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z567,Z3927,(R Z6950 u88 88),Z567⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z4887 u106 106),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5721 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3151 127),Z6256,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z6440,(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R (R Z4336 u38 38) u102 102),(R Z7208 u88 88),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5043,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2647,(R Z5851 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3589,Z6640,(R u65 Z227 65)⟩,⟨(R u28 Z978 28),(R (R Z4610 u38 38) u102 102),(R Z7525 u88 88),(R u28 Z978 28)⟩,⟨(R u100 Z2063 100),Z5245,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z2820 63),Z6028,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R Z6779 u88 88),(R u1 Z415 1)⟩,⟨Z1191,Z4782,Z7814,Z1191⟩,⟨Z2313,Z5504,Z2313,Z2313⟩,⟨Z2992,Z6159,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),(R Z4022 u106 106),Z7020,(R u15 Z621 15)⟩,⟨(R u28 Z1414 28),Z4916,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2510 49),Z5739,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3200 u30 30),Z6298,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z6548,(R u1 Z102 1)⟩,⟨(R u79 Z789 79),Z4468,Z7274,(R u79 Z789 79)⟩,⟨(R u100 Z1863 100),Z5067,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2685 100),Z5914,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z275,Z3641,Z6690,Z275⟩,⟨Z1012,(R Z4664 u106 106),(R Z7549 u88 88),Z1012⟩,⟨Z2107,(R (R Z5282 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2872,Z6063,Z2872,Z2872⟩⟩,⟨⟨(R u26 Z465 26),Z3811,Z6844,(R u26 Z465 26)⟩,⟨Z1277,Z4832,Z1277,Z1277⟩,⟨Z2347,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2347,Z2347⟩,⟨(R u127 Z3049 127),Z6195,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z680,Z4077,Z7072,Z680⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4955,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2532 113),(R (R Z5793 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3223 94),Z6344,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3258 127),(R Z6380 u88 88),(R u1 Z18 1)⟩,⟨Z715,Z4170,Z7134,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5001,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3464,Z6587,(R Z166 u36 36)⟩,⟨(R Z914 u90 90),Z4524,Z7355,(R Z914 u90 90)⟩,⟨Z1977,Z5144,Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z5972,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3690,Z6722,(R u79 Z343 79)⟩,⟨(R u86 Z1108 86),Z4738,Z7733,(R u86 Z1108 86)⟩,⟨(R Z2159 u44 44),(R (R Z5434 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2912,Z6102,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z525 15),Z3874,Z6891,(R u15 Z525 15)⟩,⟨Z1355,(R (R Z4872 u38 38) u102 102),Z1355,Z1355⟩,⟨(R (R Z2395 u102 102) u106 106),Z5660,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u108 Z3114 108),Z6227,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3274 63),Z6412,Z35⟩,⟨(R u79 Z744 79),(R Z4226 u106 106),Z7169,(R u79 Z744 79)⟩,⟨Z1782,(R Z5029 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2608 49),Z5837,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z194,Z3525,Z6616,Z194⟩,⟨Z965,(R (R Z4590 u38 38) u102 102),Z7467,Z965⟩,⟨Z2030,Z5190,Z2030,Z2030⟩,⟨(R u86 Z2783 86),Z6007,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z390,Z3724,Z6757,Z390⟩,⟨Z1155,Z4765,Z7765,Z1155⟩,⟨(R u108 Z2278 108),(R (R Z5477 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u113 Z2958 113),Z6138,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u28 Z582 28),Z3974,(R Z6957 u88 88),(R u28 Z582 28)⟩,⟨(R u28 Z1401 28),Z4898,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2468,(R Z5725 u106 106),Z2468,Z2468⟩,⟨(R u127 Z3163 127),Z6266,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,Z6448,(R u65 Z67 65)⟩,⟨(R u15 Z761 15),Z4424,(R Z7214 u88 88),(R u15 Z761 15)⟩,⟨(R u100 Z1851 100),Z5049,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2669,Z5858,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3613,Z6647,(R u65 Z238 65)⟩,⟨Z982,(R (R Z4617 u38 38) u102 102),(R Z7530 u88 88),Z982⟩,⟨(R u100 Z2075 100),Z5253,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z2840 127),Z6034,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3764,(R Z6798 u88 88),(R u1 Z424 1)⟩,⟨Z1201,Z4802,Z7829,Z1201⟩,⟨Z2328,Z5508,Z2328,Z2328⟩,⟨(R (R Z3014 u90 90) u106 106),Z6166,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4038,Z7035,(R u15 Z634 15)⟩,⟨Z1465,Z4920,Z1465,Z1465⟩,⟨(R u49 Z2516 49),Z5745,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3209,Z6316,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z6559,(R u65 Z116 65)⟩,⟨(R u79 Z793 79),Z4472,Z7279,(R u79 Z793 79)⟩,⟨Z1885,Z5072,Z1885,Z1885⟩,⟨(R u100 Z2690 100),Z5930,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3647,Z6696,(R u86 Z287 86)⟩,⟨(R Z1020 u92 92),Z4680,(R Z7554 u88 88),(R Z1020 u92 92)⟩,⟨Z2122,Z5289,Z2122,Z2122⟩,⟨Z2881,Z6068,Z2881,Z2881⟩⟩,⟨⟨(R u26 Z476 26),Z3817,Z6859,(R u26 Z476 26)⟩,⟨(R Z1285 u90 90),(R (R Z4840 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,(R (R Z5624 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3057 127),Z6200,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4088 u38 38) u102 102),(R Z7087 u88 88),(R Z692 u30 30)⟩,⟨(R u94 Z1542 94),Z4964,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3237 63),(R Z6350 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3262 127),(R Z6390 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4182,Z7141,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z5818 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3489,Z6592,(R u100 Z174 100)⟩,⟨Z938,Z4534,Z7392,Z938⟩,⟨Z2001,(R (R (R Z5158 u38 38) u102 102) u106 106),Z2001,Z2001⟩,⟨(R u113 Z2745 113),Z5978,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3696,Z6730,Z353⟩,⟨(R u86 Z1112 86),(R Z4744 u106 106),Z7739,(R u86 Z1112 86)⟩,⟨Z2204,Z5443,Z2204,Z2204⟩,⟨(R u49 Z2927 49),Z6108,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3880,Z6907,(R u79 Z544 79)⟩,⟨Z1382,(R Z4876 u106 106),Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5677 u38 38) u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3126 63),Z6232,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3294 127),Z6422,(R u1 Z39 1)⟩,⟨(R u79 Z748 79),Z4242,(R Z7174 u88 88),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z5035,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),(R Z5842 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3543,Z6622,(R u1 Z206 1)⟩,⟨Z970,(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7494 u88 88),Z970⟩,⟨Z2050,(R (R Z5213 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u86 Z2794 86),Z6018,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z401,Z3739,Z6763,Z401⟩,⟨(R Z1177 u88 88),Z4772,Z7778,(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5484,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z2977,Z6143,Z2977,Z2977⟩⟩,⟨⟨(R u108 Z600 108),Z3998,Z6997,(R u108 Z600 108)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z4903,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨(R Z2477 u44 44),Z5731,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3177,Z6282,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z6538,(R u65 Z71 65)⟩,⟨(R u15 Z765 15),Z4440,Z7224,(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5053,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2673 u36 36),Z5869,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z249,Z3618,Z6660,Z249⟩,⟨Z986,Z4628,(R Z7536 u88 88),Z986⟩,⟨Z2086,(R Z5261 u106 106),Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6040,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z6804 u88 88),(R u65 Z440 65)⟩,⟨Z1235,Z4808,Z7851,Z1235⟩,⟨Z2338,Z5596,Z2338,Z2338⟩,⟨Z3018,Z6174,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4046,Z7043,(R u79 Z648 79)⟩,⟨(R u94 Z1478 94),(R (R Z4928 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2524 49),Z5749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3214,Z6323,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,Z6564,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4484,Z7291,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z5100,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2695,Z5943,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z302 15),Z3663,Z6703,(R u15 Z302 15)⟩,⟨Z1037,Z4696,(R Z7562 u88 88),Z1037⟩,⟨(R Z2134 u106 106),(R Z5296 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2885,Z6079,Z2885,Z2885⟩⟩,⟨⟨Z496,Z3829,Z6867,Z496⟩,⟨(R u28 (R u26 Z1291 26) 28),Z4851,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2360,Z5638,Z2360,Z2360⟩,⟨Z3071,Z6206,Z3071,Z3071⟩⟩,⟨⟨(R Z697 u30 30),Z4106,(R Z7092 u88 88),(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4982 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2541,Z2541⟩,⟨(R u63 Z3244 63),(R Z6363 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),(R Z6371 u88 88),(R u1 Z5 1)⟩,⟨(R u94 Z707 94),Z4140,Z7100,(R u94 Z707 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4990,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z146,Z3434,Z6572,Z146⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,(R Z7311 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5125,Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z5959,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3680,Z6710,(R u15 Z320 15)⟩,⟨(R u86 Z1052 86),Z4714,Z7596,(R u86 Z1052 86)⟩,⟨Z2144,Z5307,Z2144,Z2144⟩,⟨Z2899,Z6091,Z2899,Z2899⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3848,Z6878,(R (R Z510 u90 90) u106 106)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z4856,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2370 u38 38),Z5652,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3092 u44 44),Z6218,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),(R Z6396 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4204,Z7154,(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5022 u38 38) u102 102) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2593,Z5823,Z2593,Z2593⟩⟩,⟨⟨Z181,Z3500,Z6599,Z181⟩,⟨Z949,Z4540,(R Z7407 u88 88),Z949⟩,⟨Z2007,(R (R Z5163 u38 38) u102 102),Z2007,Z2007⟩,⟨(R Z2774 u38 38),Z5995,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z369,Z3706,Z6742,Z369⟩,⟨(R (R u86 Z1125 86) u88 88),Z4751,Z7751,(R (R u86 Z1125 86) u88 88)⟩,⟨(R u108 Z2219 108),Z5458,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2943 113),Z6118,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,Z6945,(R u79 Z556 79)⟩,⟨Z1393,Z4881,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3138 63),Z6244,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3299 127),Z6435,(R u1 Z44 1)⟩,⟨(R u79 Z753 79),(R (R Z4333 u38 38) u102 102),(R Z7202 u88 88),(R u79 Z753 79)⟩,⟨Z1808,(R Z5040 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z5847 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,Z6631,(R u65 Z221 65)⟩,⟨(R u28 Z975 28),(R (R Z4604 u38 38) u102 102),(R Z7522 u88 88),(R u28 Z975 28)⟩,⟨(R Z2055 u36 36),(R (R Z5238 u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2811 63),Z6024,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3756,Z6775,Z406⟩,⟨Z1188,Z4779,Z7802,Z1188⟩,⟨Z2303,Z5496,Z2303,Z2303⟩,⟨(R u26 Z2983 26),Z6155,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4014 u38 38) u102 102),Z7015,(R Z612 u92 92)⟩,⟨(R u28 Z1411 28),Z4910,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u108 Z2498 108),(R Z5736 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3194,Z6292,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z6544,(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z4458,Z7256,(R u79 Z786 79)⟩,⟨(R u100 Z1860 100),Z5061,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2682,Z5887,Z2682,Z2682⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3635,Z6669,(R (R Z271 u22 22) u38 38)⟩,⟨Z999,(R Z4657 u106 106),(R Z7545 u88 88),Z999⟩,⟨Z2099,(R (R Z5277 u38 38) u102 102),Z2099,Z2099⟩,⟨Z2860,Z6050,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z6817,(R u65 Z450 65)⟩,⟨Z1254,Z4826,Z1254,Z1254⟩,⟨Z2343,Z5605,Z2343,Z2343⟩,⟨(R u63 Z3031 63),Z6182,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4072,(R Z7054 u88 88),(R u79 Z660 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4936,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2529 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,Z6340,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3255 127),(R Z6376 u88 88),(R u1 Z9 1)⟩,⟨Z712,(R (R Z4156 u38 38) u102 102),Z7130,Z712⟩,⟨(R Z1630 u30 30),Z4998,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2550 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3460,Z6578,(R Z163 u36 36)⟩,⟨(R Z887 u22 22),(R (R Z4519 u38 38) u102 102),(R Z7318 u88 88),(R Z887 u22 22)⟩,⟨(R Z1920 u102 102),Z5140,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z5964,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3686,Z6715,(R u79 Z335 79)⟩,⟨(R u86 Z1059 86),Z4733,Z7622,(R u86 Z1059 86)⟩,⟨Z2154,Z5311,Z2154,Z2154⟩,⟨(R Z2909 u88 88),Z6098,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3866,Z6882,(R u15 Z517 15)⟩,⟨(R (R u26 Z1313 26) u30 30),(R (R (R Z4869 u38 38) u102 102) u106 106),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨Z2378,Z5657,Z2378,Z2378⟩,⟨Z3108,Z6223,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3271 63),(R Z6400 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z741 15),(R (R Z4218 u38 38) u102 102),Z7159,(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),(R (R Z5026 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),Z5828,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3517,Z6607,(R u100 Z186 100)⟩,⟨Z960,Z4548,Z7422,Z960⟩,⟨Z2027,(R Z5173 u106 106),Z2027,Z2027⟩,⟨(R (R Z2778 u22 22) u38 38),Z6002,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z378,Z3719,(R Z6750 u88 88),Z378⟩,⟨Z1142,(R (R Z4759 u38 38) u102 102),Z7758,Z1142⟩,⟨(R u108 Z2275 108),Z5463,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u113 Z2953 113),Z6132,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u28 Z573 28),Z3931,(R Z6952 u88 88),(R u28 Z573 28)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z4888 u106 106),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5722 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3152 127),Z6260,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6442,(R u65 Z64 65)⟩,⟨Z758,Z4356,(R Z7211 u88 88),Z758⟩,⟨(R u100 Z1847 100),Z5044,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2652,(R Z5852 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z3591,Z6642,(R u65 Z232 65)⟩,⟨(R u28 Z979 28),(R (R Z4612 u38 38) u102 102),(R Z7527 u88 88),(R u28 Z979 28)⟩,⟨Z2064,Z5246,Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6030,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3761,Z6790,(R u1 Z420 1)⟩,⟨Z1192,Z4783,Z7822,Z1192⟩,⟨Z2318,Z5505,Z2318,Z2318⟩,⟨Z3002,Z6160,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),Z4030,Z7021,(R u15 Z622 15)⟩,⟨(R u28 Z1419 28),Z4917,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u49 Z2511 49),Z5740,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3201 u30 30),Z6310,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,Z6555,(R u1 Z103 1)⟩,⟨(R u79 Z790 79),Z4469,Z7275,(R u79 Z790 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5068,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2686,Z5915,Z2686,Z2686⟩⟩,⟨⟨(R u86 Z276 86),Z3642,Z6691,(R u86 Z276 86)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4668 u106 106),(R Z7550 u88 88),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2108,(R (R Z5283 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2875,Z6064,Z2875,Z2875⟩⟩,⟨⟨(R u26 Z471 26),Z3813,Z6846,(R u26 Z471 26)⟩,⟨Z1280,Z4835,Z1280,Z1280⟩,⟨Z2348,(R (R Z5621 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3050 127),Z6196,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z682,Z4078,Z7081,Z682⟩,⟨(R u94 Z1536 94),(R (R Z4957 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2533 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,Z6346,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),(R Z6386 u88 88),(R u65 Z19 65)⟩,⟨(R u94 Z716 94),Z4172,Z7135,(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5003 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3465,Z6588,(R Z167 u36 36)⟩,⟨Z917,(R Z4526 u106 106),Z7359,Z917⟩,⟨Z1978,Z5145,Z1978,Z1978⟩,⟨(R u113 Z2739 113),(R Z5974 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3691,Z6727,(R u79 Z344 79)⟩,⟨(R u86 Z1109 86),Z4739,Z7734,(R u86 Z1109 86)⟩,⟨(R Z2162 u44 44),Z5439,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2920 49),Z6103,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3875,Z6895,(R u15 Z531 15)⟩,⟨Z1356,(R (R Z4873 u38 38) u102 102),Z1356,Z1356⟩,⟨(R (R Z2396 u102 102) u106 106),Z5661,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3119 u92 92),Z6228,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3291 127),Z6414,(R u1 Z36 1)⟩,⟨(R u79 Z745 79),Z4230,Z7170,(R u79 Z745 79)⟩,⟨Z1783,Z5030,Z1783,Z1783⟩,⟨(R u49 Z2609 49),(R Z5838 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3536,Z6618,(R u1 Z199 1)⟩,⟨Z966,(R (R Z4592 u38 38) u102 102),Z7470,Z966⟩,⟨Z2038,Z5209,Z2038,Z2038⟩,⟨(R u86 Z2788 86),Z6008,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z392,Z3733,Z6760,Z392⟩,⟨Z1168,Z4766,Z7766,Z1168⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5478 u38 38) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2965,Z6139,Z2965,Z2965⟩⟩,⟨⟨(R Z587 u44 44),Z3978,(R Z6958 u88 88),(R Z587 u44 44)⟩,⟨(R u28 Z1402 28),Z4899,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2469,Z5728,Z2469,Z2469⟩,⟨(R u127 Z3164 127),Z6268,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z6534,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),Z4426,Z7217,(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5050,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2670 u36 36),Z5860,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z6649,(R u65 Z239 65)⟩,⟨Z983,(R (R Z4618 u38 38) u102 102),(R Z7531 u88 88),Z983⟩,⟨(R Z2080 u102 102),Z5254,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2841 127),Z6035,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z6799 u88 88),(R u1 Z426 1)⟩,⟨Z1202,(R (R Z4804 u38 38) u102 102),Z7831,Z1202⟩,⟨Z2329,Z5587,Z2329,Z2329⟩,⟨(R (R Z3015 u90 90) u106 106),Z6168,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4040,Z7037,(R u79 Z645 79)⟩,⟨(R Z1468 u30 30),Z4924,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2517 49),Z5746,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u94 Z3210 94),Z6318,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,Z6560,(R u65 Z117 65)⟩,⟨(R u79 Z794 79),(R (R Z4478 u38 38) u102 102),Z7282,(R u79 Z794 79)⟩,⟨Z1886,Z5091,Z1886,Z1886⟩,⟨Z2691,Z5938,Z2691,Z2691⟩⟩,⟨⟨(R u86 Z290 86),Z3649,Z6697,(R u86 Z290 86)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4684,(R Z7555 u88 88),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2130 u106 106),(R Z5292 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2882,Z6071,Z2882,Z2882⟩⟩,⟨⟨(R u26 Z478 26),Z3823,Z6862,(R u26 Z478 26)⟩,⟨(R Z1286 u90 90),Z4846,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2354,(R Z5625 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3061 127),Z6202,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4092,(R Z7088 u88 88),(R Z694 u30 30)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z4965,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2537 113),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3238 63),(R Z6352 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3263 127),(R Z6391 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4186,Z7144,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5009,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),(R Z5819 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z175,Z3491,Z6594,Z175⟩,⟨Z939,Z4536,Z7395,Z939⟩,⟨Z2002,(R (R Z5159 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2750,Z5980,Z2750,Z2750⟩⟩,⟨⟨Z354,Z3697,Z6731,Z354⟩,⟨(R u94 (R u86 Z1119 86) 94),Z4747,Z7740,(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2210 u44 44),(R (R Z5445 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2929 49),Z6112,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3881,Z6910,(R u79 Z545 79)⟩,⟨(R Z1388 u92 92),Z4877,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5678 u38 38) u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3127 63),Z6234,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3295 127),Z6423,(R u1 Z40 1)⟩,⟨(R u79 Z749 79),Z4248,Z7175,(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5036 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),(R Z5843 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3545,Z6623,(R u1 Z207 1)⟩,⟨Z971,(R (R Z4597 u38 38) u102 102),(R Z7497 u88 88),Z971⟩,⟨(R (R Z2051 u36 36) u38 38),Z5214,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u86 Z2797 86),Z6019,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z402 u88 88),Z3741,Z6764,(R Z402 u88 88)⟩,⟨(R Z1179 u88 88),Z4773,Z7781,(R Z1179 u88 88)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5486,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u26 Z2978 26),Z6144,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z602,Z4000,Z6998,Z602⟩,⟨(R u28 (R u26 Z1407 26) 28),Z4904,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2478,(R Z5732 u106 106),Z2478,Z2478⟩,⟨Z3183,Z6284,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z6539,Z88⟩,⟨(R u15 Z766 15),(R Z4444 u106 106),Z7226,(R u15 Z766 15)⟩,⟨(R u100 Z1856 100),Z5054,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2678,Z5870,Z2678,Z2678⟩⟩,⟨⟨Z258,Z3619,Z6663,Z258⟩,⟨(R u28 Z987 28),Z4632,(R Z7537 u88 88),(R u28 Z987 28)⟩,⟨Z2087,Z5264,Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6044,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R Z6805 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1236 26),Z4809,Z7852,(R u26 Z1236 26)⟩,⟨Z2339,(R (R Z5599 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u63 Z3019 63),Z6176,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4050,Z7044,(R u79 Z656 79)⟩,⟨(R u94 Z1479 94),(R Z4930 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),Z5750,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3215,Z6328,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,Z6566,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4498,Z7292,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5101,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z5947,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3665,Z6704,(R u15 Z308 15)⟩,⟨Z1038,Z4700,(R Z7563 u88 88),Z1038⟩,⟨Z2135,(R Z5297 u106 106),Z2135,Z2135⟩,⟨Z2886,Z6080,Z2886,Z2886⟩⟩,⟨⟨(R Z506 u90 90),Z3830,Z6868,(R Z506 u90 90)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z4852 u106 106),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨Z2361,Z5643,Z2361,Z2361⟩,⟨Z3073,Z6207,Z3073,Z3073⟩⟩,⟨⟨Z702,Z4110,(R Z7093 u88 88),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4984 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3247 63),(R Z6364 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3252 127),(R Z6372 u88 88),(R u1 Z6 1)⟩,⟨Z708,Z4142,Z7101,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4993 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z152,Z3452,Z6574,Z152⟩,⟨(R u113 (R u65 Z856 65) 113),Z4512,(R Z7313 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,Z5127,Z1917,Z1917⟩,⟨(R u49 Z2717 49),Z5960,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3682,Z6711,(R u79 Z328 79)⟩,⟨(R u86 Z1053 86),Z4718,Z7604,(R u86 Z1053 86)⟩,⟨Z2145,Z5308,Z2145,Z2145⟩,⟨Z2906,Z6092,Z2906,Z2906⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3854,Z6879,(R (R Z511 u90 90) u106 106)⟩,⟨(R u28 (R u26 Z1303 26) 28),Z4857,(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨Z2371,(R (R Z5654 u38 38) u102 102),Z2371,Z2371⟩,⟨Z3099,Z6219,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),(R Z6397 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4206,Z7155,(R u15 Z734 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5023 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z5824,Z2594,Z2594⟩⟩,⟨⟨(R u100 Z183 100),Z3501,Z6600,(R u100 Z183 100)⟩,⟨Z950,Z4542,(R Z7408 u88 88),Z950⟩,⟨Z2015,(R (R Z5164 u38 38) u102 102),Z2015,Z2015⟩,⟨(R Z2775 u22 22),Z5996,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z372,Z3708,Z6744,Z372⟩,⟨Z1129,Z4753,Z7752,Z1129⟩,⟨Z2241,Z5460,Z2241,Z2241⟩,⟨(R u113 Z2946 113),Z6120,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3895,(R Z6946 u88 88),(R u79 Z557 79)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z4885 u106 106),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5719 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3139 63),Z6254,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3300 127),Z6436,(R u1 Z45 1)⟩,⟨(R u79 Z754 79),(R (R Z4334 u38 38) u102 102),(R Z7205 u88 88),(R u79 Z754 79)⟩,⟨Z1817,(R Z5041 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z5848 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,Z6632,(R u65 Z225 65)⟩,⟨Z976,(R (R Z4606 u38 38) u102 102),(R Z7523 u88 88),Z976⟩,⟨(R u100 Z2061 100),(R Z5240 u106 106),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2814 63),Z6026,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3758,Z6776,(R u1 Z408 1)⟩,⟨Z1189,Z4780,Z7804,Z1189⟩,⟨Z2304,Z5502,Z2304,Z2304⟩,⟨(R u26 Z2984 26),Z6156,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z618,(R (R Z4016 u38 38) u102 102),Z7018,Z618⟩,⟨(R u28 Z1412 28),(R (R Z4912 u38 38) u102 102),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2504,(R Z5737 u106 106),Z2504,Z2504⟩,⟨Z3198,(R Z6294 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,Z6546,(R u1 Z100 1)⟩,⟨(R u79 Z787 79),Z4464,Z7264,(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5064 u38 38) u102 102),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2683 100),Z5890,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3637,Z6670,(R (R Z272 u22 22) u38 38)⟩,⟨Z1000,(R Z4658 u106 106),(R Z7546 u88 88),Z1000⟩,⟨Z2104,(R (R (R Z5278 u38 38) u102 102) u106 106),Z2104,Z2104⟩,⟨Z2870,Z6052,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z452 65),Z3800,Z6841,(R u65 Z452 65)⟩,⟨Z1273,Z4827,Z1273,Z1273⟩,⟨Z2344,Z5606,Z2344,Z2344⟩,⟨(R u63 Z3037 63),Z6184,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,Z4074,Z7058,Z671⟩,⟨(R u94 Z1529 94),Z4953,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2530 113),(R (R Z5791 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3221 94),Z6342,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),(R Z6378 u88 88),(R u1 Z12 1)⟩,⟨(R u94 Z713 94),Z4158,Z7131,(R u94 Z713 94)⟩,⟨(R (R Z1657 u88 88) u92 92),Z4999,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2551 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3462,Z6579,(R Z164 u36 36)⟩,⟨(R u86 Z902 86),(R (R Z4520 u38 38) u102 102),(R Z7319 u88 88),(R u86 Z902 86)⟩,⟨(R Z1922 u102 102),(R Z5141 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z5966,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3688,(R Z6717 u88 88),(R u79 Z340 79)⟩,⟨Z1075,Z4734,Z7631,Z1075⟩,⟨Z2155,Z5312,Z2155,Z2155⟩,⟨(R Z2910 u88 88),Z6099,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,Z6883,(R u15 Z518 15)⟩,⟨Z1341,(R (R Z4870 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2384,Z5658,Z2384,Z2384⟩,⟨(R u108 Z3109 108),Z6224,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3272 63),Z6410,(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R (R Z4219 u38 38) u102 102),Z7162,(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5027 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),Z5833,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3519,Z6608,(R u100 Z187 100)⟩,⟨Z961,Z4550,Z7450,Z961⟩,⟨Z2028,(R Z5175 u106 106),Z2028,Z2028⟩,⟨(R (R Z2779 u22 22) u38 38),Z6003,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z380,Z3721,Z6751,Z380⟩,⟨Z1153,Z4763,Z7763,Z1153⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5473 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u113 Z2955 113),Z6135,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,Z3943,(R Z6955 u88 88),Z576⟩,⟨(R u28 Z1399 28),Z4891,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5723 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3153 127),Z6262,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6444,(R u65 Z65 65)⟩,⟨(R u15 Z759 15),Z4360,(R Z7212 u88 88),(R u15 Z759 15)⟩,⟨(R u100 Z1848 100),Z5047,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z5853,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z6643,(R u65 Z233 65)⟩,⟨Z980,(R (R Z4614 u38 38) u102 102),(R Z7528 u88 88),Z980⟩,⟨(R u100 Z2073 100),(R (R Z5249 u38 38) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2834 127),Z6031,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3762,(R Z6793 u88 88),(R u1 Z421 1)⟩,⟨Z1199,Z4800,Z7827,Z1199⟩,⟨Z2319,Z5506,Z2319,Z2319⟩,⟨(R Z3012 u106 106),Z6163,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z630 15),Z4034,Z7026,(R u15 Z630 15)⟩,⟨Z1447,Z4918,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z5741,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3203 u30 30),Z6311,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z6556,(R u1 Z104 1)⟩,⟨(R u79 Z791 79),Z4470,Z7276,(R u79 Z791 79)⟩,⟨(R u100 Z1867 100),Z5069,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2687 100),Z5918,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3644,Z6692,(R u86 Z281 86)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4672 u106 106),(R Z7551 u88 88),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2109,(R (R Z5284 u38 38) u102 102),Z2109,Z2109⟩,⟨Z2878,Z6066,Z2878,Z2878⟩⟩,⟨⟨Z472,Z3814,Z6847,Z472⟩,⟨(R Z1282 u90 90),Z4836,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2349,(R (R Z5622 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u127 Z3051 127),Z6198,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z686,Z4079,(R Z7082 u88 88),Z686⟩,⟨(R u94 (R u86 Z1540 86) 94),Z4962,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2534 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),Z6347,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),(R Z6387 u88 88),(R u65 Z20 65)⟩,⟨(R u94 Z717 94),Z4174,Z7136,(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5004,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z172,Z3467,Z6590,Z172⟩,⟨Z922,Z4530,Z7379,Z922⟩,⟨Z1989,Z5146,Z1989,Z1989⟩,⟨(R u113 Z2743 113),(R Z5975 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3692,Z6728,(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z4740,Z7737,(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2189,Z5440,Z2189,Z2189⟩,⟨(R u49 Z2921 49),Z6104,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3878,Z6900,(R u79 Z539 79)⟩,⟨Z1361,(R (R Z4874 u38 38) u102 102),Z1361,Z1361⟩,⟨(R Z2397 u106 106),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3124,Z6230,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3292 127),Z6416,(R u1 Z37 1)⟩,⟨(R u79 Z746 79),Z4234,Z7171,(R u79 Z746 79)⟩,⟨Z1785,Z5031,Z1785,Z1785⟩,⟨(R u49 Z2610 49),(R Z5839 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3539,Z6619,(R u1 Z200 1)⟩,⟨Z967,(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7491 u88 88),Z967⟩,⟨Z2039,Z5210,Z2039,Z2039⟩,⟨Z2790,Z6015,Z2790,Z2790⟩⟩,⟨⟨Z394,Z3735,Z6761,Z394⟩,⟨Z1174,Z4769,Z7767,Z1174⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5479 u38 38) u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z2968,Z6140,Z2968,Z2968⟩⟩,⟨⟨Z593,Z3982,Z6970,Z593⟩,⟨(R u28 Z1404 28),Z4901,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2475 u44 44),Z5729,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3165 127),Z6272,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z6535,(R u65 Z69 65)⟩,⟨(R u15 Z763 15),(R (R Z4434 u38 38) u102 102),Z7218,(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5051,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2671 u36 36),Z5864,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z244,Z3615,Z6652,Z244⟩,⟨(R u28 Z984 28),(R (R Z4620 u38 38) u102 102),(R Z7532 u88 88),(R u28 Z984 28)⟩,⟨Z2083,Z5255,Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6036,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R Z6802 u88 88),(R u65 Z434 65)⟩,⟨(R Z1204 u22 22),(R Z4806 u106 106),Z7839,(R Z1204 u22 22)⟩,⟨Z2330,(R (R Z5589 u38 38) u102 102),Z2330,Z2330⟩,⟨(R (R Z3016 u90 90) u106 106),Z6170,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4042,(R Z7039 u88 88),(R u79 Z646 79)⟩,⟨(R Z1470 u30 30),Z4925,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),Z5747,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3212 94),Z6320,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,Z6562,(R u65 Z118 65)⟩,⟨Z810,(R (R Z4480 u38 38) u102 102),Z7287,Z810⟩,⟨Z1891,(R (R Z5093 u38 38) u102 102),Z1891,Z1891⟩,⟨(R u100 Z2692 100),Z5939,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3651,Z6700,(R Z295 u102 102)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4692,(R Z7556 u88 88),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2131 u106 106),(R Z5294 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2883,Z6072,Z2883,Z2883⟩⟩,⟨⟨Z481,Z3826,Z6865,Z481⟩,⟨Z1287,Z4847,Z1287,Z1287⟩,⟨Z2355,(R Z5634 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3062 127),Z6203,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4098,(R Z7089 u88 88),(R Z695 u30 30)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z4979,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2538 113),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3239 63),(R Z6361 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R Z6392 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4188,Z7146,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5010,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5820 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3495,Z6595,(R u100 Z177 100)⟩,⟨Z940,Z4537,(R Z7401 u88 88),Z940⟩,⟨Z2003,(R (R Z5160 u38 38) u102 102),Z2003,Z2003⟩,⟨Z2753,Z5990,Z2753,Z2753⟩⟩,⟨⟨Z364,Z3699,(R Z6734 u88 88),Z364⟩,⟨(R u94 (R u86 Z1120 86) 94),Z4748,Z7744,(R u94 (R u86 Z1120 86) 94)⟩,⟨(R Z2212 u44 44),Z5452,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2930 49),(R Z6114 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3882,Z6916,(R u79 Z550 79)⟩,⟨(R Z1389 u92 92),Z4878,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2401,(R (R Z5679 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u63 Z3128 63),(R Z6238 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3296 127),Z6426,(R u1 Z41 1)⟩,⟨(R u79 Z750 79),Z4250,Z7181,(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z5037 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R Z5844 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3546,Z6624,(R u1 Z211 1)⟩,⟨(R u28 Z972 28),(R (R Z4598 u38 38) u102 102),(R Z7498 u88 88),(R u28 Z972 28)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5219,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2800 u102 102),Z6020,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3742,(R Z6765 u88 88),(R Z403 u88 88)⟩,⟨(R Z1180 u88 88),(R (R Z4775 u38 38) u102 102),Z7783,(R Z1180 u88 88)⟩,⟨Z2295,(R Z5491 u106 106),Z2295,Z2295⟩,⟨Z2979,Z6146,Z2979,Z2979⟩⟩,⟨⟨(R u108 Z604 108),Z4002,Z6999,(R u108 Z604 108)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z4906,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R Z2479 u44 44),(R Z5733 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3185,Z6286,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z6540,(R u1 Z89 1)⟩,⟨(R u15 Z767 15),Z4448,Z7250,(R u15 Z767 15)⟩,⟨(R u100 Z1857 100),Z5055,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2679 100),Z5871,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3620,Z6664,(R Z268 u22 22)⟩,⟨(R u28 Z988 28),Z4634,(R Z7538 u88 88),(R u28 Z988 28)⟩,⟨Z2089,Z5265,Z2089,Z2089⟩,⟨(R u127 Z2852 127),(R Z6046 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,Z6808,(R u65 Z446 65)⟩,⟨(R u26 Z1241 26),Z4810,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2340,Z5600,Z2340,Z2340⟩,⟨(R u63 Z3024 63),(R Z6178 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4052,Z7046,(R u79 Z657 79)⟩,⟨(R u94 Z1480 94),Z4932,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),Z5751,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3216 94),Z6336,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,Z6567,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4500,Z7304,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5116,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z5954,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3666,Z6706,(R u15 Z309 15)⟩,⟨(R Z1046 u22 22),Z4706,(R Z7564 u88 88),(R Z1046 u22 22)⟩,⟨Z2141,Z5299,Z2141,Z2141⟩,⟨Z2888,Z6087,Z2888,Z2888⟩⟩,⟨⟨(R Z507 u106 106),Z3831,Z6870,(R Z507 u106 106)⟩,⟨(R u26 Z1296 26),Z4853,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2364,Z5648,Z2364,Z2364⟩,⟨(R u28 Z3080 28),Z6208,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u94 Z703 94),Z4116,(R Z7094 u88 88),(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4987,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),(R Z6366 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38082 ok38082)
