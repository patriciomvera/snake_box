import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s35046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 846770192460890148) (lf 57349)) (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 1008908577555300398) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 122606955348004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 40133852274697) (lf 819744752580083736) (lf 6789203553321033809962) (lf 40133852274697)) (node (lf 1941693) (lf 109956263641104) (lf 1941693) (lf 1941693)) (node (lf 5839052823) (lf 7516717108) (lf 5839052823) (lf 5839052823)) (node (lf 16846119099) (lf 15570108511) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 10939662382) (lf 8560172059089269456956) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 981886979388571706) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 8707908112678497615880) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 117660831105088) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 7379535384781250838556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 1135026961187029068) (lf 7986798663) (lf 7986798663)) (node (lf 3211577) (lf 120955675049996) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335431) (lf 3416479) (lf 945857082320945188) (lf 1335431)) (node (lf 10805813401) (lf 963853888912556048) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 109958679560238) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 860285396771553322) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 8117414167024857743410) (lf 2885787659)) (node (lf 63225878437907) (lf 1008926169741606928) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120885321) (lf 963883575726948404) (lf 8120885321) (lf 8120885321)) (node (lf 1153060609606910172) (lf 7231790284410349322248) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86321931657363) (lf 117658683621428) (lf 8117459212916736180292) (lf 86321931657363)) (node (lf 136901614297241) (lf 927825091357147160) (lf 136901614297241) (lf 136901614297241)) (node (lf 778327) (lf 119852807848000) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 846753699786424332) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1117002671837872200) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 7896107269240841109532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 9298276029010826690656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 9932406804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 136350381572163) (lf 1044943972181000228) (lf 2483200005)) (node (lf 1368103) (lf 100059182383120) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 119854284357678) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 11945893938) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 89620667269148) (lf 129754318340146) (lf 15944059559947)) (node (lf 33538661834789) (lf 83566373748760) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 837769591349788726) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 7305676339897124077576) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 900819991971561526) (lf 8707773038774536716358) (lf 5838921751)) (node (lf 138001260109995) (lf 1116976278525575192) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 1135030259721961536) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 7305739392490930634764) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730843) (lf 13087146060) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023060679) (lf 963856089681149980) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 12818907144) (lf 7315742763) (lf 7315742763)) (node (lf 3457357) (lf 8117396136133673811988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 6936804525309719674918) (lf 2617434119)) (node (lf 1908873) (lf 117653515960336) (lf 1908873) (lf 1908873)) (node (lf 1089988771729391762) (lf 1116992771199516724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 990900782491205702) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 10939170862) (lf 108863999754296) (lf 13892706439)) (node (lf 65424633258023) (lf 83567984410648) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 9150593966940080570422) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 8117414143935113560072) (lf 8658067553) (lf 8658067553))) (node (node (lf 3825410069) (lf 1008908582051905594) (lf 8707908153360427843666) (lf 3825410069)) (node (lf 68723839311901) (lf 837755296490618908) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 981894677446475848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 8117450174931155845132) (lf 3244331) (lf 3244331))) (node (node (lf 270363) (lf 117658683834454) (lf 270363) (lf 270363)) (node (lf 4899512329) (lf 123151745187886) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930661) (lf 9396019212) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 8707809040083765051412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 1062942977795899428) (lf 548869)) (node (lf 1564815) (lf 138549404860528) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 109955995140142) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 107764957872164) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9740205143286557491204) (lf 107212584779800) (lf 8117396148228301717546) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 1117002666804314128) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 963880277192015924) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 630578717038575624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 138549404860462) (lf 108864268189756) (lf 12013723795)) (node (lf 66524279136309) (lf 963853888912883736) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718491165) (lf 1135009369000869946) (lf 68725718491165) (lf 68725718491165)) (node (lf 3482023) (lf 6567707499954620760076) (lf 3482023) (lf 3482023))) (node (node (lf 3959644179) (lf 123158389325888) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 837755300114546716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 136347495825484) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 747678904554389524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3383707) (lf 12348489764) (lf 1597579)) (node (lf 1335331) (lf 1116976278524854288) (lf 1335331) (lf 1335331)) (node (lf 59929625468997) (lf 119852807847982) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147447) (lf 909832139498405930) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 1116999920173121560) (lf 7305793456577180106802) (lf 5033517067)) (node (lf 102816619585683) (lf 702645107840745496) (lf 102816619585683) (lf 102816619585683)) (node (lf 991329) (lf 1008923970718318644) (lf 991329) (lf 991329)) (node (lf 1139548160517701820) (lf 828737101985251336) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85772108734610) (lf 123156241842228) (lf 8117477227315245695044) (lf 85772108734610)) (node (lf 33539064487979) (lf 83570400526360) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 138546787221568) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 990868890009763852) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 113254932774947) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 9150485866255372320796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 860264503768612872) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3342661) (lf 6567806583544469602324) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 107212852920336) (lf 1062960569982205988) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 5100650512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101190345) (lf 1135030259721961518) (lf 15101190345) (lf 15101190345)) (node (lf 66528440295481) (lf 846777891391242296) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9887797112474035109892) (lf 927848736091652124) (lf 8707709980683172020280) (lf 9887797112474035109892)) (node (lf 33538930286613) (lf 83567984361496) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139091) (lf 100063074844726) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 6936777487219280986120) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 981884785264377910) (lf 120959567364166) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 819740897712652316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 963880277192048712) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8707691942095406694412) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 138551552344140) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 9150593952646429409308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 860280996711710732) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 7453367392674450538516) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 123156241842192) (lf 7305757421183091310630) (lf 11208302727)) (node (lf 32438747488267) (lf 136347495333904) (lf 32438747488267) (lf 32438747488267)) (node (lf 680005) (lf 102259682132020) (lf 680005) (lf 680005)) (node (lf 8389615675) (lf 990902981514461258) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 13086752814) (lf 8117513249515194957880) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 1008889885857579032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 102259682181178) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 8117450172732132589576) (lf 8658034753) (lf 8658034753))) (node (node (lf 84122774184073) (lf 1135009371618508858) (lf 127558113624156) (lf 84122774184073)) (node (lf 16980091067) (lf 927827290380206108) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 9150593976835685220424) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 7453376395475658784780) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 1135024766928781398) (lf 778267) (lf 778267)) (node (lf 128106595147973) (lf 100059853537326) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590604) (lf 860285395295158292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3228003) (lf 8707908119275567382548) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 882803388063301668) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 83565970915344) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 119852807749678) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896979) (lf 115461539381284) (lf 7986896979) (lf 7986896979))) (node (node (lf 13490004103) (lf 83567984533528) (lf 7305793452179133595690) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 119852807847952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553853078) (lf 1135017065582231604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 7305541231908302716936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 10939269172) (lf 8707809062073997606972) (lf 14161436819)) (node (lf 35737953542169) (lf 1116976278525181976) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218653) (lf 109956263641152) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 138549404860480) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 85767007764508) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1008923971792142422) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 846758097832935444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539327) (lf 12616957988) (lf 1089541)) (node (lf 417827) (lf 837755296490422288) (lf 417827) (lf 417827)) (node (lf 12249124504285601153092) (lf 138546787221550) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16712130803) (lf 11409285162) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 89620667072540) (lf 7748524321546269409330) (lf 13624254603)) (node (lf 837769598262853778) (lf 702645109048705048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 991257) (lf 119854284357684) (lf 991257) (lf 991257)) (node (lf 1056879) (lf 909801896485879816) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 136350381572148) (lf 8707809066472044118084) (lf 1237015)) (node (lf 67623924949035) (lf 8265105198911463276568) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 1117010363385823296) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 6789149493632830849036) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 117660831105100) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768226848834) (lf 981870486714155036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 860285394489851912) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 7305712375291212873748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 10939269136) (lf 1062970465587003428) (lf 13221666949)) (node (lf 1035927981061849222) (lf 136347495284752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034073288) (lf 837769590141796404) (lf 15034073288) (lf 15034073288)) (node (lf 136905775456441) (lf 1062952873400983612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1171471) (lf 1008895937198424092) (lf 7748515317645549535288) (lf 1171471)) (node (lf 11363464596172608782356) (lf 1008889885857529880) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003542139035) (lf 7896107283534492270646) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023647) (lf 97865662087176) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 102265520652346) (lf 8707809069770579001418) (lf 14429642887)) (node (lf 35738222026805) (lf 85767007617052) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 1117002666804346952) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 7453331359479384997900) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730837) (lf 113262784806990) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 100059182432302) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 891817738975625228) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 8707745989688981749780) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 136350381572112) (lf 107763280150566) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1116992771199516688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5570600981) (lf 1116994970222805044) (lf 5570600981) (lf 5570600981)) (node (lf 16980599027) (lf 14094426194) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971768328) (lf 113262784528430) (lf 120958627840056) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 819738699360550936) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 1135009369000771642) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050873) (lf 8707754990291166740488) (lf 17249050873) (lf 17249050873))) (node (node (lf 101715631349909) (lf 109964249595968) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 1116978477548339228) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 9298276015816687157320) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 7748542315054057996300) (lf 3162419) (lf 3162419))) (node (node (lf 778255) (lf 119859854573658) (lf 778255) (lf 778255)) (node (lf 15638012101) (lf 100063074762798) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 891817739512496148) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 828753594659684388) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 846777889042399268) (lf 1335429)) (node (lf 6509830169) (lf 83567178874896) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 138546787123246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 778276) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490135177) (lf 963877532842246168) (lf 120957688315946) (lf 13490135177)) (node (lf 63225610018867) (lf 138546787221520) (lf 63225610018867) (lf 63225610018867)) (node (lf 991319) (lf 123151745384500) (lf 991319) (lf 991319)) (node (lf 139105067049149) (lf 8707493781512778776584) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 29139004497941) (lf 10939367476) (lf 120958896275516) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 8265042148516679974936) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138553297944732) (lf 1117002666804314176) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195149) (lf 8707529812508821061644) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 85769423683612) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 9298276023513268551766) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 945837291111481364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 10939367491) (lf 1044942872669356068) (lf 4630585349)) (node (lf 1315079680977813508) (lf 927827290380009488) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12322920488879339913230) (lf 1008923970718318638) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 909832140035276850) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 89620667170844) (lf 115460666966066) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 8264843990133075312664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120770585) (lf 1135030259721961524) (lf 8120770585) (lf 8120770585)) (node (lf 974959) (lf 9127100424) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 138549404860468) (lf 120959433146436) (lf 5838675991)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1117012562409111616) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 7231925394598193938444) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 123158389325900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768159698950) (lf 1134992876326453276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 945860934235734024) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244363) (lf 8560090972305744085012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 10939367440) (lf 15838576676) (lf 1543577607)) (node (lf 12416508041) (lf 4295393296) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 963870381587218484) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754200477880) (lf 13154902084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 107764488110136) (lf 5301739535)) (node (lf 31339772698647) (lf 819738698689445912) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 927841584031563830) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 8117396129536604045320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759301641) (lf 107214866579514) (lf 8707908148962381332554) (lf 31337759301641)) (node (lf 68723570860085) (lf 85769423536156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 963880278936961096) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 103363488743436) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 981902377450422358) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047028807) (lf 5100699694) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 990896930777956364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 8707773011286746021908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 878287699444989976) (lf 8707854085975643488294) (lf 1122313)) (node (lf 1548459) (lf 5100797968) (lf 1548459) (lf 1548459)) (node (lf 6241689621) (lf 113254932676660) (lf 6241689621) (lf 6241689621)) (node (lf 16846315739) (lf 14765514844) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 123151745138723) (lf 7305793462074738245692) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 9150404799263056248856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 9150485882748046737466) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 8560235080896750436360) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 13086851136) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516143) (lf 819740899189112860) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1117010363385823308) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 8707809035685718540300) (lf 3424565) (lf 3424565))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 900822184887795758) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 1062954525352886292) (lf 7449731119) (lf 7449731119)) (node (lf 3195245) (lf 990883183660941348) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 882798990016725028) (lf 90117)) (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 102262098051118) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 105015306240036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9739988966106397196292) (lf 878301993096364056) (lf 6936777505910978658346) (lf 9739988966106397196292)) (node (lf 1941645) (lf 963880277192015888) (lf 1941645) (lf 1941645)) (node (lf 135804116164807) (lf 136347495432244) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 15839256684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 136347495284771) (lf 8707746011679214305340) (lf 10403094675)) (node (lf 1515577) (lf 900803493190172696) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1008908577555447866) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 127552476479496) (lf 3293443) (lf 3293443))) (node (node (lf 1946378259) (lf 119857706909760) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601592) (lf 837755297698627612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 123152819290188) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 8707908114877520871436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3506557) (lf 990893079265738788) (lf 1597575)) (node (lf 15100813469) (lf 981868287690473488) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 1135017065582231598) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023543) (lf 860288695306485802) (lf 2023543) (lf 2023543))) (node (node (lf 5033271307) (lf 89620399128600) (lf 8560136024794692288562) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1135026961187029008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839069209) (lf 113257214492724) (lf 5839069209) (lf 5839069209)) (node (lf 1153060609606910140) (lf 7748299118475156291592) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86321931657349) (lf 117660831105076) (lf 8707755023276515573828) (lf 86321931657349)) (node (lf 16711622809) (lf 963853888912982040) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 123151745384512) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 882782497342259212) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 1135017065582231587) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571875973) (lf 8043681221830785957916) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 1135043453861691504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195205) (lf 6936723450620822208532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 89620398407696) (lf 1062958370958917668) (lf 4630683653)) (node (lf 30239724199943) (lf 102258474074128) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 1135026961187029038) (lf 13893165199) (lf 13893165199)) (node (lf 9150697582724241866934) (lf 12819251250) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559941) (lf 85767007789084) (lf 7231970454783723536440) (lf 15944059559941)) (node (lf 33538661834773) (lf 837753097467314200) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 900819985864589366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 8560054936911655288840) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 100066497495094) (lf 111063962566726) (lf 10268893331)) (node (lf 138001260109979) (lf 1134990677303492632) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 136347495825472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7453313345080875483148) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 136350381572172) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 9150548916650155622428) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 9127583752) (lf 7449960491) (lf 7449960491)) (node (lf 3490125) (lf 101165002326036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 117660831105040) (lf 7231952430489609371686) (lf 4765048839)) (node (lf 15637880969) (lf 119852807651344) (lf 15637880969) (lf 15637880969)) (node (lf 1089990970752647314) (lf 1135007169977434164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615731) (lf 1044943978019749958) (lf 8389615731) (lf 8389615731))) (node (node (lf 113259295359110) (lf 100066497314862) (lf 8117477220718175928376) (lf 113259295359110)) (node (lf 65424633258007) (lf 927825091356950552) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321755) (lf 1116992771199991862) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 8560136001704948105224) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797321) (lf 1008913531397734458) (lf 127557442535506) (lf 2214797321)) (node (lf 68723570810909) (lf 85766202359836) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 9150566955237920948296) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 8560172032700990390284) (lf 3260715) (lf 3260715))) (node (node (lf 270351) (lf 117660831318102) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 7516618798) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662989) (lf 105013292859412) (lf 62129722662989) (lf 62129722662989)) (node (lf 3539297) (lf 115458653700116) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 11408850980) (lf 90119)) (node (lf 8191210140627507527822) (lf 1135043456478969976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 5100797998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 122608700391460) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9740205143287027277828) (lf 900827138058944536) (lf 8560118005998136262698) (lf 9740205143287027277828)) (node (lf 11142328850567594852390) (lf 1135017065582231568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 981894675969933364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553884) (lf 6789032397843495747592) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161207443) (lf 100066497314868) (lf 7748542341442337062972) (lf 14161207443)) (node (lf 35737953558553) (lf 981868287690801176) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 9150593969139103825978) (lf 139103322218715) (lf 139103322218715)) (node (lf 3383707) (lf 6789068428839538032652) (lf 3383707) (lf 3383707))) (node (node (lf 6107127827) (lf 10939662400) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 138546787516492) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 765693303332306964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3408255) (lf 882808885621522468) (lf 1335443)) (node (lf 303139) (lf 1134990677302771728) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 123151745384494) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896983) (lf 945860936517435434) (lf 7986896983) (lf 7986896983))) (node (node (lf 9597722763) (lf 1134996726496591896) (lf 7748515314347014651954) (lf 9597722763)) (node (lf 133603213631667) (lf 702645108243398680) (lf 133603213631667) (lf 133603213631667)) (node (lf 794649) (lf 117655261069364) (lf 794649) (lf 794649)) (node (lf 1153060608667254972) (lf 846751500763168776) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 83572884127876) (lf 123151745310772) (lf 8707773037675025088580) (lf 83572884127876)) (node (lf 33539064422427) (lf 1116976278525280280) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 1117005965339246656) (lf 1827023) (lf 1827023)) (node (lf 3391763) (lf 1044912086343516172) (lf 3391763) (lf 3391763))) (node (node (lf 51131384569877) (lf 113260637044812) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 9298059818845317169180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 860268901815189512) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 6936741465019331723284) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 10939170832) (lf 13556596772) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 119852807602192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15034073288) (lf 136347495825454) (lf 15034073288) (lf 15034073288)) (node (lf 8658034793) (lf 1044940129259290680) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 103366441533496) (lf 10537246859)) (node (lf 31339638464533) (lf 927825091356901400) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 1116992771199598646) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 7453286321284087955464) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 100066497790006) (lf 8707908146763358076998) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 837755296490569756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 981894675969966152) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 101164465455116) (lf 3227941) (lf 3227941))) (node (node (lf 121508719763613) (lf 963883583041880142) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 9298167905236374257692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 860285394758287372) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 7748515297854340235284) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355786375) (lf 123158389325840) (lf 7748479278952925855782) (lf 13355786375)) (node (lf 58827831894059) (lf 138546787024912) (lf 58827831894059) (lf 58827831894059)) (node (lf 679957) (lf 963872580610506804) (lf 679957) (lf 679957)) (node (lf 8255332443) (lf 1044946177043005514) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224988445433233416) (lf 109962102112302) (lf 115461069619256) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 83570400329752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869901) (lf 1008908577555349562) (lf 6241869901) (lf 6241869901)) (node (lf 8657969249) (lf 8707745983091911983112) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715094462613) (lf 109955995140131) (lf 129757136912476) (lf 101715094462613)) (node (lf 139100906021021) (lf 963856087936040988) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 9298167929425630068808) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 8560181039900245147660) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 1008926174237950042) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 100060658843694) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 801722103908155412) (lf 16980484331) (lf 16980484331)) (node (lf 3309923) (lf 127553281785876) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 891810587452260388) (lf 1106053)) (node (lf 6509830173) (lf 83566373568528) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 123151745286190) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 127556167467044) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268778629) (lf 107212584878104) (lf 8560172049193664806954) (lf 10268778629)) (node (lf 1466419) (lf 123151745384464) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 113254932774964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 7453115184498247565320) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 13086752820) (lf 115461338054716) (lf 1220629)) (node (lf 66524816023605) (lf 1134990677303099416) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553499295962) (lf 963880277192015936) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293449) (lf 7748299120674179547148) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 138551552344128) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 927827290380304412) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9150593984532266614870) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 882786895388770324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 10939293712) (lf 891820483057057828) (lf 872488965)) (node (lf 1368227) (lf 85766202163216) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 963883575726948398) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130791) (lf 846774592856358962) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 819744752848519196) (lf 108863597101106) (lf 11476787339)) (node (lf 1089973376620322978) (lf 7379400274593406222360) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120967241) (lf 1117012562409111604) (lf 8120967241) (lf 8120967241)) (node (lf 1056863) (lf 990866690986508296) (lf 1056863) (lf 1056863))) (node (node (lf 1677910035) (lf 136347495456820) (lf 115461874925636) (lf 1677910035)) (node (lf 67623924883483) (lf 963853890657894424) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101304993) (lf 1135024762163740736) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 6936723446222775697420) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 119857706909772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98530627489893313900199942) (lf 1008892084881031196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 882810539452432392) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 7453286327881157722132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882786900221427845) (lf 13086752784) (lf 14764703780) (lf 882786900221427845)) (node (lf 1515687) (lf 138546786975760) (lf 1515687) (lf 1515687)) (node (lf 1835208) (lf 100059853537332) (lf 1835208) (lf 1835208)) (node (lf 141303956185273) (lf 12819333180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140973579) (lf 1008913529384468508) (lf 8117450199120411656248) (lf 1140973579)) (node (lf 11363464596172608667668) (lf 83570400280600) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 120410684874907) (lf 900819988549009462) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 7231952413996934955016) (lf 2023615) (lf 2023615))) (node (node (lf 14429905047) (lf 107214866481210) (lf 115462277578826) (lf 14429905047)) (node (lf 35738222026781) (lf 927827290380156956) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 1135017065582264392) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7748479264659274694668) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730829) (lf 1117005970372755534) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528773) (lf 102258474123310) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 909804095509356556) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 107762072190996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 136352529055760) (lf 8707755006783841157158) (lf 13355901063)) (node (lf 12550758539) (lf 102258876825616) (lf 12550758539) (lf 12550758539)) (node (lf 761925) (lf 1135009369000722484) (lf 761925) (lf 761925)) (node (lf 16980599019) (lf 14093639762) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 117660831105070) (lf 8707908139066776682552) (lf 1204243)) (node (lf 100617327796375) (lf 7379517368183718068248) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 900822185156345914) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050849) (lf 108860778528776) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094446217) (lf 5100797987) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 1134992876326256668) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 113257214492748) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 8117477196528920117260) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614215221262) (lf 1117012565295038554) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 1116992771199516718) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 909832138022010900) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 846767993437601828) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 882806686598234148) (lf 1597573)) (node (lf 4362346513) (lf 900803493189845008) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 109956263641134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 846767995786592294) (lf 16577880243) (lf 16577880243))) (node (node (lf 900803497552822404) (lf 981874339165716504) (lf 127554758180906) (lf 900803497552822404)) (node (lf 63225878454323) (lf 981897974504865808) (lf 63225878454323) (lf 63225878454323)) (node (lf 712729) (lf 7516815412) (lf 712729) (lf 712729)) (node (lf 141304224653533) (lf 76974940848136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946361877) (lf 5100822580) (lf 127555966140476) (lf 1946361877)) (node (lf 11511308769138242387992) (lf 900803495874592792) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 138553499295900) (lf 1135017065582231616) (lf 138553499295900) (lf 138553499295900)) (node (lf 3244301) (lf 81373255860236) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 109962102440008) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1116978477548437532) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9298167939321234718810) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 990873288056274964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 113260637044803) (lf 1062957271447273508) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1008892084880637968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 117655261069358) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 945860937054306354) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 107212853215260) (lf 8560280139982768406578) (lf 13624500363)) (node (lf 33538930286643) (lf 702645112269930520) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 136347495825460) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 91268592222216) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 138546787147828) (lf 8707908145663846449220) (lf 3691175955)) (node (lf 103916399648923) (lf 1008889886931681304) (lf 103916399648923) (lf 103916399648923)) (node (lf 827459) (lf 1135026961187029056) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 97865930522636) (lf 3359007) (lf 3359007))) (node (node (lf 86322065875085) (lf 7516815395) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393167559) (lf 7896134290838605381660) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 990896930509520904) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 8707664924895688933396) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 13086851088) (lf 93469628776486) (lf 2617319431)) (node (lf 15637733513) (lf 109955995041808) (lf 15637733513) (lf 15637733513)) (node (lf 133605361344659) (lf 981884780365135924) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905708339384) (lf 13154115652) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3154239495) (lf 1116999920441557020) (lf 8117459206319666413624) (lf 3154239495)) (node (lf 65424767508519) (lf 837753097467363352) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 963870381587398710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 8707691939896383438856) (lf 2105473) (lf 2105473))) (node (node (lf 1677910025) (lf 927843788759089210) (lf 127556905664586) (lf 1677910025)) (node (lf 68723570860061) (lf 1116978477548290076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 9150548940839411433544) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7305793435686459179020) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 981902379597906006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528713) (lf 113254932578350) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1044940126306500620) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 111060607123476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271623) (lf 89620398587928) (lf 120957419880486) (lf 13745036271623)) (node (lf 1400973) (lf 123151745286160) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 117653516058676) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 14764728412) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 123156241842222) (lf 7453367414664683094076) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 837753097870065688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 9298059835337991585850) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 115457848393736) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 113260637044800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564859) (lf 9150404801462079504412) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1135024762163740748) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 115458116829196) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 123156241973344) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 102259682132014) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 12819005460) (lf 16040943823) (lf 16040943823)) (node (lf 3244397) (lf 1062940778772611108) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 891806189405683748) (lf 155653)) (node (lf 1237135) (lf 136350381572208) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1116994970222805038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 105015708942372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79791760533807327459983364) (lf 837759151089598488) (lf 97867943788586) (lf 79791760533807327459983364)) (node (lf 129754989936780) (lf 981894675969933328) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 138546787123252) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 15838576735) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 136350381572142) (lf 107764756545596) (lf 12013707411)) (node (lf 35737953558581) (lf 83567984508952) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 102262098198586) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 129751499767816) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 119859854393408) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 7896044218846057807900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1117015860944044108) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 127552744914956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1044936275599491108) (lf 1204363)) (node (lf 15100813465) (lf 1008889885857349648) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688525) (lf 113254932774958) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147507) (lf 882810541734133802) (lf 8121147507) (lf 8121147507))) (node (node (lf 2885902347) (lf 107212585173016) (lf 8707709977384637136946) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 1117015860944044048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120885273) (lf 1135020364117164084) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609606779068) (lf 8117233999950018412552) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 702645114753925252) (lf 119857706909748) (lf 108864805060676) (lf 702645114753925252)) (node (lf 136351858475160) (lf 981868287690899480) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843423) (lf 7516815424) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 891789696731217932) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1135017065582231619) (lf 1286173) (lf 1286173)) (node (lf 125357748953282) (lf 8265042150715703230492) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282196222757368004680) (lf 105013293342740) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227973) (lf 7453232284685629177876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 107212584452112) (lf 13288128548) (lf 4630814725)) (node (lf 56628540203047) (lf 4295344144) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714383) (lf 123152819290158) (lf 16040714383) (lf 16040714383)) (node (lf 2039929) (lf 11946156082) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 107212853313564) (lf 7453331383668640809016) (lf 42333143965709)) (node (lf 29140480991253) (lf 83567179055128) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 100060658925622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 93467615510536) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 107214598144054) (lf 8560235114981610897478) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 9298275989428408090648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 138546787516480) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 8117396131735627300876) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638229) (lf 136352529055820) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 8265123215508996046876) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 860268902083624972) (lf 8255266859) (lf 8255266859)) (node (lf 3359055) (lf 8560136008302017871892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 119857706909712) (lf 8707691956389057855526) (lf 9597689991)) (node (lf 127555698213000) (lf 123151745187856) (lf 127555698213000) (lf 127555698213000)) (node (lf 8929206034056095482002) (lf 102258876825652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 13289119814) (lf 8389615723) (lf 8389615723))) (node (node (lf 9346855575561) (lf 102265520603182) (lf 8707773031077955321912) (lf 9346855575561)) (node (lf 65424633159703) (lf 963853888912785432) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555817037) (lf 9298276005921082507318) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034801) (lf 103363220307976) (lf 8658034801) (lf 8658034801))) (node (node (lf 3825410057) (lf 102265521045562) (lf 129756465823826) (lf 3825410057)) (node (lf 11658900734477227950108) (lf 900805692213329948) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315726437) (lf 9298140907827865796680) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 8707745985290935238668) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 1117010366271782998) (lf 221207) (lf 221207)) (node (lf 7047028745) (lf 136347495333934) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930637) (lf 860280997248581652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162467) (lf 8560280123490093989908) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548871) (lf 3506545) (lf 828760191729549348) (lf 548871)) (node (lf 2214830105) (lf 1135043458626453624) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 113254932676654) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 108864469516324) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268778631) (lf 83567984271384) (lf 101166478721066) (lf 10268778631)) (node (lf 11142328850567594852366) (lf 113254932774928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 1008916274136809524) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227553852) (lf 6936606350433440595976) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12013756563) (lf 102265520603188) (lf 8707773033276978577468) (lf 12013756563)) (node (lf 66524816023607) (lf 1008889885857677336) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 9298167921729048674362) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 6936642381429482881036) (lf 3178761) (lf 3178761))) (node (node (lf 3959644171) (lf 13087146048) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 9297996768450533867548) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1135043453861691468) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 801722100888141844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1044938474622779428) (lf 1597587)) (node (lf 319523) (lf 85764994203664) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 7516815406) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896951) (lf 1044940128319766570) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403029131) (lf 1135014318682636312) (lf 8707746006181656166450) (lf 10403029131)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 133602945163411) (lf 133602945163411)) (node (lf 991305) (lf 1135024762163740724) (lf 991305) (lf 991305)) (node (lf 1056891) (lf 882780298319003656) (lf 1056891) (lf 1056891))) (node (node (lf 85771907383428) (lf 10939662388) (lf 111063828348996) (lf 85771907383428)) (node (lf 67624059232299) (lf 1134990677303197720) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 1008923970718318656) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1062926485121433612) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 113254932774979) (lf 51131384569869) (lf 51131384569869)) (node (lf 125357547602052) (lf 927827290380402716) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016103) (lf 105012487553032) (lf 16712016103) (lf 16712016103)) (node (lf 3211591) (lf 93468420816916) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 100066497314832) (lf 14093533220) (lf 10000375941)) (node (lf 12282290311) (lf 123151745138704) (lf 12282290311) (lf 12282290311)) (node (lf 1687752) (lf 138546787516462) (lf 1687752) (lf 1687752)) (node (lf 8121032761) (lf 1062954527768805432) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537246853) (lf 981874339434151964) (lf 7305793459875714990136) (lf 10537246853)) (node (lf 33538661720085) (lf 963853888912736280) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 1135007169977516086) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 1116992774085738550) (lf 127556637229126) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 85766202310684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1008916274136842312) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7231970430594467725324) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 981897979403911246) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 1134992876326748188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 860288693293219852) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 8117450179329202356244) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 10939662352) (lf 103365233573926) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 100059853537296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241804357) (lf 1008908577555300404) (lf 6241804357) (lf 6241804357)) (node (lf 8255332411) (lf 1062960575552520266) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784716) (lf 10939367470) (lf 8560280143281303289912) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 1116976278525083672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 102262098100282) (lf 8389369947) (lf 8389369947)) (node (lf 8657969217) (lf 107761266884616) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715094462601) (lf 109962102112320) (lf 129757942218856) (lf 101715094462601)) (node (lf 16980091037) (lf 1008892084880834588) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1117002666804641864) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8707754992490189996044) (lf 3506479) (lf 3506479))) (node (node (lf 778263) (lf 1008926176385433690) (lf 778263) (lf 778263)) (node (lf 15638012103) (lf 963870381587218478) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 846758100181942292) (lf 16980484325) (lf 16980484325)) (node (lf 3342691) (lf 129752305074196) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 945853783786012708) (lf 1138821)) (node (lf 2214797329) (lf 819738698689216528) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 7516717102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 129755190755364) (lf 8255332403) (lf 8255332403))) (node (node (lf 110511187370117) (lf 927848735823216664) (lf 107763548586026) (lf 110511187370117)) (node (lf 32439284441139) (lf 7516815376) (lf 32439284441139) (lf 32439284441139)) (node (lf 794711) (lf 117653516156980) (lf 794711) (lf 794711)) (node (lf 14020102025498287898684) (lf 8117197971152999383048) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 29139004465171) (lf 109962102112308) (lf 8560280145480326545468) (lf 29139004465171)) (node (lf 66524279119897) (lf 900803493458673688) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155868) (lf 1008916274136809536) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326217) (lf 8117234002149041668108) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 109964249628744) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 981870486714056732) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 9298167937122211463254) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 891794094777729044) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 10939293760) (lf 909834881834975268) (lf 1409359877)) (node (lf 1400995) (lf 900805692213133328) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1117005965339246638) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 882810542271004722) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 837759151358033948) (lf 111062620389426) (lf 13624270987)) (node (lf 1089971177395601554) (lf 702645109854011416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510157849) (lf 123152819290164) (lf 6510157849) (lf 6510157849)) (node (lf 1007735) (lf 1044909887320260616) (lf 1007735) (lf 1007735))) (node (node (lf 1677910023) (lf 136352529055796) (lf 8560280149878373056580) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 9150548914451132366872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 1008926169741606976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 91268860657676) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736280076) (lf 119859854393420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 85769423781916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 891817738707189768) (lf 15638241481) (lf 15638241481)) (node (lf 3162443) (lf 7748434233061047418900) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 109962102112272) (lf 1062977062656868388) (lf 1105927)) (node (lf 1368201) (lf 100059182432272) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 900819985864507444) (lf 1728595) (lf 1728595)) (node (lf 140754200477928) (lf 12617244732) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1140973575) (lf 89620667564060) (lf 8560172056890246201400) (lf 1140973575)) (node (lf 1499191) (lf 1116976278525034520) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 9150485880549023481910) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 7305739390291907379208) (lf 1958111) (lf 1958111))) (node (node (lf 7896026202252887867526) (lf 900822190994817082) (lf 8707854105766852788298) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 981870486713909276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 8043744296414825070664) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8117414146134136815628) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 1135020366734786638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 4295393326) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 909832137485139980) (lf 16846250155) (lf 16846250155)) (node (lf 3539291) (lf 108861583835156) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 138549404860432) (lf 108862791794726) (lf 13356032135)) (node (lf 15772115115) (lf 1008908577555300368) (lf 15772115115) (lf 15772115115)) (node (lf 761877) (lf 109955995140148) (lf 761877) (lf 761877)) (node (lf 16980599003) (lf 1044956072647655516) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 119857706909742) (lf 127555697705016) (lf 1543675923)) (node (lf 135801968418983) (lf 819738700165857304) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 7896107285733515526202) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 8707773004689676255240) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 10939367488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516155) (lf 819740898383806492) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1135020364117164108) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 8707773006888699510796) (lf 3227955) (lf 3227955))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 1135007169977434158) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 945860935041040404) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 882796790993436708) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 891813885987192868) (lf 1138823)) (node (lf 6509830161) (lf 83567984181264) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 981894675969933358) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 12819152934) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 981891931351760920) (lf 6936804531906789441586) (lf 1138699)) (node (lf 63225475784723) (lf 1008923970718318608) (lf 63225475784723) (lf 63225475784723)) (node (lf 8120967255) (lf 136347495530548) (lf 8120967255) (lf 8120967255)) (node (lf 141304224522429) (lf 666607514057605128) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3556974613) (lf 13086851124) (lf 129754989428796) (lf 3556974613)) (node (lf 12416639129) (lf 9150485864056349065240) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 113254932774976) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 747674506507878412) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 109964249923656) (lf 12550627467) (lf 12550627467)) (node (lf 5167980613) (lf 1134992876326354972) (lf 5167980613) (lf 5167980613)) (node (lf 66528037642343) (lf 9298276025712291807322) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 1044916484390027284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 119857706909763) (lf 13153894436) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1134992876326060048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 1135024762163740718) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 1044940128856637490) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 900827138327379996) (lf 120958225186866) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 9150287705672744402968) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 138546787516468) (lf 67626206978123) (lf 67626206978123)) (node (lf 909407) (lf 6936741458422261956616) (lf 909407) (lf 909407))) (node (node (lf 5838659603) (lf 837769597188259894) (lf 127556503011396) (lf 5838659603)) (node (lf 138001394393267) (lf 9150593950447406153752) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 123152819290176) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 6936804511016068513804) (lf 3408159) (lf 3408159))) (node (node (lf 103914386186389) (lf 10939662412) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486189767) (lf 9150512887853136592924) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 1044940126038065160) (lf 7449976939) (lf 7449976939)) (node (lf 3342667) (lf 97866467393556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 113260637044752) (lf 6936777503711955402790) (lf 4764803079)) (node (lf 1515657) (lf 5100699664) (lf 1515657) (lf 1515657)) (node (lf 1089990970954113218) (lf 1008906378532012084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315186360) (lf 909835989198389318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 8560181064089500958776) (lf 5301985295)) (node (lf 65424767508503) (lf 83567179104280) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029609626) (lf 100063074943030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 101164197019656) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 963872585778118714) (lf 129755928952906) (lf 31337759285257)) (node (lf 35738221977629) (lf 1134992876326207516) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 9298122893429356281928) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 7453367388276404027404) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 1008923975214694486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 117653515960366) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 1062954524816015372) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 8117513229723985657876) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271621) (lf 89620398637080) (lf 127554489745446) (lf 13745036271621)) (node (lf 1941675) (lf 136347495432208) (lf 1941675) (lf 1941675)) (node (lf 5839151175) (lf 119852807749684) (lf 5839151175) (lf 5839151175)) (node (lf 16846250203) (lf 1062977068226936936) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 123151745310766) (lf 7748515319844572790844) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 837753098675372056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057741) (lf 927843783054819386) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195139) (lf 8707854069482969071624) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 113262784528448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564855) (lf 9297978754052024352796) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1008926169741606988) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 8560280119092047478796) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 123158389456992) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 927843783054671918) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 9932890132) (lf 16040911055) (lf 16040911055)) (node (lf 3309933) (lf 11140382756) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 1044928579017981988) (lf 286725)) (node (lf 1564823) (lf 136352529055856) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 1135009369000722478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 103360468844580) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9740205138888510980100) (lf 89620398735384) (lf 6936804527508742930474) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 109958679560208) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 109956263641140) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732019293) (lf 5460866824533992112136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161191059) (lf 136347495456814) (lf 7453376421863937851452) (lf 14161191059)) (node (lf 31339772813337) (lf 927825091357048856) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 1116994970222952506) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 666609713080860684) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 123156241842240) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 8264979100320919928860) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 1135030259721961548) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 129751768203276) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1062950674377408548) (lf 1335435)) (node (lf 123156108116120) (lf 83570400100368) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928551710733) (lf 117653516156974) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 891817740988891178) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033385995) (lf 1116982327987077144) (lf 103366038880306) (lf 5033385995)) (node (lf 92487031319406406267060242) (lf 1135030259721961488) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 794697) (lf 981902372551442484) (lf 794697) (lf 794697)) (node (lf 9445872513899808129212) (lf 81372987424776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 702645114753925252) (lf 123151745187875) (lf 7748542345840383574084) (lf 702645114753925252)) (node (lf 1531963) (lf 1008889885857775640) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 136347495530560) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 909804095509135372) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 1135017070347386952) (lf 33537050976269) (lf 33537050976269)) (node (lf 109964384813188) (lf 900805694897848348) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282196226605860044872) (lf 107764958093380) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293509) (lf 91269397528596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 89620666875920) (lf 990902974870536228) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 109955994992656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 1117015860944044078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147497) (lf 860290895269298232) (lf 8121147497) (lf 8121147497))) (node (node (lf 9887797105876965343236) (lf 927831143905607708) (lf 8117414170323392626744) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 900803493190025240) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439179) (lf 1008906378532094006) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 6789203534629336137736) (lf 2105535) (lf 2105535))) (node (node (lf 12282175639) (lf 963870386754863158) (lf 115462009143366) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 85765397004316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 1135043453861691456) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 138549404860492) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489772093634) (lf 9298140883638609985564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 105012755988492) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 103364025614356) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 119859854393360) (lf 101166210285606) (lf 10134560903)) (node (lf 1400875) (lf 7516618768) (lf 1400875) (lf 1400875)) (node (lf 761939) (lf 900822184887795764) (lf 761939) (lf 761939)) (node (lf 8389615707) (lf 13288333382) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 10939269166) (lf 111063023042616) (lf 18143082815497)) (node (lf 93694038668630720082395158) (lf 981868287690702872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 900822184887844922) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 7453367386077380771848) (lf 8658034785) (lf 8658034785))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 8707908158857985982556) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 85767007666204) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1008916275210747976) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 107761535320076) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 138546787024942) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144652) (lf 801722101760671764) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195235) (lf 120956211920916) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 846774590507466788) (lf 155659)) (node (lf 2214830097) (lf 702645106632753168) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 117653516058670) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 111063492804644) (lf 1990771) (lf 1990771))) (node (node (lf 110511187370119) (lf 89620398833688) (lf 103365502009386) (lf 110511187370119)) (node (lf 11142328850567594819598) (lf 117653516156944) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 109958679560244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227422780) (lf 7231754255613330292744) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161240211) (lf 102259078152244) (lf 111063291478076) (lf 14161240211)) (node (lf 66524279136281) (lf 83570400428056) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 9298276008120105762874) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 136350381572160) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 900805692213428252) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 9298140915524447191126) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 828743699055018004) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1062952873400696868) (lf 7158066364012550996100)) (node (lf 352291) (lf 85765396856848) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 136347495530542) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986667575) (lf 12819185706) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 89620667023388) (lf 107764085456946) (lf 11476770955)) (node (lf 133603213598867) (lf 6862891440528599253016) (lf 133603213598867) (lf 133603213598867)) (node (lf 598041) (lf 1008926169741606964) (lf 598041) (lf 598041)) (node (lf 1056887) (lf 891787497707962376) (lf 1056887) (lf 1056887))) (node (node (lf 85772108734596) (lf 136347495333923) (lf 8117513256112264724548) (lf 85772108734596)) (node (lf 32439015923739) (lf 9150512885654113337368) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 117655261069376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 9395535884) (lf 3490073) (lf 3490073))) (node (node (lf 85835946946058649289785356) (lf 113262784528460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 963856087936237596) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 860280996443275272) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 6936777493816350752788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 102265520603152) (lf 1044956066809085988) (lf 13221601413)) (node (lf 15503646887) (lf 7516569616) (lf 15503646887) (lf 15503646887)) (node (lf 1835214) (lf 1135043453861691438) (lf 1835214) (lf 1835214)) (node (lf 13872528070710259417144) (lf 12819300408) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771370446980) (lf 981891931620196380) (lf 7453367412465659838520) (lf 85771370446980)) (node (lf 93089501971846011145191444) (lf 981868287690653720) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733373595) (lf 900819986133090358) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 8117369107938839773192) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 129755660517446) (lf 12282159239)) (node (lf 1548349) (lf 900805692213280796) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 109958679593032) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7305757406889440149516) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 113260637323342) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 9298275991627431346204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 882810539720867852) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 8560172037099036901396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 13087146000) (lf 8707745999584586399782) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 100060658843664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241804309) (lf 102262098051124) (lf 6241804309) (lf 6241804309)) (node (lf 8255135803) (lf 13556768842) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784712) (lf 13086851118) (lf 8707854095871248138296) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 1134990677303001112) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 1116994970222854202) (lf 6241869853) (lf 6241869853)) (node (lf 8657838145) (lf 7748524298456525225992) (lf 8657838145) (lf 8657838145))) (node (node (lf 88520954912905) (lf 109955995164736) (lf 88520954912905) (lf 88520954912905)) (node (lf 138551150198940) (lf 85769423585308) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 1135017065582559304) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 108861046964236) (lf 3522863) (lf 3522863))) (node (node (lf 516111) (lf 119857707090010) (lf 516111) (lf 516111)) (node (lf 13490512009) (lf 1008906378532012078) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817700) (lf 882810540257738772) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178857) (lf 765703198936973348) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 11945787428) (lf 1204357)) (node (lf 4362346521) (lf 837753097467133968) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 136347495432238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 1564708) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490004101) (lf 963859940656201752) (lf 8560181056392919564330) (lf 13490004101)) (node (lf 30240126951443) (lf 136347495530512) (lf 30240126951443) (lf 30240126951443)) (node (lf 712777) (lf 119852807847988) (lf 712777) (lf 712777)) (node (lf 139105067180253) (lf 8559919828922833928200) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946329107) (lf 5100699683) (lf 8707854098070271393852) (lf 1946329107)) (node (lf 66524816023577) (lf 7896107267041817853976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 109958679560256) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178765) (lf 8559955859918876213260) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 963880284506996808) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 1008892084880932892) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1117010363386036310) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 909808493555646484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 109962102112323) (lf 990899676335603748) (lf 2483101701)) (node (lf 1466531) (lf 85767007469584) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1135020364117164078) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 891817741525762098) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 8560235103986494619698) (lf 11476885643)) (node (lf 1089973376418857106) (lf 7600761203478323494936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967193) (lf 1117015860944044084) (lf 8120967193) (lf 8120967193)) (node (lf 1007727) (lf 1062924286098178056) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 138546787024931) (lf 8707854102468317904964) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 9298122867041077215256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 119854284357696) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 6936777489418304241676) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 123156241842252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 1116978477548535836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 909832137216704520) (lf 16712016073) (lf 16712016073)) (node (lf 3195211) (lf 8117369114535909539860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 109964249595920) (lf 15570108452) (lf 1006706695)) (node (lf 1908903) (lf 102258474123280) (lf 1908903) (lf 1908903)) (node (lf 6107619411) (lf 100060658843700) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 1044942878508122180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154255887) (lf 107212853608476) (lf 8707746009480191049784) (lf 3154255887)) (node (lf 31339772796967) (lf 1134990677302951960) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 9298059833138968330294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 7453313342881852227592) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 102265520750650) (lf 120959835799626) (lf 1253401)) (node (lf 33539064504349) (lf 1008892084880785436) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 8265105225299742343240) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707709956493916209164) (lf 3227943) (lf 3227943))) (node (node (lf 8117288054694580748428) (lf 1135020368882270286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 109955995041838) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 945860934504169484) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 7748542319452104507412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 138551552344080) (lf 115459861659686) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 109955995140112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 565269) (lf 5100798004) (lf 565269) (lf 565269)) (node (lf 16980598971) (lf 1062970471157170268) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 119859854393390) (lf 129754720993336) (lf 3422724115)) (node (lf 135801968320663) (lf 819738702581776408) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 900822187572265018) (lf 6510321741) (lf 6510321741)) (node (lf 141304157634784) (lf 111059801817096) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 720660063086346376) (lf 5100822592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516151) (lf 7379517370382741323804) (lf 516151) (lf 516151)) (node (lf 129757943210180) (lf 1008923970718318668) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375413) (lf 111060070252556) (lf 3375413) (lf 3375413))) (node (node (lf 1319063) (lf 1135026963804553306) (lf 1319063) (lf 1319063)) (node (lf 15638012041) (lf 102258876825646) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 1044940126843371540) (lf 7449927727) (lf 7449927727)) (node (lf 3178861) (lf 891803990382395428) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 909828284765110308) (lf 1204359)) (node (lf 6510092321) (lf 927825091356721168) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 1008916274136809518) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 11140849702) (lf 16846315699) (lf 16846315699))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 101167015591986) (lf 1006739467)) (node (lf 32439284424723) (lf 1117010363385823248) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510272537) (lf 138546787221556) (lf 6510272537) (lf 6510272537)) (node (lf 139104127525053) (lf 6936642379230459625480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3557007381) (lf 113260637044788) (lf 7453376426261984362564) (lf 3557007381)) (node (lf 16711622839) (lf 9298059816646293913624) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 117653516156992) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 828739301008506892) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 1117002669690388552) (lf 14698111115) (lf 14698111115)) (node (lf 6778593349) (lf 900805692481929244) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642341) (lf 1117015860944175200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 1062930883167944724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 10939662403) (lf 990900775847247908) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 3490037776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 1008926169741606958) (lf 13893197967) (lf 13893197967)) (node (lf 16577781943) (lf 1062954527366152242) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 85767007526940) (lf 127555295051826) (lf 1155085)) (node (lf 31339638579221) (lf 9297861658262689251352) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 1135043453861691444) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 7231889363602151653384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175943) (lf 100066497396790) (lf 129755526299716) (lf 3691175943)) (node (lf 102816351084699) (lf 9298167903037351002136) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 1117015860944044096) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 7231952416195958210572) (lf 3440927) (lf 3440927))) (node (node (lf 121506572230805) (lf 7516815427) (lf 121506572230805) (lf 121506572230805)) (node (lf 113812943986823) (lf 8265105201110486532124) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 1062954524547579912) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 6936804515414115024916) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 113262784528400) (lf 97867675353126) (lf 4764852231)) (node (lf 1908921) (lf 113254932578320) (lf 1908921) (lf 1908921)) (node (lf 981902380672499858) (lf 100063074762804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200363192) (lf 945864786217418822) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 8707755016679445807160) (lf 13892706443)) (node (lf 30239992635415) (lf 900803493190074392) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 9150548930943806783542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 7231970428395444469768) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677893641) (lf 963877535123947578) (lf 120960372670546) (lf 1677893641)) (node (lf 68723839311925) (lf 819740897712701468) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 8265123239698251857992) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 7748515293456293724172) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 1008923977362178134) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028805) (lf 119852807651374) (lf 7047028805) (lf 7047028805)) (node (lf 62129722712141) (lf 12818939916) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490145) (lf 8560235087493820203028) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133315338245) (lf 107212584681496) (lf 129753513033766) (lf 40133315338245)) (node (lf 1548429) (lf 138546787123216) (lf 1548429) (lf 1548429)) (node (lf 7986667591) (lf 123151745286196) (lf 7986667591) (lf 7986667591)) (node (lf 16846250171) (lf 15570821224) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 123158389325870) (lf 8117450201319434911804) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 8264979098121896673304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555702301) (lf 963872580610654266) (lf 53332555702301) (lf 53332555702301)) (node (lf 3219847) (lf 120955406614536) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635262088) (lf 117658683621440) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 70922862567481) (lf 837755296893321244) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047274535) (lf 1117012562409111628) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 8707854071681992327180) (lf 3178809) (lf 3178809))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 981886979388424238) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407344877774) (lf 105014769303588) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342701) (lf 828755793682972708) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p35046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe82156c02f23320ab417e51eb816210528f4c79323cf20a43b451e58a3a14bc0d891e38fb61cce4108732a3c305240be51df8dd614742f9843923bb182c8edc7bb0f89476633986710ac1475e0588416a3ab079c07651d38cea143c35351d1830e13128e7c5f50c1547360588418a397143c8e4c36d0d51471e28e821f238614bc8e2c79b0fbf1f843ef51c3843e0e228e0c66f031e0cd21d4c0510751077e3108111056907760ee81f503bd3fd62a18ff50bd108f62b4823ca37f161403183b6a36345fc8b9c08720231d24387c81b0e1d197e21a844c8cb7197c361865aa00b1fec3a54ff58fee20643f24fef8b82179a7c5c22102f11e961d085e90f4a1fee40887fa8e0b1e9c3828e0b8e9e45fa700c1cf158f013406748eb8c82054c17e4755815a1d523dac74722fd08fe115823e8f5b1ed440c87a08eb71ed440c8746847700fc117856f04751d5600e80150156026c3a9c16f02d2082a383c61f0d020ada37fc64102a6123a37dc0c90f6a206438b45c5809e0ea2097c67509b504a6097801702510eb61cb83ac8b8716fc21185e8875b175c05d841683df19fc1a340af8206040410540038062000c0578393075a00dc2ba9058815f171401c80372381001e2d280af0ea5000e00180d700fe01f406c80d1006e00d401885c50e0e07bc1c9800704f63e2a003c70703de00dc8e18031072646c413d8031208a401400387ad0b861bfc3af90111c0237fc35545c39fde3fdc80886fb20090e9e1c983a683df00e401b80351f26382470580310b8640443af86ff0eaa1eb40f790051fea40cc1ca86ab238d1c2e012916e8e0f1c2c38346ab8376070c065820b02021d6a354c6a90d821aaa383c037007240e447587068eb708cc067802f03761d6a475c039006e00d47c980790062001c819839507da097c4758b4f158e070c0659009a32e05f23adc1c322e51c1e12b8ff480131c1c3ad40078012001c000858504920ed43ac87b18fae1ec23e0c6bf0c16209c3ddc82910051eae40c87b48df714e43af440b8df61eaa0f7c007000215fc12440af90321fba001c0d701b2079c0f18039006e00cc01a80310012001c00181a50b8a07bc06780af016240248df85c704de1d9438287bb080e102c27981b108661cd440587c0a37f0a0c8245009850640220f7c0370b8a069401880cf015e07bc8df839301ae01fc06c8035238a3e2e7c590110ebe1bfc3d6900523623e528e3d1bb019d47162e281a5238700c4067802523851d7640c875ca38700c409651c1850640ea8dfc1a50b8a00dc01c80350062033c012812d1f2546f634485e8a377009409651b78aea0eb28dac5390f6d46a62e091b6a023001c00185c104dd401e0a4820aa00b002400090038afa0ed23f8c5a50ee71bfc3f841ef83de1c2e018870b236a46ea385c0370ae6415a0f7c1ef007200dc7fa8257207114e637f87ac83df069406b807f01b200e401b80310012001c00081ef0a7215fc12487590e0a1ec41da85c50b860e4c06780af236240122e2c03700663cba29cc039006e00c48d485392366170e13d90028a7309ec803426d87260eaa0f8c75510361dca0f7c0d700fe07c40f7800700060004136857f04921d4c3aa86fb0dfe1fbc3af826f0a7217042e185c50b461694372860910061c2c41386470d7d09b606b803104da46a480891bb236a00e401b903ca37700e401b8031207246e61c983aca36f1fdc2f45011807200dc01a8007000600042a4854d236e15cc2b890111f2640ec08285c104de1d7c37f8755048e0b5415a51b78a9600e401b8031000e000c0009039050641542e0826f0ebe1bfc3aa82490b0a41048d8c3e7074d46be20391ab0ec946a601c8037006600c48d48f23236a3caa816c5e90f6a20643fb502b90361d52136c0d700fe036401c8037006200240038003000246c412487550eb21bfc382875f0f6209b41da8329235e40b481591b38ae646d28d8c039006e00c40038003000214f4137875f0dfe1d5412382d720ae46c48d991b587260fc41d451b384be406a8d8c573207940ae13f902aa05b09fc81651af807200dc019803123523c8c7958f2507260fb41d451ad820a04b28d5c7050f7546a679185731e55469e40c87528eff1d4c40c877e8eeb1dd48d2c8110ec1468e083812ca34303c48cfc7dd233b202c392519b829a05440175199829e052c0175197828a050c01751958cea065c26d519381ae03ba1c3c373070d1c262fa86eb0a3e035c10e852f0fb21f7438587090f9e1c9440484c501da109c3045191816609da665c10505692be657c8ccb062a0c245784ccb95f2332c1838b1095f30c4c182831115f1463e25584a9092a2cd2868c46708e643428c6c1f703fa076a8c5d18b21a61084871518b884a10ac86751899656361424f8d78a30f08840a3817ca30b064c0cb8418a307460c872842d219d460e213842121ad43ee21690faa30306fc0e3820aa22f07e40ff81da9eab3d547ab842b222d3d5621684291ea945fe115823aa2fb08cc2a882ab04a145e68bb917920620af48535177a2ee0aec1639016a2f70e641c991131eb2441488e842d136a115c4d85179a19645de81482c1213d45d6036917380e2082a8b8c31d028e05ea8b7c04d02593f7623484731fb900ee01d916f006600dc783516f80763a7401e8e86807700d401d80411d11) (ReplayFast.packedGroup 6 0x1e92384c4e50e11002611680088fe70f743f9482784264792410c0372361130628f84c0903f0dcc8e3481b8a3e490240cc427226d205605491ae8c270de4309481186e647e2405c38b23d91f862e391f28faf147c8e847d3871a400a11ec22b047908e6115823887130dcc1c4428d86f20a32138c22f04e109be117826e8f3f086c8c9452f8a3a14ba1d8c38d07610ede1c683b685db0ddc176424b845a092a124c22d0491091e1168246851f0de41474407871e101a174c37705d10b9e1bb82e685230de4148428b86f20a2a153c231054d0a9611882a4870b0dcc1c2438386e60e0a1c0c37307010e861c583a087670e341d943b5871a0ed21dcc38d0771131628f84c4886f148c21b473b8f3e1cea3cec79f0f391e363cf878c8edf1e7c3b747298f3e1ca20f9c7e103e51cde3f087368f871f843e147cb8fc21f2a3c8c7e10fa51c9e3f087268e5f1f8439747518f221d4238fc7910e3d1c563c8871480231f5c008471d8fae1c72404c80b10111f2640587c88ed7202c3b54779902a1de207fc82101fd2006410881e8fa320843e847bf90421efa3c2c8210f091f9641487e48e0720a438147cf90521f3a3e2c8290f891e0e41487828ef720a43bd478f90021e3a3dcc8110f711c6e408871a8f03206c3c0474590321d1237cc8190df11afe41686be8fdb20c435f47eb90561afa3f3c82f0d7d1f9641386be8a871f9c2a147458fca150a3a1c7ed0a851d063f5854283e71d0c0f9473f8e8207ca39dc74503e51cae39f81f28e071cec0f940ff8e5603fa008c70300211c0638080108dfb1bf400846f98df20042930c2130a3a14bc3ed8821103e497e334868ea4bb01448dc433586ea0cd219bc375066d130e28f84c28873148c21c4405871e1012204c38f0811100e1c784029fbb11dc7ee51b7872646da928c52724a148fe1bd923e87570e4c1d5412f8a4e04ba910c5252441481e2949206a44f08d4913521986f6486290fc399243d496e10e91f6a3871bbc8e152038b8e480a8f5c39723d547c631091f0a39b0e5c8e64707846e1c1a8e0c3752381475e1cb91d6a37f0e348df43a987260ea22e2c3930b8907be1bd81eea32b143c8ca44478a56111a26bc52709ad0e961c983a488370e5c20d4415872e1052209c3970825332e11b8cca85f70df417d42ff86fa0bfa180c37d060111761cc845c869b0dec1a6434786f60d1a1a2c37b068909461198250a32308d48c842b1846e0ac215ac237056911961cc846488bf0e6422f43cd872a0f32249c529092512462948490891f14a424742f986fa0be217ec37d05f90ae611b82b8856708dc15942b7846e0ada13bc23504ed0f3e1ca83ce87970e541e543c7872a0f1a1e4c3950791105e1cb841688330e5c20c44638732118a245c52909151236294848c8a6b149429a44df8a4e137a26dc52709b5136629384d889bb149c26e5185872e4612926c3952499492e190924a8dff14a437f41df846e077a475c37d11d5496602791b2a4af0744094472d902a1cb239ec73d03e51df640a877ca4ab06540ea5253844a05f2928c19f025d493e034807507f1493603a8597079d492e1be8637028e0bf2924c6750a1e1a92230c39908c148ce0a49232a48f08441a99245830a06ca921c2130fc606cc39cc79f0e7149060c7866f08ae130a91fc677068d48f625484991a590eae02583aaa47712c4254849916613a961be814705f1204e40a88129d0f48ec75281ab035a3a1a752cea5034e3a5291dce9f1d1a06a47704f77883e10b47bb52399fa611ac89952378d861b2435044618c42118291ac19301960752919c5290c7a0f0424850779f4e41dc2389070a4633f1c917d11308e24412230c11108c148b627d85051b0948ae1fc843b079d48a659580c5145113060c384570981489e1cb85d70ac1489629282250de614d21a4c37b0691488e0fa81fd02e9488611285348ecf1e443b3521f820e118a2c8c5950b221b62151c231054548761108174a4370e640838460a43319dc1a45181873211823f9c57d00ba169404487f30e271f5c38946d18da61b448c047bb8c161da63dd87688c27035c14740098b06184c1708543049600243f6434b86f60d2a90bc37b0cee0d2a90ac19503b5484e2888452a4231b74347520f8ace16927bfc22f014209c27b9c3f908820f3a7b2cf731eca3d8420f8f7e9ecb3dcc907841d1ec9483e2118f739eea3dcc2148f5ca41b2be4906920f18a60c5c630520f86160c3c641520d95f22bb456c830d15b9482e36486c10cb9482636f868ea40f052424751af871e171c8d79202a26f10942109136a40b07d40fe8176a40708bc05482708f4f1f5c3d3520183ea07f40be47e9885210ac74c46838a9e15443414761823e06ca392c21d0dd614742fa837901ae0c9c3ec87dd1052202c39d8769104e1c9440491ff051e03b407786090c16099c2bf805b014200cc2e0856504e21d943b087d710221c0c3f487570022150c125813b0c5a07cc35f81810cc20d2a8ffc5f506f2035c14651fd8dbe199c2f284f10d2218248fdc81f104220128fcc6e3070947de28e86eb0a5d1aae06586ab00da00ba8fac75d0e8d194e8ec86f10db1194632886530db147ce054826e8ee320643b8417fa07a15b489f417b82f607dc0bf51f182221192175c37705d547be38787a2a3870dcc8e151ed8072)) (q (ReplayFast.packedGroup 6 0x19a419a537586d2485a9b9c6e109ce14ba9b8c2230a694dbe10e8c70a6db142495147858f0a1faa8fcd1f90d294a8e1ad92a29b3312dc24f8d98a6d717cc304473590121cd29b4c62905d94d9e8b6864d21ed4d9625484a71639124e0a98492a457199c915515583220752894cf65103244a42169154a6c712dc8c4410b821e042c105536187e647b29afc1370272336a9aec66709da48229adc21706be1b8c1888384a6b30dec0ca820aa6af06541a5492fa2fa24ba992c14126494d569979178a6a7014409552f3a5e60e8265bc36b196d49ee10f927aa6a319bc94f534f832a48629a6c30514e14d2e10d91ff0dda479c3c98388a693061c2778760a68f083c36f80c517c94b9e3f292e6a3ab083c393873723a94d168cf80ec926324c40765339a672066c158534380b6092a99cc1df26720aca9a0c119041a06ca99fc21325c14cf63338690a6774c640d953398c3e136a383c6c90e0e0bf23eec0490135052e0a582f88f931f243ee533786ce485299ac2f90c760ada999c29523814cc614a8334a65f0414158532d82a61242995c14909214ca68fc868ea4571b84915532787320e5c26c53258c5e0baa49ac5f30e421c9c3e2880d12694c8e00f8124a6431cec3e6531f828218bc8e3531d80f203ba98dd26b01dd4c6639b878aa547061433492a3036949862809260a62f052489b5315830e130a989c7730a851d0621c84370afa1d04204531183120cd2985c27100b600443b252b3822a4aca979c5a525cb1dcc3d152d38cfe09d41a552b186f64bca945c04923ca00ba8f6c04b074d474e2c983cc997f051c0bc4cbb832e14340ed4aed84e62bb2659d2e5086d32761c381b519071cdc3cd4c7181b203b2630c81509892f962f292e895db0aa40174a698322064c017493588720f6430546a794d24b4c65d92b10d4e2f92497c2f305691a9e64e8cbb15da24bc5348c8326161a9c6384931a33a1cfa353c5f501ae0de49458935126202fc06680cb050646c407685e50e42467465f91e70f321bcc8e986a70c260e2465986c90cc20904181851f0fca0b6c95e8c6098e324bc576822319763274641928b242a31c48f68cbf261f1bcc29a530d8fa21f1a985ccbb0bea32744978aed09c214342888cb3197e17943338609100a4c26400868aa5cf200c30452b18dda320a65bc195242d24ce1d78438925f4b9c65f8cb7197629a410e8aed17ca035c6418c9d125e02fc076919d0fba13dc92d492fa6124a2c8c684f70bea0de4375821d0a3a4a2c499892f24b6207c8e287d90e4a0c0c8f38c7123fe184c19682410fca188c16d92b0a6134a2c499892f09c2143c92d8cb30e4a31c4384c18f0cde1c22983d1ff260b099c14253038d861b2435353018bd24bfe38f87fea5fb09dc14252e7996e32ec5348be5190613e410e928b126624bc92d91c50e4a4b9a97dc3fd0f8a10da8f6c6ed25161794334835525b2138427891eca5f318e436c52f787fa4bd62fc8436a5e719ec1a492f18c361b62977c5f905194bb62d291ab8ee61d223a0d1ab0e8117562ea8276a5d719fc1a552e786aa31c28f6d1ed03b52dc633a850b0d4d2bb65b88c9d0a0a4bac65f8cbb14d22dc464e80c5041e4a2c5f280d701da1c84391919d23ce1ccc3cc91ff04ce320c37692e7071231c41819217030207d40fe81b10226046c0bc8aeca5d732ec5348b71193a031410786df0bca2f94974c0d70bea46c2973c18506a606d294bc361252d4b9693580eca5c7035c07652e18a024b7e370852ea56f0d8495b52dd841e13ec8e250078a52401a96dc6e325b30e1c96bc69125ab20043ca52cb82460484017528b94d24b2c1b68c9d19760d3c65f86df0bca320c10d928aa5a7086c64152d1810203ba38cc0c90b4a1dcc38c52cf843e4712965ccbb259629a2966c5f5254d4b2e5b8820f069e320c941879b0e4e1cdc64e80c50a0a4752964c04f074d4a9e37692a6a58f079c95452c58ea21ea2961c0ed23fe4b068f38720a57f19bc1fe84c4a57b466417f52bb81ba10e295cd1af01d94ade108850123894ad634084dea567060c0d952b185fe3182957c14705f949e62f99278a55b036421c83dd0c154aae06b92a9870e49f407652a7a5064a969398608a513179436f8509030e199c1fe869125121312951c6910e731ce441252a1836a499e93380eca53f063c262529d83f208140bb529b828e0bfa915d22b0a5d47568ea81b4a53315d41d252978dc60e1a94ac19709b94a4e2f98436a523165c1e6528f830e13d4946c66709894a2e1c387950f32200440486090d6e140c34852898f22208a943d0050bd14a16406860a8c1b068434084dc8c0f18343588606a5070844940c6ed070d49fe34886b70c1149f6393879aa4f71bbc1c351c58dde0e1c8e2852ea4f3036421b52779012182a93ac1b523c614ba939c79d101d1cbe397879aa4e314bc937c7df101949b68d780eea4d71f1439052698bf20a3a933d19d0e69499633384c2a4c720043f55241840a05f2915c69123f320043ed51f3a4b6467c07747678ece1d0a8f6c197196547960328067041547460088740a343468492d51c783e61f9a8d8c0ed0c1246be394880ea26f0eec248500381b203ba418c1110c420ada417c177105b004c00f812c9057200434a472586f61c92355c04d0d5520a61cb922a855b0df415647a58716) (q (ReplayFast.packedGroup 6 0x179a72ec3dd1b6938ae2be83dd00ba38aa72bc4a5076d392e32685a49c7315b46e7c03722fd36ce6d980390066373a6d9cdb3007e36a271bc0c925fe170a70ec7650e3a4eba034ce1d04ae01a2708ccc3061e3462704c55704ed380e70193b51c2137de0e780ce8ecf171c3b3920287631c4c6da4069876201a46ddcdbb0ad2159c7044dbb9cae15bc7094069876201a470e472b8efa1caa6dcc54f0bdd36de1f1920e9b630dec1be810505711c169c887690c250966263845c80d3385c034870527b2399472c8e7f1b6209646db8645010f0114043823e9b6f0f54022837d064a055c11f874f0e2637046dac05d011136c636386d30cae33069ea86a682bb01040ae937e8e0b39643828e168e87055c9d447058e0a0b0416282bd0e851f4e009801f02551d0e02293d906f6399473f8e531bf6393c2be83d504b2370402e8e3907421d0c1b7869f08e639e23a1c1d1039a39e42158dde8e0b1c1472140878e921dcc9cd406980d239fc9ec8e651cb21c147018e3f008a45fc04382551b611c161bd837d05660ac42a8860f803e0942034d3d900d2395c7318e131cfa011412a8dbd07ae183c6ed842d0e0a202a307d3d91cc60f5c022860f1cd6107c40587a90ea2094c11f82bd1c95183e9ec8e6307ae0174022837d0e8645fc009874704a2102c307474381624f6473183d700ba0114129917f1c961d3c38987a70112202c0ae8429019e37dc0e78e748c1f153c2bc91d7086a0ed2118c0a1018d01a671b8e5d00d209546d9406980d209546df406999821d0c71e80690b82397a034ccc10e8601a4307861704611d0e12a8db6846301149ec837d04aa36d46dc83d522fe1d3c3d383a1085210b46dd87d31b5101a6022838b00d208c43a14cc1808a0e2c0348231083e16fc8088cc10e87168c3a14069a7b20df42bc857d04a201a46da5011883e01149ec823f0e9e1e9c1d083d504aa36d2660c37b06fa0a6c14c8cc09cbf09546d74e5d9c6e09546d64e37a7b238da659c70507411f4e26380b108c6106400f86018a9e0942043c03907ba1d3c3d3880b085a107c04345a38ea245fa043c57d07ba01743a3874f0e92102c38987730fa6022404385a3042a03643008cb29c7b0dec71dc5d7017609da71bce591cca385c02283e31c6d38e61be87a90f461c543a88773011208f42d28157062a19141928e4e9c6f15f402e917f0e8e1d3c3a4840b0e261dcc715c3b7011238a625285a4876338749ec837b06fa0ec42a285630a8e15242b9857504a2015400e801f00d209dc15c8dc11c520f447328e7f1c86385c7418e2f071a15f411880370b8245fc3a3840b0e8a0edc30b847b230239c2714ce1d07620df4713c54504a2004c1d34e0fa62616926ffc5c10e8937c66f88d7726c62c8a6fac5c7080d37ce00b91b89be311ec8c4849d094a2c9a6f4c54f082d0ec61d88e1c9bcb15a4976823c9bc740440444dd78dde139440f4dd1894a12dc54e4dcb953e28a424f8aa49b9340448bf4dc78a4603740f94dc58a721bf26d5ca15061a28621d8d3d9040e0dec1be86d323720e940098015002e00c4028804b009e09442a785510af216bc13b8dc7082e10d42489181076237142358dd687631b4c103849123020dec1be82b91b920e341d88df71b56378c6f28de91bea15a402e822b014203f49ed917e87630e348c0837b06fa0ae46e880a11b9636c46d682c5076137468c0846b1c550ec61c683d1014208e46e587471b72102c23e83b09b9337c42358e5e9b8f0dec1be82b9040e1b4c6e38dc9071e028c6f98dd11b96398c7138e0d1c6e15a411785c722fe12443a391810e8a185c72f4dd1871e0dec1be82b9040e1b4c6d68daf1b7a36c411585c70ad212448bf91810e8e37446dc4df3871e0dec1be82b9040e1b4c6fb8de31bca37a42b4822b0b8e12448bf91810e8e37d46e8c6170e89372e02e837b06fa0ae41e88dcb1bfe380c11780f70df2057c38680889b9701741bd837d057208ac6e5840b0df20edc07c80f708f6460471d4dcb8e8e4e148bf82c50ad238f26e4cdf31cba38a46db8e0f1c720e3411780a100ba0b1407b93db2709371e6ed8dc51ba2372c6ea8da91b8e37241c68231058a03dc02e80a9047a4f6e008874ea7b30df49ebc59700ea09429eace4f0c9a39fa9e9c3eb07554f4604d93cf803a033a9e6cc8303654f2e0b28088a79315cc92e53c781464f163a7871d01914f0e21d83aca39b131c8e653c180d60f329dfc0a90b8e10229dec0a301914eee00b8025019d4ee61f883a4a76f15cc1d253b586f60df4088862105714ece2e685eea7574eac06353b186a631ca9d7c0a101914eb62e08f7ea7571c6c3a54b6196c62d841aa8b72a753191419253a7864a4e9636386d30ca94e8e1ee857d274301741db539f813205f29cec6c70da6195a9cdc3d50afa483a9ccc58b07994e5e083812aa72b315456f830b18e94e4e1fa857307554e462fa8608a71f0d7c408538d86ea19a43f2538ba71631d41aa8c66a7170d641af8ce6a7131bb4954c21b25514e1e3ce87eca5e3187c97842e98c520a5418482e88d2319a43485385808208e29c1c225029214d43618490a703166c98e83f8a5eb037497a5329829205da970c4e70cce1b8410992e106c64ca29bfc089202208fa9bec1a10d02136a9bdc6f50cb14de637a9370a4fb49f41c45377830a) (ReplayFast.packedGroup 6 0x52f601b942b07ba01748b954bb82a60bfa30ac6150e8952e6780913b07ae452a714ce29237d32ce0228cb2a33f467c07442498b0a09228acd1591f06108489d54b784220d8440854b58fa21e52705c03d1c1608c2a59d4b11de20f4c77554b187c20f6c89154af8232059a3adcea7058a3b420dcc75b081106de0db81e1037152b6020917ea9571b2c36286a2a95304747de51e38a024cfc8f181b8a4c31b849304d979b3e2d0424f8d96a94f29b41848a58a94b2c3c18a8d42a947012c04d5049a0763cb42109048a94318a49c35499a9322d042558d9ea93f2c442558d3ea93b06841a6549b88523c8aa4cc4b109522ceaa4bcef31e060f54776536589564d92a4ac4e10d41524e3898764a923107c405548f8cce1f92a46c7590f6246faa45d48b1d5a0f4c757548b87b60f848195489884e10daa43c44100ea0f2aa3ec01528f9521601a8eaca90719ac2045481815e04928f7c3dd07c6448a3abc71b0ead40d68f7880a900f204c4034f519ea2107c7a64f279e4e40d42138f229e4f10b420f8f26a8ff10847ab547d803a026aa3dd13f22ba10847c3547982120ad2a30c06b07951aae11986aa810700dc04152f38ace4bca6d3c6171b4d1d9e1c78766855b157415647a58ad61e92a2bc21b28ad506601f9418a457139c91547058bea1c12043c567010d0576165815c925f01c449752ab84364aaa930c35924c148ee2c39460a31f48ec8c75443843a510a6e8c57f1ba1371e1bc8dc6a5ef037497b52bf831e4afa971c21b25c5471610e91c4a8ef15bca3b5459829e5162725c1471c954bfe02292fea6ef0d6c9bb529784224a5a65dc2231975465611291e08fc308bc3f045278a4e4652a3bc045074151d60ca834ca83b159ca0e426f814217041375473898e1062a38c0af02594cb6320932ca8df161c2c486d8a8db18a417547c98a5e1f2421c51f98dd617948fc933ea8d7009400b81c9019d51a60cb84daa8cf0b2c75c546580e60f22a31c1fd03ee075aa30c5c90ae21582a2fc58f0795517636b86cf0a520544248945b80de082aa2cc24d05fd515e1c091e90c25515685982c51fa9372685f82c51fd5020e6e4808291334bc415b4897912e22642b054538422086c10b8a0e93ff279424f89fea8a3047455e544fa89e047c08d8adca89f2ac408e8b62a89b0d441a98b6ca8970d441a98b6aa31f463c59e918f0936364aa24c29505a1511e2eb80bb0a1e1062956c5f301b21e6c3cc87270f96202495680eea88b17ec2b0544381ae4d1492d481f8dde207aa20c0d90be610e2a1fc0b9099e1062a1ec6c50d961a82a1dc6f10ca950e6272925aa86f17cca035435842606d2a19c45f1be715246f954318a92005c136542fa7ba50b63d8874ea85700dc9f645a38b461fd2a14c03700b6509e6e48088a84b013409553ff8e2a1eca9bfc03700b64dfa972d2e527fe2ba2972c49d096e2b928d0c21d234137fe11785651bfd483e972920ea5e70f7c979542380661fcaa10c0250249208602d8820a83f0414092541d87c6202aa0dc1730251168e2b485a2a83310841ef83a08e3f1c7c1d05321a64210daa0bc7cb086d505608282b68a571494295844ea82700f48bf43b580c616141da47018e021ee420346fb8df6102238fc7a90e3e0322a08c57524b9106e05d85d70835503e082812aa5df0374977526fa4de14baa06c71b0e21502e37685f30436502693b8388a80f1bac92d926fa4de182aa02c0c70e361c023c2c66f0f0a4ccaa01c6ed070549de93b8798a8034b54347408b9b92022a9ffc4a519514ff6083845ea3e30e648f853fb8b9a104a9fcc06b07914b1e379851126e1327628480c5041e1b7c1b092c719394fde34081a106954fd61b0835b15f54b66371866725b14a4603a92909c970c7417f4dd187be159c7254dcb9ba2372a124c06304914fce2c583ca9c171c7470553f1809601442358ea6a7df19d426b53ed8ad245fa9f5c5cd082d4fa62eb8418a7c3013c0258051006200542ba83a30ae611ac9ec8ea70a8e158c78d93e11f423f6c20b917f086a1d1c20593dd08763f529f3c513032e146a9f2c5130a364f8e0cb84dea7c33fb47d0917f0e8e1eac9efc65f080f028c2df8406a7bb15f41ee805d076947d62bf93429d8b15f41ee85a486730b141668ed11dca0adc193833923ea3b12203c427080d47d62e0917f23ea3dfa9ecc46b1fd54f4621683a0a76b1b2436186a28927190424953858a8e151421d83cb003a105a816c0a30b7e109c8168406a5ff00f401b8e8e9ce309cc0ce83449b4f03f416082a51b4e08fa71ad02b0e913896263921e9bdf15bc022823e9b4f1dc43a340f781ee09fc6ef4da5883e3772628c2111939243e3a883718ade01148bf40f79ca6377c70b8e711b4a37bc7388e3501ee01041608da700d208b41bd837106fa09ec7128329121e2f4c6328c51050e0b7c12193850e8e1be452b80a525fd4ea60af80889b4b390c6d2827b1c5d3696160856f008a01a41bd837106fa0ca411f8bd318ca31443a3828705be1d7423b8da50506295c6fc821b0b8209c40528930902f1e7440b539b8f3a0e229b1c6e907114c4e2638414a5ff086c49851d7887611328c4c5510a9216e2808c04727a140162b885b89ce339649da84691ce139e62f291b09ceb01a412082649cd7016c0444e5f802e007c04d45e7a00a)))) (q (q (ReplayFast.packedGroup 6 0xdac9a74339807a0ce26adc5232641355e6878f7293ff355c6b484951ab52776220945e913f227c4ff88a6913f571444f84a513b9571625b849d112d355e2548d56ab87132c0d155c193c6115c4f85517aa2e1bfa91cc3bb26593f8e91c847708d23f8aadfc04b236d56f62ba83aa8e5f1cbc1c055bba2c611c47f5559bab363e82681c3531a0556e624a8b32a4e31bac9388608ab5f56bcac4539ba736203aadbc42d0f4956d62c784410bfd56cead79280ab633a441ea8e96ab5f49cca864df5815237d2ad6c46b08ea457aad5c46d1df556a603191d0ab4f11a48264ff780b601747fb52c59bde4b14a3b55a58ad245b2ad1c56b0ace4152ad0c5690ada15bc89d559fa1b211c4875559d9d4e3bb42388efaab3711c48265545809a55126abc4991aad2c666ab849b1631553e1a9954ea4df1bac9375599805608dc91f81a2a2e7016c01b9173047d565e2348efaab2b44fc2349164a0e7017402d9072aac71884ab14ea180823a82ac9c56f1c154c062e080a12602031aac8c56b02fd546658a84b11aa12cd659a9518a4ef1bb493b9282aa9f06146284b7baa9e2deaac7d58f1b09561610b83172b11527ea4f84b12b09563e2588b26ab1b12ac55a558b8216117aaa7c3172a9d54f62d0860aaa3354f4258849b1ab54d969b29519163212b459e55898dda0e22ac3c56f196556162548b0cab070f5c7b55581aa324d94586557f8d8a1b3c32b557d8afe3792302c6ed0c0a55669399280aa1b1bb43044d0f872a0e4c1fc4b7b96f60c2c55e47bf8f7e1f6a5e7cbcf06aa0d845c54bcf979e0d4c68753498d9e5562415c35f1056543298cc35723824c649a4557b8ef25122a36c2b50aba465a93ac1fd040a02f48cb512b8ba210f42095129a8da079419a4f65843a49d240ccf6522522064217842b22554afea5a92beaaf30d646745417a82e1e6a93ac0c509fe49d2415c509105529fe53f836314b155de031824aaacf0d7cab346918bca1a42abac1f70a6955ce1ab8359173928c61ae835114614a562869294a18b430c864841f21895536374954c8e730d8c39c5571842e0834519556f8b9217baab6cc8506123332ab5cc1917aa0d645fb5569832a0d9c1a4556786b233b2ab2c5ed0ac1467e8cf852eaaa3554458155638222118aab0c50b0d415576aae955faabe29f418a8a18aabf0c441898a28aabb1a9c52c83171425529e189830d17a12fce1828bf2a69b4d34a538a7ca69b4d34189830d14a94d369a686a69b57011c04d4a7194e236ac18b830f14d929c653e8a29061629c251eca3d06be0d845174a3d947a0d74535555b878a01daaacc4412655555e60585e51831546625895189b97055c6e555558032009c0675553877e01da9e7c013279d554618a8c7485230374148554f95620c34556533b852a4ceaaa6c6dd1a81552e1ab8cee99cf0d5c67350f3a1e63d1c21690d4aa931ba41c25545820e049aaa1c13705cd365e6cb95452a862ceaaa3c5e522d5551625b84a51b21550e24e8b32aa83163c1e74fd188423f42a82cc7b18ca206c63e4b89971232046768357173134f637386e91a79514608f9450a20317946934ee38a42541276fcee307be0f9476f4ee3a2020f84771553f86c6351aa9ecb1709322c7259ac4af095a125c59a54a5a94a3202a9dc58f078d54c62a29530aa730b0c84f42ada8b20ab2a78d4fb29e12e361a8835d06be2e32a9bc31706262b7aa9ac31319a9548637486ed1ad9547ea8f84992a413dce7b9858f07f1344e259849d1a2554ce2b88586aa63151c2ff552f84220d74a868c83035d54b61ae835f179d54ae5a3836117cd2e265c48b6f06a631ba5c4c35d06a22e22a8ec35d06be2d725e6c35d06be2f3236ac6d70d961b54362951caa5302b4055820aaa4f004c00a80e2aa4b043419d82b0aa470a54992545d8d8a1b3c995945d0a69548624b8d18aa3f34c42568d12a8bb163ca2e551d8b2209428f1c21323c5546e55c811f15d1546625584af1ad1545e0a994f90601545611a8237130652744a8551382620c0239cc66709ea061c39c551186ba4d22a87d2f729931f2c3cd54878b1e521aa2ed4c928b95436108835d0709542e2a885570bfd1ce60d987392421542618886a6aa0f06cc0d7842525e9538e28394e2aa0b189c9c655038776122aa3fc233046e0bea3f5d38d0cd20d6c40e868e8fa31f443f553778a0e4cee9bb835b030a4cea2c3c5870b71511601b9173285517f62fe9444a21b4434a3f9102aa033f842348fd0a9ff4caca309194a9fb013409354fb87320e5424554f9846e0e643108560a9ef16dc32e54f58cde063c26154f3a0820f5c81c54f1a3361242a2ed461078e0f2c994801f28ba06fc09654ef832e118a92fc35524bd53b6071820aa9d7084c51954e9a57e4c3497b54e7823a046c5a354e58cce061ca71c68f0e7206caa70c5030d29537e3be82eaa9bb046c0db54db8a1e4a523c2c51f0f095366012801f01c5535e0a98300a3c70d8c8f154d5823604745b754d38d8a1b3c32a478586ee1e12921d2430a5d37266e490568eb71d6c75c54d1a91a0922a67c4b1095e35b2a66c1fd0601532e09b946c8dfb1c3c37e54c980260f2aa63c4dd09ae066c8c05455a8aa4112a62c50b09b9530e1f183dd2065022e01b808a905720ac3ca54c1a3063d2479f841f1e8552fe0d0819908c5) (ReplayFast.packedGroup 6 0x5684aa6903b0aca40e257dcb1306b22beab53caeb060a2c3ab52cfc708ee4412678c36319e12bde62f8af706223322b51c5930c6a0f3ab50c4a91a455a7e691849d1a3d59ce0659420ac2f20c447553e1874e4f841d256158292535e31a848ea83b084c274852ea7ff13fc93853cb8c82535a907c3e3241e50729c2d673207942ee26395629c3b38749d6501584ea19fc1a64fb980b64f2a22cc05d0722102c37c845927453ede2cb825311d609427dac43b28c93ece2e984cd08313ec621d90929d9718642314deb816a10fc20a4de7a7fe36d239ec3690a3503fe21680ff215d04f626695c881ff04f4ae69015027a03fc9db8fb881ff04f4213842f1d96109c80a813d1f663ec4ae68f8d01fe42ec7da413d884e42d480a93851f7903fe7d8805d006640542178fb71bd6379c1c68455098e45d47c68fa9045602842e094bd2c2e585437c80e701ca58749d1813d01fe1cf29c2c42f217a0fc492e85491c4a42fc1f98fb12172405c76890bbac2a59427d8d015084e3ec41f390b29f633ecc85b95cd1f613eceae68fb2a16f4e1421d826d002600546f483caa16310ec1e55015884e10bc80a8017004a46e42a390b1216a51cc85e50b188d642e280ad015084e10bc23590b9217a3b3485a43b187621d3a80acecf084e10bc2ab854923720e9400a846b07ce42d41f88419202a42ec26390b6a02b155c20b8419086a405426390bca02b4054858961527b95a76b0a843527b93b3e9b08ed09d9b131c2314ecb874a47b41d385471d9e3b2c00a93e128e63b32b4dd69b058a0b34853569b9f8e0b047de539f844a051c18e939eac0718dcb01545f89f6207a395c1370e56517ab4cc20f018a4ba23ddc5f50f7647fab4bc35325055a5618595aead27026450953b98ae64ee25bfc5e92c521ffa5b0cb61171a55cc5bf56918ae217ba6fbc04d016237dab47c55708c54be614a909c8a5314a497c568da5e20ae273cc6df1cf1588e2a485ee83c712241e740f18092588a075c0eb03c603c2b45c377026e1ceab44c1fb040e05da628c6e3030e13d4628531b81b24c6ca2056878d6a0cd2348c6df0d211dee1ac877aad0b476c97b56838c6e1972b40c4c908b9567eacf8fc2912725e44ba802e911f224c447802eacff59f4a848b2aacfb0c4c18b8ae0acf754c4ab756798b9a1062b3bcb05198a0c1c63b56758b5a16cc2b05673a15e0b147e945678ace415a7bdc4691ef559c62a78412acdf59bc6bc849b165559be24c84b1164559b62ac854b0bdd59ae2a785470b7159a6189835f05a1599e31b82fcaccb18dc94d566394d20752b30c09902f5597e9d6875d0e8e4d3a2f3c56d0bce4d3ab2ec37b06fa0ac2b2dc0af009251c409581bf0ea55406a80847708d644c2b2cc21704362892b2bd5650d4559562e085e8aca708bc05086f8ab5308b4ad4565188fa4e8ab27cfbd08e242e28d5c575276544a602780ce996715bc1f08cb29d8b15a4a1591ab1d891dee18482950cd21b743bd8777103a512423a868e8ef71dec3c19128aaf755ec3c3564d832e088c28681d8ac9713b440d531589de4c52b24c0d71261591e31a848aac8b162c1e35635833e58d2b21c0b5082d59060a4963f844205dab1ec8eb2ac61bfaaa4c68f25aa5522b1dc1a10d020d22b1cc8250f3a0e1ab1bc635226d58d60cd802ea5af4b5c1c2563383fe137a95ac1a1256958c633c867d0ac1508600a9420ac5f00fc20287ad074158b60e8812cac5718d432a56298ea24d3ab13c5c1250d1016291851f08095896291851f0b7e100a202c0a30809588e083802eac43102c9d1561f84c23a02b0ec75d014a09c40c486f8ac3719341f285a8ac33007c12682b0881316fc20456178e8e50aab0ac7b329e71d44a1553e986fa18dc36c517581764fa2849c0752c2d42468ba825083d7424484983dd1d7d03a60b381eb01d1530eb0a94c329e5585e2cb83caac2b3ad475683d51d5d584e6e483d928a9584697882b28c33187430c86d8a6330a5498c560f841a083c50e560d8cce13b4345526981ba49a2b05c7330f2a0e02b04c6330c621582b03c6ed0f3e46bc8e755658bd6559293ec21b24f9581631b832126f5580e190929aa4fb49f40775601852e0baaafec5ab2bf9103e2078446abff098432d55fd8b624762afdc6f10d4157e631a849088b7116c26f553b878e54ecafbc5930db157d6a3785b8abb74e2caed55f3a40a075aaf8c57504d957be37a8534abdb11b48b155eb8ce61a82af4c21b2b65579e37686df1a8d57962fa953cabc70c748c35497a92e57861f283e12279577e25686a6abbb086c1c355db9a360d4467d55d984361bb495683868ed317d414787692a79575e2fa86090ed20a3aa9ec6e52a795756276845722bd574e93e80ec82eb051c0ba55bbab7644f2ae8c5f32b65573e06c9388a8db08dc0a1814728d9573602883a6ab970d7c371940126b557262e98412ab8f094c18055c5a5de4bd49edc7cb0ed94a9637692a50705180e115805b27b608e2262c3fd0be61b7c2f284f10cce180c40687910f961314ad1c1e7086d564621e83acaae315d42f754198ace5062497c109125d55362b795a2aa8b073caa254db8bb65642a65c6e72a99531610a95709a7b1b9469e54bb8cea5312a2fc30f29954aee2fc92ba847b00dc11e534f8ada504a990c67529b53dce32094ba86d7)) (q (ReplayFast.packedGroup 6 0x218c4248397073223cc43584950a26280c95a897912c521ae24c8397131a218c2498849116e4c841c98399092a126c50089ed1142115c0d889fd1e9e21ac47f8427083e3d7a47fc21b11fe035c2fa86ed0aba00b48d887052b5e108412083031326599415a4f4f872e0e64b6b8f70916f1254469484987260e5c1cc88b7258e4a8c46288cf092e115c45e84491092235c46481b107fa1bb489396d31ee122de1c98397073222dc46f96d5092e27e44e489a708ae59b422489d707fa449c7b8842d10e522de45b88c5123b06c4b3696d5123a0d7c8bd48b791e60e5c1cc8f4f0a324ad40d88355116d3d3e4e5899dacda0e4c1cc84971eba26724e5d6d507260e64224966d13963d3c4f88f5d8bca56527a7c39307320ff44e884570bca3de4210913093970e4c1cb839910e61794ae08f71085a449a439c395072e0e648a8847d2281218e439849910c523ce8838f4f08424fba431c8730926218c25489de90c70e4c1cb839911e627a495189b113b612b44cb844910c63d744e548f391e626c2439c49310e621fa479c8f310c64d1c4f1487f93625b24062886290e748bca7181b106ba21fc43984970cb65b24b6596d70b6e2652b6bc393072e0e648a9842122655b2e1c9839508d211f489256c987260e64b57cf7b1ecd21ce0d88361072e0e6450692a3092e27144fa89a10892115c4e9887307fa03147b8487f8d4e126c191887eac5b126c45454e3931a4fbc1cc9576a45f124c4c68399245e538c9f7957788d2444aa71c1a5072e0e6424a81b106a6538c4b1522f834a13841cb839913be06c4917835312be538e95a8514a45f06c4377922f29c6276c0c396aea9c7084c1cb8399256a257c0c29242a45f0e4c1cc922ea923449c23e911ea7df0e4c1ca839921fa43e623e90f89e9f0e541cc8f4f08fa3d4a9d8d3cd2bb9442e0629442a20f0e541cb8399220e11f48854493931a124a986c4b11141124ea7d839507325b4424681f7072e07f436484df005a006c249851902560752855d6d1096200b401180290036223a441c3992da200b41c9801b034a049c7f14493872a0e642468205072e53ec367844703fa1b2426f81312da25b34249802d004600a400d88db113a220c454889506ee12a445092c7114a21e444788450be6061c1fe820f01b2356a46dc39507321234102839729f61b3c22381fd0d92137cb6896cd005a006c25884ab13ea274c50092c7024e236c4e28873023603141fe8f10a06b18dc32c4f758422061c0d94b8d8cce1b8c347499387260e541cc90ab08fa42a24c6c02d0726006c1cc962d1fc5080e10186d8931318dc17d4775a34e1312152c0fd06520a943ba92028f5b1eb42034985832a0d124bcc355036125c6014801b019d254e9d88b8c9227094413248e9805a006cb1648bb8ad65242429c5f511dd1c8e81a80888e131b2436086588a4f1bc432c44c58b0a55da0d8c1b11312131498689930052006c96380ce83634c344c981b11302261426280bf131a23a4429802d004600a400d944309ca224a0d8c4c5017e263442988e909c206c4a218988898b214c98689930a4e262438484c50a22538a262c709261a264c29389890de6214c1ca83971eea25e406282811176131488b84470d961a92384c7090a4e262498689932546261427589788e13149c4c481b107263d842628979089225c20d8d30d13264a8c4c288e910a6035c27085111176083c0c380ed0e461ccc0d8811f1225149e4c6885311d24fbc270944310a64c344c983990e12261429394e28e1312ec474898d10a6138492d87d923ce47fc133852d261a264c4bc85150e1232dc4a954e392f2031445d53ef931a4c344c989811eea26142ed84e327dd4d1610e93450a5d4fbe47485f51ba6214a986c9790d0a2634b3685e507260e64aca4971873a25c2951c50b13013dd61c98397103225e26e9c21d24e1343e2db8d0e93030e5c1cc93ee92fb141c27c88d28faf4a4c98687d69113047ca7144c592f2214c4be898d0052006c1cb8399089a13147ba92c71176033c44489850cea142c26b488990a603142f980d9072a0e5c1cc83fd030e5b2c6e98d5b111204c409c848d13013dd64bc897d131a264cb3686df0bca5b5c4bc88530052006c1cb83991176033c28480c525463dd44a983fd2d915b5e4c685e50dbe214c4be80d92daa261433383fd09e24a4c98487c6898b0e4c1ca820f042a22ec444809907f24b1c2cd8993098a2614b6ac50d2d895b4e06c8421085a4a4c8ed936aada30e541cc96cf82921232af7c2252bdd5b3631a94faad97214c014839300360e5c1cc92250a2225e406788bb1ebb0ff40628f7108d23d728d0c0c523415b2695a8984ad8f0e6425384af095a125c4508a012c2a277ab62c197264d5b0e89a8ee907ba4482960d36f25824bbab60c31f2ccd5afe30e845c997f0c8465f50498bca49c2793cf2720914ec61b08b60971b2d845c693b0ad7b12b469f56bba07a43641658fd2ad73005c00a81c103455adeb4d8fa10586405ab5ac69b0d2e1b629f5c43b27d55ace1b39254ad63110ca9356af842613a49214ddb9cfa10b46ed4e6d885a108473656ad8b2618d49e045c98b92172c36c5517aa5253b21e0c3c10c82545aa6ad4d51576047c57556ab8c6e5aa6378865cad4f044437f4af795ee5a9c1858307190136462558d90aa9b) (q (ReplayFast.packedGroup 6 0x23941b78979022624724c6c8e7042220443ca880113030d844b8497991ce491c28488ec928b2514482c8e110f7239c119831106260c1443d89052c06238a4a2c9790f2a2004484896311ca2514480497d89f247124a2c66911ce0d5437689450d1925e648488e712c623941aa940312012096412879d252d25c627a8b8c9023239c1af8237046620449ad8303060a21ec75288e292c708dc11a83671309257e19185b704c9256627f92ce928b17944764923ad0e0baa48ec23711ef5a6c81848b7834222da34ac6e924f91a4e34a86ad0d2523ce08d811d16cd03a610a80e891e317cc44a48ef81622b1a474cd6b174a13d46af48df8afe15a42d248db8dc650041c148d786be2ee2469c2790699233e2c295a8919711cc2339132919313bc28384fb1b3523161ad8c84917b084c108820f14f522de11b82350d020d32454c211041e2142452c4df09b219d428d489d8036081406f80e102fa03c40bc4897a8a60e0244ac6ed2811222e95695889107020493e487789ee207a439c5f52d0a543242dc5f510b51e063c0874890df0f8c84b4867869e49ea42fc6f529ed216e120828e90a718dc17f484980721c8a3e8c6650cc6150a37ed18b1e891576a3d8f77225a109c7b3454b87a2114a22bc6fd01110e6631387d110350e5e3729698872b085cac44393861a470a190c7270f3d06c606c8978805b1f2c3c883fd2b464a32014c35b2489008e98487da8037008c00d96d12d9a21da011c3950732006c24681f7064253ec361853510b5006e1908023005257bc2ae802d0036280a016c55d0642008c01495ef0a96234c0d88399130227b422b84ef22bd006e1908023005257bc2a5802d003625f40968392805306c42a58023064200a400d8397073222a442482250a6a489422486c1019e59b426b886f09322712424c55d109206c22aec49503611566a6f87868363152c465802306420e5c1cc896313be089429a81b10db61b04379821109ae27a44ed83610a0e56b4a72439386420e4c1cc85539fba3f34235912e8a97152c011832126f2219c1909379092a125c429454b8046152c24a83212d8a0e6424c8a0113ea4894aea8a0c8a97008c1908393073221cc4ef9225124627a2011c3210aba152c2ac855310be008c44b89df11064de444548838046232c2ac85530a96157444b8321005a0e4c00d8399024e046c43ccfdd1f9a119c7e54023864200b400d88bd110622dc43c81270dea112429a81f5264e126c01680230052006c44e8895114a223a45ec88306424de445b48ad860a4e3a454c49709322682452c3970732115c1fe88bd08ee3f5a450c36118a10c861908393073222840e78fe2914325c4190488b8962279a435d0d908d243aa152c6170549219e435886690ff08840ea81fd02f121de25588a890e712a44f34867ad8e265a42fc52d0aba152c2ac8553116e12ac44b485bad9a5b449868a0090af0c8cb30485390d62662190c87f06425b2cb6b96c89093126450048458dda182a190c32111e621fa190c87f109259b442f8877109221fc42288572cda217c4e483210526216c4e088530dbe219c4da86670a4211ec27084990a322284925891d128a0d3c31792632411219e4338521072e0e6495a96d512b223141ba81850cd2126410789c524964c7c4a2486781ae23ba42fc393072a0e6442f88a5117a109c4648f5e90bf0e541cc88ad10e610847bc847d1ed9212643f884510ae0c8414992c72546112444596c91092219c42f83fd119d212623d83930732031442488e91fc5222e29089c110b626d446289af10a6083c0c38457093203644e2924b128a0ddc0a0873f0e76467440487d5262a1ab41c983952702182a42bc87f10ae125c4ca485790fe222c24b8856919f0e5c1cc845722a5232623e8f5a917b0e4c1ca839707325242452c42d083e2292456c393072a0e64898847d2245222e43f898d092e22f4963899d134d211642288798936125c44548458936211243bc37911dd21be43788c913a223c44eb486f90f2219c437887707fa1794439487990f20ff443988a5018a235c2f288de914b0e541cb83991ed211f47b84879919e27e447b89f0908b112401680230052006c1cb8399108a223c44a88a5258e4a8c43c889d018a115c1fe8f70914b008c00d802d0052223c452847b07260e64456966d13961794093950091432714506966d140e1794224887307fa274a441c4992c5921fe43f96cd110642ac4e2488390fe220c1ca8399091a07f41cb94fb0d92137cb6896cd1141220e43f96d107260e6444188db2cda257c4528f5d1159257eb66966d07260e642588a0d1eba281a46dd6d1258e236c43c4883910621fa47bd34711ed23c642f934711e1236e1ca8399091a07f41cb94fb0d92137c46d85189143144c46d88a1115312a4454487f92c6277c43f88cb258e257a4c6c0c52d9125e61fe929292c715742a585590aa612ac25484a7112e279c4cb886b8132343a431cf59220a124e210910e8643124c431886b11960c844afc9e907260e64491c9e32cda3d744d848ffa22611a4882432189c24b1c4ef81b1259e15642a9854b0aba4b1c4ef84ab112e12a44f381b10de2088401680290036248c1a8895f06d60ad4a3686370642580c0be825b0cb921ae4318493131a212443588f3892a26e245bc49509362282435c98d0926) (ReplayFast.packedGroup 6 0x180e3c986e310220de44cc8a05054f18a472a87e483131e4c37188110312252c0c6c5f5133103ee48e86e303c20c0c1c48793102203ec0c4818d0bea0c0c135c9990711063645182a7129506264088237046621b442685f5279627044e58861109e3b8c43840fb923a1b8c0f08303071203ec3cd8189031a210c41987930f061e6c39b891d03c2097c12e88f5109609ac42788b712c6219442382e189ea4d020c6c3891332204406b83890f360de4451813703e6371c28e89cf13f649f422480811335062640883790d7a17d443688a301ae04dc0f940fb8f261e0c3cb877d123a078412f825d0606204411b823503ca06041a280fb0d7217d44b2883f11460d540c4818d054e252c176826b051240043018ebc854f08dc11993cb139627842528a0481f708dc11a8181068a07a40f3879510021e4c8f3891d0dc6078412f825d10220de4147828d0fca160c17089a70c5e189c31588f501f607c41978ec9268638d44e641f1927a272c4b340fb846e3aac807934303e20cbc07d82a6939b1b8c01b823922fe0d7c2b6868c934f21844cc89e085c31e4c8f381e710220a34052828f046e08d40c083450f0608cc9e582e11066213c426835503120cbc135900f0c063b22170c23704664f2c3c991e703ce204414783790dc607a43f28583046a06041a287831332252c4b2883f114618a41708355201e3b24851826b006e02046f249998f3220243cd8727102208d4a8689b525c524760f08811046e08d4428898b0bea26644d38181068a25440c2818f1172260c4e982851976176c48e49a783c226644c586df102217d442880d712420de411b8233134e24fc9e589cb063a25fc4c788870a42189c09c91c6934f24440f0899913161b7c428892104be09744d388b906c622224d3c6df124220d4408823512c6274c4a8828506b2176c135878910124e424ccc8511152085445c888712c60c741918951127e24443bd898e83c308dc0f089de9243198433386692a2907864f681e1102208dc11982350dc623d44e6884b124224b410d95dd0a4217d43cd879323ce269c0c089f5068a0bec4cc890c934f204442580d706f208dc11989e9134e07ca0f0c237046608d49e589e313e2279c0c0834503c224e44a7896913a30d444e841e1846e08cc9e589e313e2279c0f086e311ea0e1c3c9917913eb479c11b823503020d1440883791096242c496890d23fe17d4334832f0fca184c16d909c93e308dc11989ed11ea38cc70d8e491c0e0b5c15e890a93db08dc8bc893893cf278c11b8233279620441bc823513ce24e45048875129e17d4376821b060a56243cd879313b627b43f283510cc20d1c4b449e793c608dc11993cb11ea279c10892970f361e4c8f3917913d127b64088379046e08cc11a8305213a418484382df050e07ca4f4c81106f208dc425890b125a035c2fa81f3051e0b7c16c909c93cf278c47a86e3046e08cc9e5881122f2212c485892d116257742fa89630f26276c9c6890c91eb0d7c47a49e3846e277e8bc891093b71e4c8f3879b06f2035c10d861313af0b940f949718dc6577494b8846904b253c4b88825116525c6459893d12e222dc4a4491d923a261a4e9c6df102202fc5f28974935f0cd44d7833684d7204411b8229046608d414a9083201e417485183351d9209ac121942b006e58743a34603806e180a4e8c30525f1273611b917891eb23d44b1835f06c222c24e5c23704660c7c4c449c98f361f2c97a49c5807e4eba4e0c237046608d41a383450d9253324dcc185111126d62ed89b1817e0a124d7c26b0011269e09882f8913f08dc11993cb0abe15342ad85551d4a262444f49a1829257e24cec4ab110d2666311938c932f182c4cac0790b3609924afc23312bd264e19882df05c2471a4c6c21b112925e606c927c92b713ec967494590a2213c1a98846923b13e4938490589f24b3a480c237046a51d2445c21b0dda222a47dc21b2b1123d6488893906aa2432476d2950a1a1b049b848e18cd213c41fe929e886f08d4142834f0ab6009c20b88ed10da273c4c588d501b2086c06280ed25521c8435886e30f8a282421b88e107fa27ba476c235050a0d3c2ad8027082e238c47088e510ba21d442388510be6179495348e591ca231c46e88b90bca239e10d95d091cb031410788e50be60364ae78e79132123964ea8c9d12f5238e1a788e706d223b447180c5041e23944ea89cd18a225ea476c85d10ea2194944884691cf239c42e8865108e214442784f311524afc94048e791c6031410788e5139a25ec4ad84f30dda553a472c5f301b2573c076898325f61c82471c8c7119a22e42f980d907fa086ca0b928091c3153400c850b23722062457c3552bb921ee8c094689023204443d88af11c24b1c47d48e191ce241440f881110f622bc1b688ed09ee13ac47d88f50de6492243dc8e1023e239c470835d04222404376887b070a1e5c3bc88111212239447182d0921308dc11a8369247d238e47388e106ba084448086ed10f60e143cd8737102208dc1199247052a1384471891d11f61bcc48486c92aea0c0248ec4ff11d9242647388e106ba084448086ed10f60e143cd8737248e242427088110de60a04350490989c2204447388ed12b213cc47d88f50de619d4352481191ce24244a288af04220d8447088110f361cdc4c688f5116e))))) (q (q (q (ReplayFast.packedGroup 6 0x20aa198c21324850b8e10e919e85bf4d24a2e42ad8c760ab2153c6e324bd09a627e91f8836b08bc3b3418d86a255ca07dc0e12aa5020e108951080c309a4030885110b20e4c07d886880c3018404189bd072609a44fd80fb89ee4b3a041c21b04d20632030c08301f6262c030821d258e261a030c8110bea08d44ba8061050a176c1c9898709ee49c2030c9751022035c07d80bf050603b43908783036a178c16f80610a3a147c4c382a713050b7e1718269010603ec11b91c11306143c15390a109ee261a030c8110bea479c30991ff0f0620d406b82e304d20de419783310e06018416f89af127e1f9425d86eb130d06d640885f501ae03b439091e70c2647fc171826906f208dc72890a523620cbc3728703131e0b7c0da4525a15a03fc79c44bb9022035c04180fb06f208dc11985112606544c498426984d20e4e04192c701f509a6134881105c60d44494884b125a087c2fa89992b120c0c44f890b06160e4c43e86a704d6129c48a42e384d208dc11a80fb247e20444278965121a086c2fa89992b120c4c18281f084d303ec04192c7130e09a425484a7131e25b4135c09912bd09a64ce898681b717d444a40838106211c06d881111aa17d445c821b04d5036e11b823501f648fc04188b511620d4445c4083810608dc11a80fb247e213c43688512d2e1e4c40886ed128a17d406d81851066212c08f829f04d23ebc7c8825d057a432a14fc02b003204b2134c78310220de411b8233046a3eac6f68faf1f463e447e28e9f066215a402d89af0fc9036e06d8811010621b42fa859b24ee2142041c29f01b603ec04186f304d20b8c37c4269846e08cc13493cb06fa204414f80db041e035c07d80830a4a08d491f83790042009c25d851f030e566435985f50dda4a043cd879303e604c418086230c6e1f94337896712ba04e4250888512aa089422494ec8d67204406b823704661accaee83810dd20c0c4c48a048d6708dc11993cb13c2147c40883790f3607cc098813905f20c74451426b93324a02134c29f01b603ec04186f304d2176c13586b30df327bc35ec6750a161a92359d2cd102109ae13485db10220a7c06d92cd1296061c28f80db041e55544de80c504d50b8e107818c854f1bcc5b8418da5020634408429f81b603ec11b8235247e20fc4c59555041e204411a82850bb625d4b4c80c50d661b94135898f036b272c49f40db846e08d407d923f036a036c4a841b586a60a7a041c1b51172020c11b823501f648fc4a8829f86ae24420f0cea5110d06d60418237046a03ec91f81b5116a0d4445841b5846e08d407d923f01060d4c06dc35d1219020e0da88f5010622cc49f89591285020e47a8237046a03ec91f8083116a254411b823501f648fc4ac89568107204411b82330106417414a80db0bea24b206dc2370466020c82e81e106620cbc40888f5127a14741bc80db053e0a3c48e876d0ed607cc17186be853f23d449e881101ae09a42ed8975108e4ffc4364269846a555414240db846e08cc041905d053e0784408826911ea009c11a80190c06035c06d82a7019e0a12153c2331fe608a42ed8283054e3ccc01e895910725012301d27b23d20a3a041c1e1102209a447a893d050e258435e860324f61e6c11b900f1022090c49e851d06f208a40f9813702760b6484e897f0bb60a0c79b825f04ba00f48518ec90ad250ac04187470e6220e437c497f846e403c852856d046a0a1405f86ef04ba3b2495480828d7b08dc11a80fb247e22e441f86bc92c3204414382890a3a0de4197891d132524f610f82131171247637786eb131523d646888f51022261c43489fb01ae4e2247ac9b7018a21a20dac1b510d206d44c388d1136e08dc11a80fb247e25840f0881104660314aaa8f33051227ec4cc9696836b06d4301c237046a03ec91f860312ae06144604603846e08d407d923f107e1bbc0f3860325524b3c062842f054d20fe4a8818511711cc637792a9018a0a9a301c603030a211a301c237046a03ec91f88b512b225420dac811036a035c4288811036a035c42381b512b2204406b8858836b06d42ed860311721af64c589750dd63d944284603939608dc11993cb054e256444f831d1be10a9e10f8811066e23520dac0fb046a0a1405f81b509c21aa20dac2a7036a22e48e28846836b147411b8233279620441bc8213036a1c0c39981310f2a0be493d831d12fe04e444342a78e621e4ca1a82a6866f17d4ad942a7a4f622e2135c81101ae0de411b82331e663cdc16f893083c30784135898711a2204443489fb23fe47a4b4b426b83c2204411a826b10a222e44c580d7041e1bac8ff876d23ce1c9c40180ed136a4e42135c811046a087c135884711aa035c2fa91ff0eda479c393880301da26d4a86426b90220d4c0c2927b0f26479c3c183370d6e0a3406b895910b1078611b823501f648fc40888b512c22544109884f01ae25942fa91ff0eda26643ef872724f6496c0d680ec83131e6c1c040fb9022078418180fb1322282443a85f50dda086c13540fb83c2247407d82110436085c423884312c60c74191884f109a212c3bd887081f7247437181e1060608dc11a838901f6198435b8669068e25944cc884e81f7247437181e106060e243c9881106f203ec18e832311ea062435e8603054e21c235ec811046608d4847828920d9) (ReplayFast.packedGroup 6 0x24843f38925030a26ba054c8110bea08744fa80d70dd625ec14d92851022035c2fa821d13ea0a6c3b6828f23fe17742f086eb0a3a02a43e6872901de03b402d8835086d02a640880d70bea08744fa829b0eda0a3c8ff85dd0bc21bac28e8379045249e4a20838f0152018c2c083dd086e4dbca21872109ce1a1c3f287410c5a18ac2d3458190221db48ff927901520e3ca2080d70bea0a3c2bf85dd0bc208744fa86eb0a3a0de41148a6907b2139c34393bf0e821f9c3db86250fe110de3c58061069e20441bc8229006638749d786690e2e1f9cb0e89ae8537177410e87df0e4e1f2c9b980ef01da00cc93c80a30df506d6408855b0bea037410e89f501ae1bac28e8061069e0de495b95e927124b3c93d86030bc21a1c3cd87930f321f9439391e71012160c3cf91ff108a00cc1f280a10c8e1c6206ec29b036a156c06e8061069e10dc47288c0886f0a6c2ad81b501ba01841a7802b0042009c00c83670b021b7c21b897b112617949b58805100253822c0c81101ae17d4030834f13aa26444e386ed2bd24e24aee8427139110de36f881101ae17d4030834f06f208a4af493892bba17942f085dd0f361e4c4ab89ab10721c9c3e591e70f0619a4291879f24f247fc14787e50066016c05184368aab20442fa8061069e24e448889190bca57a221bc0c9135e587438b429b81ba018414d836d118d0a6e40881b501ae156c06e85f500c20d3c45788b90dda57a49c495dd0f361f2c93c8427118106d606e855b00c2211c0da836d10e906d642886df102217d442581b50f322024a8685e510b106d6030834f046e08cc1c1935b06060c144218ea510990376408855b0bea06d421b885d109e0a6c43a86df030a204406e852300c20d3c11b8233115221441c3879b0f26371c8f3938d02620a3c31182e50602213214dc1851066069440885f500c20d3c11b82290d0a22a4428884b053e49dc37692cd070e047c2b2879b0f261cdc3e591e7035e541c97a92bb25de171c2be93011fea00f414d8f8c886f204406b855b0bea01841a78237004208cc2aa85810d0a10dc93b86ed2bd24e24aee859b0aca0314061879b0f261c9c8f3879f23fe0a3c03c805b0b8259542bf82650fee1ff43ff87f90eba469c38987510ee63dfc125934f05aa18441e895d907ba0f2c48f8295202518462d28743011110de030827f050206940158021004e00644c38437112516060da81a506de01820dac1a50ab601841a781b50b02242447088ed13221bb4aee879b0e6e020a2c0c06106d221d20dac1b50d0a069447041b58ab61b7c45b8327034a20442fa8061069e0de445488e30c22217443288510a4603740c3866709ea4b641c387d70bc21e6c3c987910f96479c3f2926525764bbc2c081b48c2322dc30884f51365184636f88b7064e01841a7883b130624840c38888836b18440da483b9022035c36f85f500c20d3c11495e9271257742ee80c101861e6c3c987370e4e1f2c8f392b30f3e47fc147805b1efe1d94008838d288220ea492c951116e24244c1899125c22382476c8b7121227da2fcd2f525764bbc93483db277e1ef43db87150a7236d424f91be8ab7156c2fc88d5131627ec4578a0900c20d3c48248af86da01822fcc55b13f601841a7895b1315156e2ad85f914122354030834f06de262c45b86e312e222bc4f745f98de6273c2ad88d500c20da44b2892d131606142fc92210d3e555421b89bc8bf321b446a820f102217e4030834f11460c4444b94570f361c9c3e58dc70f3e4aec09c81370102169a470c8b1127201841a7836f122222dc3719297124a22be3ca866709ea2004347455b8ab6009c030836d082e0d9c43689cf137a2594504898b115e1e6c3c888ed11c227ba6f7c95502ed16c6039945a8b5716c42d585609bdb03148ea4de38dbe0c4c34692d52805357e0d0868126fa11841a4498d86262632687c9cd03ad3146110922303a92f9615b917896e355ec9994aed81c200ba4dcc669137129a610e91f2941b122c99686390569281e0228de31bdd280e0fc806523c1280633a86a2852317e4148402d89e217cc01649fd8dbe179499e49f981de03b402e803301460224a0680c893eb13f482449f1842a02044f6d26d2a7916a602893968b4f523426245378b5214dc2d34035806a4ea22c7c58f2bed006e00d956481e3006c07849e9803659d24f3c01b2cad278e00d963093bf006cb1a49d38036598a4e6c01b14d1270600d95fc936f006cb0449b580364af24d3c01b2011267600d92749333006c57645fd803617f24bfc01b247525d600d92ca92c3006c94546ab80361aaa329c01b0ca5257e00d91d892bb006c8cc49558036465a4a2c01b233500be00d802e8ac3006c2b0493d86c252dc96a86928d1713c42f985e50dbe199c01688230d15248e3cb87930efa1e0c4914929a5ca1a9a45ac06112120db445a4825927e01841a7836f064e209248ec02b003204aa0f0c2370466078449f412f825e0dba48ac4f90d1d2436096817a84070804101490b8dbe2f9247ac21b071122be37188ae908b17d4422489f869e5ada442c0751f6d21f6210962e90d304ecb0042df844a0b7a156c55f0559078e2c981e290571874b4045678ade159a3b3c21f2cb11cc6058912888b7066c22d46f98c6250ea359c3e7216d12ee082965c867315a419c43938dc6)) (q (ReplayFast.packedGroup 6 0x24fc4c882950dbe248432d859b239e200c8f387830c260cd416d81e927190e7e40885f506060b84030834f0466086c37692810f361e643938809132e1e7a190c98b060a252a14ec887060a2202135c29d00c20c9c1b7868500120a6c17082370056153400c826b04da04b49c28321046e08d449f896d052a047c1cf8fa91f1a3eec2048f08864320442fa820f00c20d3c182928124ee25043cd83e306410a7645c830511650a6e4a68305131d0036006830505c201841a7898b12a222dc4b18909130622e44c8820f030e1b7c490888883c318d432c400d801207c44b1890910490026004830306260c2418a81e08013204417080d7000201841ff825d04be0a0413f84590bea1b94006829b053a182c4038008853b1b9440885f50b3e16842ce864705390a6602d829885373a6c782829b1e05003640885f501ae01841a7883528ae1a544c685410a7600341c6838b0b4220dc25e903d07ce4112004c6e5102217d406b847f0012193c2cf859d053a3a6c782829b8c8a204406b802b0042009c00c8695053611244498987085e29a214ec4bf00b60a7225fc81106f208dc1148233046a416c82f8ffd20fe0a3c70f85c128561dac3a386150d7d0a7611b8229046a12f480b8f2f20b2402c14cc0330142170414e91f5052e0a648e8429d8eb240ac008829d0a8512f6a1580370e8e1d3c3a491a70e2612063b991f505aa1842004c237046608d4323909b22da3c0c85f9057001241f223fc6e51022035c11b82350b421da484d916d1e0642fc82b80090c9d116640880d700c20d3c4c586e92bba1e5c40984590c9e11fc4cd83e50d2911fe22484a913f5116611b82330c52189c4a593cb13c100262b685c100b60022204c0ff2c4e4d3a1ffc2e9000210d403082370466427c8149067050209fc87b8f4b269e1d1c3ae91a70f564eb4203829521ce131421d90e085d308d484642e1846e08cc17082e910e20ffc42693cb1d4a2184252884287ff0ffc432886d05d221c437288110bea01841a783090c521e144278061069e258c4848851108e21d433384f511b50ffe174887105c222dc427823704661164421840907fe213222cc23704663a944268309086f0a5484f42e985c200ac00c89cb109a0ba445b884f08121c2432d826102f604b40bd80610abe00ac11081d123c221ea204c295046e210c183909e85d30b8443282e90a3e272c4268061069e20441bc8237046a1c2432d89010b6e09844278855052a4ccc0c787870f161df42048843060e04dcaa18ec721020a1c0b181f2881308848f0849710c10ba643289cb109a0b84174826108121164384843688b3211c01580191086049408c8fc2886f01841a78237046a48040bd834d02262dc44274409939621340158019060e243442142e98cb60b864368061069e0c0c12e885128061e5c3cd87950efa204c39b880105d221c44e58323109a210c204884f116e24241b3886510ea211c0c382e08813210c11b802b00320a54200c12b29510ba642886ed060620440308401063a2134314840910ea0da4427829505d2090c11b864f202e3b442d09444881301843bd884f116e0d9c4328981108d100632282370466210c19283ffa7961294430429b931e25b42d0898a836b035c53440dd8bca56ba054c20f0e710006030834f10220de42ad85f501ba147437580a90536035c10e81b5000257a49c492cf24f6180c217879b0f261e6439391e710121e7c8ff88450066016c2e085650afe0f942f487f70ffa1fe43ae91a70e261c743b993ad23ea02249d785a5030a264c39541b5843a035c375851d0bea1f343e2876f0e521f6440191ff051e03bc076852f2722182c02d8033085e17042b283e50bd21fdc3fe875d234e1c4c38e93ad23ea02249d781852d1500062ad80a9053625ec06e821d10221bac28e85f524f251040da92f7000249c425e84bf09010006408858107fe10041c780d70452000492d8a69288650dc3ec803300ba15942be87cf0bd23fd43fb866b2c3a116426140019022160427484bd097e102410e881101ae0ebc375851d102217d41bc82370466000430587c1101a200c311847f1b8e479c0988437051d00062b2857d07b2170c3fb87fd0ff2102c38e8773275e1694000849d076d1606200821d01ae1bac2fa91ff25821db48f387df0e4e200c297941d01de4e4430580330aca38da240c3af102217d41bc823704661c1430492e7101a188c23f8dc7026210de17283010922251a204c21d1022035c375851d0bea0de49b789310e4224d424091e70fca0a3c17285a6836b0a6c2ad80a912f649e406e88110dd617d4204876d101a47fc9c8860b0aca06d421184272885109627f910a881320444bd821d01ae1c9c07680ef0dd61f7c29792792882028c21283db092a035c2fa84091006479c8ff828f277e46d48df44098bea4e443058409236a4e8a14dc851015221d442e80dd1022156c2fa8061069e4b3c93d821f2b661e6c3c987990f96479c40492f525de21142118565115e211c27481b5a77e1eac8d440a981ba01841a780a9120a2142054c55b01ba1bac40885f500c20d3c06b821d13ea06d4054860925d248ac40688030e4e1f2c8f380ef006620442fc897a815325ec40880d70152140453485f5267e1f648f3828f00b61e0c10e86eb0fbe06942f0851d00c20d3c1bc87c9071a) (q (ReplayFast.packedGroup 6 0x1c640268975019d2096379850b0a69205624184c90996204e2f4852b13b920462839210900f141c34947ff844a1ff60a481788ff310ec926407180e201b410547f7804a04aa3fac6ab0fe306ec10547d7816e082a3e7c211062252ba3dbc32302f51e2e20b84150ba6136a2d8c3ef092105860b0816502be3e3a0b0cea902c23a72295c52b0b61163e295858e8f1314acb0847878a56545a2e4c52b0b911e162958eca8eeb14acb5a47618a565a323aac52b2cb51d4e295958a8e7314ac44c472b8a5657d238cc52b2a51186629586188df714aca9d46d98a56424235dc52b27d11aae29594708d0f14ac3a9466b8a5651ba330c52b25e1194e2959358821714ac08546518a562582323c52b2561189629591e48b2314ac2c846158a561aaa308c52b0ca1181629586528bf314ac3aa40af8a5602ba2f4c52b0db1082e295820a8b8f08441ae960b0105170e110946302f1160658684951611157e4db86588ab714ac0dd94808aab14ac2d883ca800b003c00280c68a831bd4b15453b8952126465445379632147624a84ab162d13a62d785608987125457244bf885a561a23fc0371cd511665128a21093a28a221bc0132645100650a830514310ffe0248099283d0e7e3ae93ac8727012409643358eea1d1a199c04902490ba6469836e85cb11f48df42e180b600d214fd67f1a4e2c1418a8c7685372a642738a9085330a6414d8d7c853b12542558b22853713b46c3429989f2138c6c0422989f6138c5d841f188c607b633886a483d3141c347414d8d9e1b1432c4131a7ea2abc1aa8ab080ff0c4c015c5e50725009e25484ab15a90086506814d091900362fa8604800300044258001001a018449c836d122222c449681e9123100360068001125a1a140008554801b0004425400989fa4b3a000c2e10042009c46a820f0262252c03f800d0012000421a8061069e08dc4c583810f2e1e6c3bc879100560ba421b8965116e24244f78a0911424a3c062881480572354030834f046e00ac00c825d04be0c8c451812502321d6c6e480810a6e1fd43a8942b05a5009e0988021129601fc0068061046e00ac00c836712ca0a540f883230802228a010c13100c208dc11480210dda1b7c49f8991052a0db445c829f023e3ef2010c22900c2204414085f500fe04c400682e1046e00ac010802700320a6449f8295112607b41b689910bca43020f6c3271022035c030834f06de20fc45c86f1041e03140f692a10cc252520f6c81101ae01841a78379066a1e1c3c587890f1a1df43b58613053607b435d82ea8537275c3f6429984520184408828100fe04c4006834f28061e4c3cc878310120a6414d829d129e09ac4a1429d80c208a4170800d00fe0d3ca01879910121e5c3bc8295053a01841a7829500560084013801903e20c8c447811d05a10a76030834f102208dc9c880ff25550a6e030834f06da1bc44599333119a19d435088c10a1621dc4684299801a01841a794030f261e0c3cd873705c2086c1938281026206940f4836f0de2250c0c28061069e0a5419a86610d4213843b0422980c20b841148369116a25440f48956845320442fa807f0262003417080d700c20d3c1bc8237046a08a44c8894f12d2086c376940312c623b43cd879311ba147c0c389db03e61f9409b866111560d3419195ff240108a6408800d05c201841a786df045225441b79403034a1e64404829904d71b7c2f29390845304c400682e1000210d445b896304d608a414d8983030e22e214dc29b119a07a44d9429b8dbe20442fa8061069e061c8fe829990224d2c2fa80d700c20d3c95595e924fa00cc70e426b80c20d3c408893f129222cca01934b03d21e6c40a8791251d08a64b188b70dbe01fc00682e100c20d3c11489211172083c4444229902217d4030834f280608a435d89da845301841a794030f2e1df440885f528ae09143c9879b26961b7c06b822904d607b428f82eb119a20f495595e924ee49f42f0829884d7086c36f88110bea035c1bc81f30fca04dc0a0866713b2226c466863506464adc9bd89ea80ff04c4006800905c201841a7881106f228144a685f500fe09ac4b388b713e6147c4c789090dda500c505879313b6523a135c07f026200244a68a05001a0b8414a88110bea01841a7898f0dda500ca2b8793124607b4172938d14160db446c89c303d31bb4030834f1022079606292aa80ff20440048a050bea04c44a68841001a0b8406b800100c20d3c0f281e903020a6c4c786ed28064d2ca2b87970f261e64122877d10120a744f2826b12ce0a540c282eb11b2188c316836d262e282c4cf91cf255657a493e8dff0bca01fc190c717275d0a764088379046e08d431787e52a4619841a689668537253419281f112ce09ae45b896313e6061c46c41f1846e10da098c00d0012204417080d7000210d4030834f06f208dc11993cb139607c450289e5131e17d4290821b0dda500c9a5879b0f2604c40f983330fca188c725849b114d04c611982372796272c4f2813102720be418e88a683e30b54030834f1022272c0f88a05131e22dc4b1890928064d2c4f988d914161e6c27a8187268e199c3c88c60801b002411b8233060600344c48ea5114e0c444c7400d801a0c1c188893e801b0034181800905c201841a78811050209fc14d829d064217d4135836d073e) (ReplayFast.packedGroup 6 0x17ac71a48f7913e23da46bc8d71a520d8c5c848d786ba235a14ec29d1aee126c5934a0994123d840d58f0e9afb2f3c5cd4a09835a069c7e646838d06163a0e5c1fd1af907060e581c10415251e367894690f304245044553815e04aa237c55308de21e274cc6f52d05234679382cb11991bf68c586fd1d3210747a148cd919a2344213842d1f913b265328a13093e2982763c56925da45fa761d4730aae3b3226ac4d5139d265e0868109132e0aca760c8b70831237e376897888f311e489e48b78ba222da2d1c5a311bd3af618b95089d570df431b85c89b7315146dc4e9f9b9a10b47264e99a3163cfa749ce9321aa0f4c86e46578bda195a749c3d907be433223ccfeb08f245a2748c6b725b539de37886569bd310ec6f494609cd71bd432a4e518de21a92724c94f0a5138de37c801a9c6b17b46ff4e09a3023f8a15cc33f1c120ae2719cfb3088d36466c895b91675364624d8d909c3713ec27c8baa9c231b2436086548837106c71d4e07a2ea58ec71d441bac76106a484c8c7258a24247d04dff8de225226ecc6c90d9616626e5cd8d1a4e0d845db4dc7976a362c1b08d249b0f155cb114d7d83ee07524dcc359137107a61b181e8922b1b8448a489d83f22272630c21718c1274e03089d29283081c4a049fd8ada595233ec4f113f919e62fd867c83c701cc0f1445b8cf2116a678c4c70a8e1064012854908c5335604b809119530004017459184821642641c20f276131862fa969498b308bcb0e43c187824cb25d8c2212be5266611b8998855f0b347e1419983320aba4b1c47312c5231e4638fd2970f4fdc8f84b19ad3e349a58bcb1716320d7c1b08b6c8a3b129c28e4b7185fa51fc4ae47bf80c225d4451443188621efc2974119960604645c74901aa7e2e6a237c46f120244ca58ccc7f06c62e5a58bcbcb1a820d7465c46218c4252fc4184af38dba5522557d21b09bd26d6a3f89b495230c4458e48ab91560c14a9a4a6986260c246624a559b0a32641898d22942b0f6c8664a0da72a0c141888af29417107c87142af80c20abc1a54a09821a082a502ca05085210ac6ee4a059cee10b46ec4a019da610b476d49fb93f6280463f835719d52806a26835d18d927ee5cb944d170d27de6438d5119e6354c3bd8cce93e706641a249ef842e0d7c4f5c6e325ad279664181b693c3552c35349db894e12a468c42af84ea0abc1a448c5918a31920c6c18d19e125164a2848e8433086458249d993b23a4c20f8e9893b310b42108ef493af02dc13b49cb89ee272a4eacb6518ea0d8464849cf82161e124e5c4f909f62ee2011c6e1004614ba4e4c6352d5114a629485e8817302e420a49c784220e224e1c6e9070516460348590937b199c46d49b38b1e24824d7c1fd017a25724d5c4611fc5267e1a5819910820d1a4cdc2291afa13bc5d9422989ee08a24cbc37b041523a602686aa89cf23a427384fb175526462718bc6931f01cc0a483ce8cf719ec9be498d92aa00bc0578178919f0e34467498b93163d424a1c37b067e250a4c5c42721f5262628a8a010a35261e8648f3d085a430a4c1c4ff103d25ee2c4864292e304c455f496d92da2c74579830d1605055631a815492db3844185831719a925a69c283e10eb5259e02895f08cff120c2f4467b83be24fa2d5c67f0cf616aa4b2d4e71552047c56048dd8ade536c82c434d869a19ec46e4963918e3f9a4b0cb9b16c60c245ba49578cf619fc4f44951ad4e23aa4a7c6d3040e12424a6c67b0699251e36489469297435c76d83d721bd25264db8654928f176431f4943841625060848840927f1a04a4e49398a560f3a49ac619230124b69268925ac2e1bfa490c52b0799247e01280e28c1f183c15a48d38d32234a48cc6c9067a0bf2488c9112b620f8cac149119eb63d8c1ee8e8e921b077c010490988f2414a480c47910f118f62e5867b0ac114a6294863d0ac1217642e8d3e91db2964509830b14a92396472903307b240e2472c3df07a641022c0c5810956126c69648e387c60f748924485890a082a470c2191431237633f85609167153c45948d9a2ea206246ac10b2301234e34e85e891a33f447ec48cd9e1e3c6420f8f10918f11dc23a91389183163c1e5463f8c7e18ec2b044599b96116245cc9e313be137245bc5d30bd122d629492269167155c32148b187ca0f6474848af8cc2332a455ccc306123462454ce8b1e7e0f5c7a0448980e61222453c0b301c52296865864d2235228e11081d490df52e48f78eeb07aa3bc20f5c1eb114621bc76048a387aa0f5c7614657936e195a44dc59912bd226644486c92d51224e12080690cc20bd42e48560911f229428a48898de21a8a157c2af0ac1221e4db86049103111c227487b8cf60d2243ac9cd041521c6082802e90db21b4509811f141d21b608d811d145d21964af86a090c325547c5485d8612331a42cc30d0d4d215605e802e89af278c26b48518a9e09da427d3c50471213663d8ae506163162425c945091906e62df81b8908f02e405a868690870cec19f82849083198415a483f858242e226ac4d504051406418860d23e1139e28084e7174506760ce8199005d20f632c86310569122624491d2906701340b4816f0e3220cc06781bb0c4920ee05c8418907315c49d9483786fa051c105483581be114233ec40d0cfa58cc22348338002)))) (q (q (ReplayFast.packedGroup 6 0x232c877861d090a176c3c084e308f2227c35386e50b422d945eb8a5b2d32321a271c28104fa232c877861d025205c498784e28f03275425687809213097c13e828105060f448cd83231c223944098c12911965a9430e90ef113e2d840988a3d2316242408d80c51e29466e8cf825304fa0a0446596a5233643bc44f832523874f2c8dac6a7235312642588ae4a33f04a48cdc27d0502176c46584850c3a43bc5c484e3244a48845b08953147a235c36d96992ad5138e140848509c627ec872916389521a9a87dd2c708a522e60ee88b919764b1c87d48b987f246340ee806111721bdc7af913091730fe42f6844f077a03ec1dd843b11724ff226ad21f119512168b19118890712143678483126912162e495b5126a13542425199889e0eec8c751978c3e4d5a62ecc7f18ba2f845748c611969226e03085ed113544c60ee81072262361c90d518b96c2254c2838c849fcb361c22684431f890d0e10583431eb9282688c8b6114122752770c95d0601226e35286cb11353a1e33a96be94133a1c7708a0907c63f940d38f7c8acf159c2b4913ca2f740c4ac3910488db414c236903ca25f0d1c1a286c103ea14d288ac2b10f120acc43c84452a1543fe30c921a9dc33b8487f83e3222932beaf6913c9197232c8974bc78a0614142758bc6992f56ac77644e38502458c1419141225208840ed8197195e325c2718c98a28311cc765903c9e334504686cf1906be0d44686516388e64412893c149091e1b0c893515f8dfe463a8a8cadb15de0d5456e514198da31fa898d24903e118769fb95630c3944be89c846922bd44a689484f709f62d9a894cb6d0a0a326230ec347068a1874a5f4bc58bea56ba4cdc99b09d614145e24bcb979613b45e243bd877a0fe2893c6c90d9e14a2657c4f709d632ba891c1db032625d21dec3bd089d441e66582b5028605da877d0ef2ac5440e0ee9215282943ee6c3921e9283332c4a08176a1df4fdc41850e5a1464462871d3f7267111b6236904ca1bb0de4b2450d7818a03aa867cb6514b63244647934717ad39e62f98e78a17342b434b90b7a16e0acca858788a16f0d2c4cf81ff2a163f12856cd870a324fdc15950ab88be24d4285967aa13b361c84e8518a14b108482550a3a0a60b0485e50a18d921b3c36985289077173441d4997932e0ad284ed3f7056d425e27c881ea12726ac47b5091a9a6210447b4d039a46340c5d9508f89fa139469d83171b3942364ba921ca10f1a9c571831718f13fd65ea8c17062a2b123f4c7e91dd610bc7474c519fea3142841c9e309bd1c8e01c805b0e454206ab68d46a0c307fc10489b2a0bb34446a88313190d28ce10e8a32a09335a41898d14a06719347c2440d881a18fa815c85d0d4e31fc1868c5c9ef33f1c15f90a68c8f191c6be8f78a027103428a495f92be1a8a66fccdf060a34c22aac52b0416155406f802e99c314ac10580b3005d217642e830506263382807c95500ed402e31f929aa013354424c8d48a0030c3462b4ff5819a032c4aa921c915722ac7fa4a699a4e29a463b47d781661f5a7fac6a718ab31541868c749ef3191c7bc4ff3820a1ce27eec6350cb93f2e19d82f883470f34490801d0345100620088ec9f1721bc488842f085a5b0a7aac4af095a2caa774cedd07c24362661c6331f1528369ca8a0d16060c1c6614a7f887e082a0a8c15114fd2dee2168ee895233d54a9b8a910d4d29fe070955a947b28f453f8a3293ab3ce44ea4a0194023a2a187cb7b16ea2ac41878b9a9eab554468c402389fa008a4d7c205135d3d2605a820a967f2cfc505cf4914162c327a4c315062234fa5e7cbcf1e9210ac21690ee9e933d242148f449e9b4d5c9fb95c89c7b3d547a69103085e43fa59fc6a718fe0c5c5744a0b86262cf220ec41d1f9610a4505441da1ae43bc20e90e4916b38f445a4b37966e2cfc24e8b449fb32c8495d8ac89fa3563c25584a916553f369dd94fc936b033406589b49f97434c21190ce9f931c640674bcfa1ae434c2178f3e954b186422e4a9d979e2a7424c8aa49dab3b4415e8eb89afb09d42b04a159daa28547694bcf8952125454f453b8a761a9a4b8c6a7095212c457448d581c602ba098c13112e22c4c1a98b008f032f3c6be431b86361e0411f4487890e23521e3d093078d3f1643c82b49f7701443554fb787c612fa7d9c98f07f13ebe02889a69f5712242234fa983f6081c0be4fa38b82179a7c8c1f924813e3e2c589208c0717d43014f8d8c7e0bfa1e3cf73078e51942c982fe9f1718d41e64f79a5d615827bbc01d003e570c2954f718b16522a6d0c4771f85149e44486c90a4d36566d084a51b293db69b591db28813da691c918e9ecb12c43534f61a49a0fe27afc3bb089d3b561f083d31da93d7643c82b69b3f34f46cf4991919213e44c84f51aaf234a2636cc6d06aa32e27a7c35106be34226becd7d19de0d6c6a34f399e72346c1b18b8e9e873eb480582c52109258e1b78f370a2d231e4b188c69e730d7c1ae8baa8d071a0c1e64f37927e09e4b1d4f1999d60d646a04f11a716576c64845a788fa169a153c503054d3c3eacd903c9e134f648b14ef58b925a42778c49509562cda771cd9509362cfa584cb090932126c5884b099a6212c45844edb823e047455a48d791ae31dc5b38361193d3b36177833b04153b2e16090ae9c6b) (ReplayFast.packedGroup 6 0x50440a84bdf996231f462d8ae718c22f7a4a4c0010aea114c1f88948a0d315d400085eb0de24ee44a44d3da0d2114a218c431103e34f4898c6eb1a8528ce1128878886310c440f8a32a25b11ac8895123844a05da635cc6b289631ea835c3e726593d865e395ad1fcd36062778d8095db00041f38aed089d01de7b0911700ed41a61f3888088fb41a423e906a9097041c4255109838a06f431250b785e20cf42f450a586f60ac284bc06b07de2772731d09716dd0f4e72c83df07a6398a850c0d70d29425e5a38b63155631845af5093a20a44241eb8ee4907f20fc826506189322882729c8f712512d865b08e5292f7361c4bd8ef4a01f0ac430f834a98bb1b943dd40fb98ba255407d4fe5a01e00ba7bdc79d11f53dde2fa8be09ec301848918bb0959b2ccc9c88acc9d971dd444d43978d4e2f845b68cb519320e5c532491f905a1aac48f812c899318642644e378dea252271ac22313af076c90a89d69c4b14c42e485ee877b0ef48824d938072010c74e47bfa7ce1efc28d4d83819603340174d038196033462ec22112ea37ba5d0cc6718ea0d4c5b2499ba5221bfc9eb42298452266a519c8bd14651d5e3ab93ae970307fc0fc81d48687110c1fc42ef8fee04ac4ae81050601080e17782f10686080c1054b6186f60632580cd171ade0d845d34901aa5a240257dc4491ec1231657d835106be2c020c6c8c516c2254c0c648c592a623145b04aed9366111a3f3c5f50fcd2b96a6586e10dd6368a4d9c0df15d925a62e495b50bd11d8663b8b9106ae33a2368c3511701159e155923e854b2c6440f8d03054914a65c38830890721e43b044799a220d745cf42a59b0630ac9668bb2834712b424b8d9282a311e4152815104ba068c12f83230926114c22686f50a6639ac31a9497088612243c084831fc5130e24b84af15c9120e83b81288347120c192815108f20a9412e827d05020a0c12f8453089a089429895df292e10ec22084930346361c7f2896909924292249ce5907c20f7c6de41a3844a01842f685eb0d2e144428585291366163c4cf92050206068a23cc6d1054a120c0a8828100c209f42ed83030a62097c23c84930caa4e9470894d30c6218d44cf8e350986424c9978f112aee3b2a249c3030bb60a9423c825f04a6097413e82810ace120c19283030bb60a9423c8151089a1b44299825d04fa0a04141816b0926361c8838ba118ba261478890a51ca6173453f4c5d93aa23fa5d0c61d1c4a3c4443189f68927176c23c844d0a620a04030827d050617b42f585110a16124c484951f1742171c1ae8d61259a30725d0cba909322e8253fd43f14fd124e28590ef243e4ff431c82df26561dd421d84931cb111e65eb8c8f14b611e463a498f8bea4a92484d0a1091d1e0641590611366132c3a946d1854a114a261d0ef243623da1dfd07702ed0ef67bd84690842454a152c25f0906054412e828100c209f414183f912120a9410081fb274a075419284bb024604843c0844f0a1a4b1c9fd8d87243e44b2152c90904ba097c1fc8151090609f41408283077a14c422485330a1a4b1c9fd8db91b0e59ec1df8e111cd60c8c85b86352d462a94009801f054a04ac84843bf864a263c4a08177099244b21dec90904ba097c1fc8151090609f414082830bb60ef422783bf088610ec1dd84410da2144c6c393e727ee0acc05e87bf064a38449f1921b11ee130c62e46d184be120c0a8828100c209f434d8cb70eea38dc3c483250da214ea484c25d04be0fe40a883d1090609f41408283226214c42248533121201a49d28dbb064a055cb4484bb1b82390c70b8e5305824dfa484c15104be094c241825d0502018413e82831212425c32a83231eee5a8a84bd67b1b0e36e485c8325131e05dc41684c9079e425c89649098bda17ac4848dff064944c61fc83d100c20ef4227851b0a2a10ec1dd84410d3638dc00d93f708b60ac489689351cb214ec249c4932b0e385a896c2a5214b3b2cacb8469092632cc826456791ee43bc2b350978b9a50fc9f580b5200d3b2e81e8ecb220924262f685eb0d2e56d4484858f0a52078c41783ce89c705ac105449389c6425c1608492a12f42d42108f3a8927124c7ac44c38956130a368c8f702d61b42241c48304fa0a04129831f063a3c3c59a5077838e06fc1054a099a220d7c6a949098d2e1dd42c785fe89070c7c1e8837d02a2097413e8281121236e412f83f91412094c29884490a660c7478783cf003e01bc00984830256159a7bbc51902524fdc7bb85669e1f4f2c5e2d0ef0dfd28261fc831d233124261be825d050201842f685eb0d2e1a6c31f85e92b6a22e612f83f88fef00543fb4567a0ee56ecace8f0f0afe016c2b384bc8cff16243ba44c9a43e132433f90fe913f36e49d99082854b227c8829133225a42bc1529094913f3dec2349597209a454c2108cb290ab113c3c0c3bf088610ec42a44e3a14a3cba23cc21b17890546140847904be09f418188cb090a1874877815106464de47088e511e32138c242914121c9138e2558add212e2bba0a8c2830502094c23c88cb04fa43bc27181dd04be097403083250442048c0ed88b9032e27349fe921f02a211449638d8689c746349e583010d8644c223cc90904be097413e82810506232c242861d21de2e2423c83231c2204a4728889f2316282223cc28104fa)) (q (ReplayFast.packedGroup 6 0x190e31e834a872f04c42ed8396890b031497143e985960b1c7e34021890a04a409882a50bb6190c2ba91b90026005c1cb88f703be0ad4158918f004245f41f493d304c9190e09483970b9723dc2e4c1df1fc5121609882a5013205ec90094110b92361c665851b04fa0d140c684848b9304c4152809902f648042ed827d26ea4d541cb4567a77645ba236c46d25fe08e43a787130112140664b8efe89af000442a83f8877b03145a641999ef2432a098c3bd0ace0f442e4827d050606641f981308333159c2e585c903aa225c1de81990c8609f46dc8265049a25ec2ba91ab1686000428084d716d5172e0cc85c903aa225c12b85cb05f60be42e7c6c32ae9172e7b983f1135506662e481d5077a159c6c38001241a06642e5809704fa0a0c32182b521c6077c1598025021a59e4975834b0bde1b242ba89450dfa59ba2e5c1d51b0e36e4132860f0c8517260ea88970ace172c2e789af04aa3dcc2e483f3135517262e4814b19a926be2b381d5112e173c2e5827d1b72099412689af11ee23ac3538949114a55c40f7818c935f172c2e781d504ca09342b3827d06fa0bd44d785751c4926be6dc897b968625222e7c2610ace5a442e788390b96075444b80010506095c4bd82f9135e0fc4029497bad22173c2da897b055242724bdc0011b0e0adc418810d113e14622e5c1d5112e0ef42b3920d0b96098413e90ad11ee17243538cd5114a27cc0c645cb83aa36e40cc826527ae09441fc8013236d06660ea8d871b7216d4b4885cb0b9e06640f7818d2195066615a81990565190e0ea917904fa1a9c897864292930fe422483ce912f0ef4094430f94e20314187464b84ae3dca232c225089211922e4d1791ce21722321c18d114917260c688a50d4d11967d9817c877b4e7c04c82250ace361c0ea817b232a3e447d49201015e0ad42e486c10692063404c8f911f5205ec0578d87056a48040be83d1000245e435388a50b6a5a449d985cf155e1194141899d00a20ef48bd45c99b0e4e7c6dc8099232a190c112817d1f521724224897b2ae23eca2b3c64b0ace48940ea86f322f209f4112844901324e7c7d490b88c9709f4353856703aa176c04c91952402485c44b45678bb617ac2f681d504fa0a0c325894922f204a487785672b3e46e4009801700960ad4158917d170b0fc41324567a19645e4877800116862c241ae835110d646e402589cf0ac2159c5c584991709252635385db23522d0c7318f4b129203142588a1296872f14475464b853e55743259179241a04a487786ff16120c441898abd2452047c1ae8f0c939f16bc12782648c971a9c28886e50af65a64311cff5062e2b022bdcb63062e2aaa288cc81062e2baa218c87905610756152843104460a041418cbb02a215d42ed8303074a0f440ea86450dea4b1c92e91b92b7e0fc41f384492ae239acab78db91702072cb599155002600c489193a52bf23aac31189cf212209445ef8511223640c4abe906c8a23147c28886670af6320463b868b18f115ee78483730c960d54371857b25ce31ba288caef093632b20eac2a50862088c140828302a250440ee8b8103965acc0ea85110402361cadf9123064a3d7412988f7238510c6218929902a125265708c5718ee2f646308c9a92032404353489b96862aec1b08b0e8af3126464a447d841e03148d8443188620c8c2bc82a5086208946c381510aea17bc13e82810bb649748dc8d7700964814994929d25d63d7444d44318af2361c6dc81510aea17bcab783d1054a09f414082830bb60c0c5e086f51d561124218818d05660974129825f0caa18d492e91b9007623dc0098017079e46044a48f09093611f456e857f0c952f060a8857904fa0a0419282530aea17bc2e58d87235649748dc8f0f002e46045ee909d298e2daa2bcc2a504fa0a040a885750bb649748dc8017009615e4112929d240a4ca48348837242e0ac444dc8f70d4e225e24c89488af305442ba82a50bd600042bc825f1c6d15e60a88575237200c400b925d0bd60a9413e828100020c0c192825304be0df431f8f0f07ce1bcc2f583d10bb63b2c44d85f108921384855950b0bfe15e46359375030259bc58494532b5e192c5e0835d112e1e6c39b8ded10da06ca5e0cabb09362f02635c2b717bb23dc8da4b6b9ec259ba325cf090c963794566d04d08d63e82325c4b10932288410d864b096212649cd8acc854b114c5ee8151054a46ac13e82810aea0f9cab8844f2ade361c22381ff25d60c7c1598281050615d492e8b8116d606346354d7784ba5a22635c2810506077447b91292231316e0c980bc97bb0a0462d82a50dee05442ba956f0bde46acadf844f1a7a082494e85c9064a0bc491c8e528863172c1bd81ef0862267a5b5cb810a3510c61be82f10b910a9600081510aea17ac12f8dff05490f0625484991aed0a9614082a504ba09f4141815118b60f0418e9205242e10c24a4cc7b17ba32ac63592cd16d510c60ee85750bb646e400b82b111ee0e5e35384a9072d0f061298151064a15d42f583c1231d0a962f581510d36252434b869b02a25044270825d0bd609f414082830aea176c18183e722825a2418e9205253a485c45182a50d9e4cac2184e499bda1e6a218d411236e005c15888f70a750a96000839b1c921e2469e88f7054a0fec2188396a2830c94835918e98b7) (q (ReplayFast.packedGroup 6 0x40e672c8dcd1c0a564c711500f86160c4462b4fe9a1a2434c23490e89d574e647554faf82f608947d74fdd8ae2221c8024fc58b160fb48584eb58a1a4dc26ffc5e905e21e2266fc6a7092e337a4ffc08d2401068e4ff84a703452f0601b9426958f2eac7d98b9e91c72b1c70093708a0314044718bc0928f37fc4a38eb49f7f4aec9ed92ee9f6714242788ba28c1f15142a4860e9f073ad40af8f9c919f028c2df88ce9efb0f6c8a5494787b64102125c57f0495103620689469ef325d40bc44e3837a138a7b4d2cf18ed25ee815853b095225ea7b1cc91191e17946434f6184be05ea5bfc56d16fd3d4633b8f4f8de61a8a7a6d5a720793d262c783cc99cf0f841ef8eb497432e84368cce706ba1b426bbc0610aee257a4cec16b13392146030921910a2257a4ecc9d91aed1a7634e86f69e7b38ec40c48898cee222223cc479190d23768609059058a3fb20bfc8dd02fd3c5e1198075005d190e03086429e1b146c9be499d80a6267243cc8791e19339e6738b8e99c73ae41608ed098bf0c141898ce290b3216462f4ebf9d7e480c7734f0fa192430c79e84bf20313c367e2950b10813c2e3bd8bfa9ddf133c05c4ecb9d5a0f9481c498b93164432757ceaf1ec63e0c2148f7c9d5f3abc89d842b22cd3abe217842d226904be9be812e922715442a485b912253aae94882649d1f415c729c5690aca416271bce371e060f6c8a64e3787b20f947794e25a01e441a6ffc3e507b23aba6f4c3d907ca4fc477740b7841621e405b48e18ece23826f1c7671bc6085453d4de7ad4610dc0df852a9bcb3d3c7a84de38ece23845864db1842a43726cdcfe9085a3c5a6bbceeb1dce109c747490da65a243266ac7510475238610e88e0995f49a43098a8c90834294420478b8f16136264bc1bd024931ae05580e2954f03145554aa1a8a62ac2549cde727b92a3e1408ae49213023c6f7449d9526127454745918b220942464c64d25e5227e4848c7e89cb232444f429b85362a845538a928537139414d4aa789e22a9a551c5e90b32278a27ec57b0d4d139627e84e515453186861842b1e792f7e09084d697bb2f7465c850319312f7627b84f9193d2f2eb398e00978b28fc5318a5729d2297a5e0ccaf22d12efe2f58886971729c4427917906f61982572c1d515c92ce62548499177d12f62b484bc95cb008456dc5b70cb52356a1088d5024d2abe27b84eb0a06366a32bc2c721b1156e2f5869b0cad0806100855a94e34d541f442b9875a3d3205bc0b7057127ce1f78de893df14b457248718dea3f7211bc23710e1264e1ba899293cf083c95044098ada1022449c23711251fd602687f48ab707d42ad499186be378a4c7c06113cd24e618889ee913f26445e548978c72487a427c3e9199645e20d5c6bd035a06ac785483b807a213a407c9cd03b51af67df90c703523cf230ac1051996465c1584513ad1248141fc93291271043615a82b3021a485a236c6f30d79119641d8f492cf1008e18e81748043075444b8db900420004011846d0a2650440008513024609f4141809924a6119441c899c8a2708844f99235019a218226bc24100d21852236c2830042008c44b8d87101e263ca088121024608841e8800109ae076c0cb89cd08c6023c02a815708d9135e141827d0242048c11081bf0a2650446c38001013247848c0889f0ae2135a4c7c001050627ca407c221000245e41f49415020a332c0918195106e18f64d9844e80470a0c010863d1976008c4c788971b0e504431fd21f10d518f64b888971b0e263c8bc9415004209f40ca82831b62332c082863f0446440c3fb812b14e218f2098d0292b0e4362011c98f112e0084098828304fa1a9c6c385db241a557428880230dca088c65d86230e0a4e44120880d101e1e443ce8adb231a440c5574adb9ee6144437284e1037e1fdc31e9505062e5774577835515b518f64c282a925d63354b4882648c47188c35340238d4e0a7c0118b3f09fa12dc57741318042225c6c3898f22f250540ca8db1199604146dc800104fa0a0c9ab93f725d618f4b4885750262088c0ed87f7025633541328a7185e641dc224952682630a7c59f85130262446427e908f09ca2ce24c7c0210506072c1f488971b0e176c53882232d66455415b8aaf131d2dae64f8c7706aa31a24c7c6a709622b745608aeb15de2b6c1aa898e955f1a9c906955d0a220be437282410e0a188a538c97107d329c41f4903105923e82538d0cb055f0abc81440238d4e2cfcaae8511053e08746e986b70bea008c5f3489783aa225a4f9c22118a248d48aa89cf812a26be047802e92f7125466f489780424b1c010889712f6088404c91e10a7525ee44b89709213087452c4897804209f465b8001112e4d542279239231e0264af1489784fa32dc8bc8831050617b42f581dd03961a6c4849661231d135e90084d690ab113c3bac3ed088d0a9627f91a082630b1c829903d08563cba010c2a50262008431fcf69089d0e5e10e94ea854b008404c9171072e04c4152917904fa0df431f85470a9216d42ba85ed282a0fe437b93f7089e56d41dd90ff0a2a232a31fc021013245c41cb8131054a45e44e7920100021dd404c89cf22f217aca7c86ff0002402c13e9201242e586431f47759b0e1bdcab78647282918fe04c917128220df42f5863f2016095c6ab87751195) (ReplayFast.packedGroup 6 0x48140568191008e26ba328cf69193101c61108071064605e4110800106ce5acc91a80cd12a91856b1f81450442000468196b280e30c8c03840ab9aa634441af8c8680e3048c090819506f6088403880bb0c2a1a1c0558367222d185630a918706ce0d0230ac22106f60654090812304e602ee0008651134d01c60e8807101750d060ca8615068901c60918121032a0dec11080012c06461c41b80711366229c12d82b9a4164d5a05dc1d1024604841108001057226cc32989551ce207441bd82b50c2a05342a885490c3602ec1a042b9800207441bd82b9110a0ad430a814d0aa2152430d83418c0a0d02442c19500020d2490585ab08990d060ef82b50682186c9bd93e48f5b040c64b42038cc2080a3b0c9df08c51a4601e93ab269d19be01e85a28cbf0fa435344ef833a485a23fc5030d210bc636182f110810e664f88d1086eb0dd4277866f0a3e0e621f5c6ed06e60c34314938711f50d463b083eb17060d445b343eb86a60d74634434793d2482a144c0bf260909260fc820502f108e64429290840301ac1f5809a81eb405c07a90af0472430410087470f56092479d84bf07a24f7c85a82891da20d1c85983d504c242fa1a3c2010e8e1eac1248f3b202e03d48578239218212fc1e893df23ae42d2144c3d107ae475c859424981ea42bc80b8239218208043a787a70e8e1eac13d9085049242d420f94771bea0f4432f42498472430413d90850b82405c07a90af0ada08043a587fb04fe429c12490bd1bee11dc7de4249885246f207ac0f51e760924859828787ce4b22124c34720be03d479d9259217e15fc80b8239218215b410087490ee61d3c389874708160ebc9b08e371da238a423f40f59d9e1eb411c90c104021d1c3d593df216a03d484282791c0d03d6720901704021d1c3d587ad007a1d3c38e8239218215b49ef90b50d6642cc49490bf27923ef48d3834720be09241c6805b01fe1d749d693af1c16594c143828915da061410780f51ab508e611c95bf1da21eb494c4aed868e417c20583db07691eb680b83e707e242cc49490be847342bc11c90bf0f5a0d1c82f9017047242fc1308ed1008a08043a7871312630f847dc423984021d243b9874f0e260d1c82f901704723b4412e8dd1213d08e62bf83e308fe12c46db4201840242fc80b89311e764d3c860803d06e208e485783f112ce3ef416587ac9263080485f901724b20dc485747ad84be427a100d0170ad2390c1b8942b27da504ca5690af1da200c479d8fbd07e620cc100809a868f2bb412b90bf202e0d1c49490b3110a4a4454787ad218124a6a15874708163b1458684a527450d1e1298257217e3cec14190c104f642142e0827f202e50ac3a3840b006e3914720909f22f20d1c859838d00ba52f458693dd18b2085406c815912610d1e1a38257110a4a4492684490cb624a2586c56907ba2bfe02e8bc0868f055c12b90bf0466405c12982551da200dca15874f0e263974859807527ae22149488147255e2a3c36490c10f5a3cec13f827b214e4ed41a3818d019642323d6c885249a10d43d64aed84aa3b423d6d29107a21fe41f390b5215e1eb445d4201886e01940098201038618921adc0a1234a1c6c3fd93ad01920d6cb2a4987abc23c0c1ef8eec92e320c49e547638ec61e3c1b249459d8200943c24899852244340e480b306da4b1c35491cb276a1384b54918f12e2527c7e88899128a53044c3944706a232dc40f8d0b09622bfa4a2c061019a032c0e7894503be06644afd5391f852266b1e918e85234434059836d05222264906488188760fe2311c6231fea0c4c1888ad490ab44348e4429181665aac1b692c7167e4d948c784a9095648e45a18f73265a2cbc56a826704820ebc14893db257507260e4836b951e4a620e4c36d258e52ac35481c9050a511c1fb925d2b9a151c1f3888100a24b1c8c8836b020a2bb23baca25161a2b449a58b3a87ef0db4a5581c9050a2e043549447258e22041b686a907ce484a0e4c1c906da4b2406580cd276a02cc03092c707ce53c4a1d918e83930db435481c9039e032c066806126c237ba059c36d221a1aa405981c9039e032c06680e1276a0184963921307da0fdc6f794f1231d02ce1b6910d0166038603086f10b5a16cc4af40b386da44343548285288e52ac96380b31702113c3ba921281670db4030910d050a215405992c70d52113c0708205276a484c89490c890ab0db488686a924260db488686a9050a511ca5592c710a944be2b5871ea25344dc227510d86da4b1c57284528c9f1ba432749f194f2302c6938d2513e22c12881c6a122064432891ca8f0899447e90f86710d414466ae38324a21b482c35051038ce619c44f450ff807a4f1ca0950ad8be642b27d5c2051f55121e243820aa1d340a43269056a1c7460446550d386fa4e9a497c1a1127e24bc10542038406265a868c1df26fa4ce2864c975231d055635d8154a1874ee42a050b9a96627641ed83e1223e109c7ad43ab8b8a0eac5d849f181ae17d44f8485f8c6e217a858c6df0bca4daa06ec5f301b942b606c8215062e5614855d5af0f361c9c3e5948901d94296a8788f4a13b4b1c0945091ab7e0542138c5c104e11c7e01f871ea11f55644224dd5908a49cc93d42198432348c10b8b268433087c10c4da59cda36946ea50699e964364820c42121cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d741c58069138a27f46df8df900b6045cb2949fd9f4609bc9d689fd0bea19a436f85070c1647ec9044b1d9cb23a7c81c4aff817e082407b4a078cd619724e3c6ed138d14a6486852893cf4f0c2ae494590563f8a269c9ef0a5d06460c884d32d1e4612263c4c722562512147c5f5051d277691b943a933f15f41ec85a493270ca4359914c931333c48dc8015002e3b0a498c0b51366105a194d15b084e3e148ad841f227a108c82b856d26c23c0c19492c907a20f9c57f914c8653055c0af8bcb065124761f383cc8847456c21191688feb08243fa48af897622ba277c06109dd06e62b681b891c300e44984833841220ca2fcc2090bf11f8637987e085e31b3c178420180960802462c6cf1f550a461818290881f037c20748bb9bc614b447047f1838608243f84397843e0e5a03bc22100ed0cbe197899285df24741774235846a3382323c0610c8d229e1bd899e901f018440747f39bca2daa3f0c6752ac10b8e05f82e28f9f199c57946bf86ee1b7431486be8f530c8c32d478f81ae03140c289e68e9b01448d144e98b6a13a2106c20d041e084450c46bda2fa158412782b4835706ac35e8f45034e3f02006c21b00191cbe547872f1a22353c87d8b9f0bb64b3460d472f8e5e05441a78d111a9e1bb42ed8479258e22646a6821f15020a0c60d82210bea1824938880d09c2035c393918d01de01e40be472f8bda0e921e5c48f091a164c1e54715842e0d7439787ce8dcf0264b1f46c78d8e1b9c3748d148d8f35a43778d188c1f183c37686e31b15183e69286df1a5115d66928d89061a33721dad1cd098e155c6f5846328d6042a136c6c7076a3fb41368fd31f4227747d086c70aea183c7f587151d4e097412a8fc31f4e1934abe827f07d11c563078feb1f421b1c03c8b611f86196c0bd864d02ca2c7438a94f30f511c5603c86c7076a3fb41368fd311763f6c7f188c701622204989460f9f421b1c1da8fed04da3f4c130825704be183c7538fa71f861c5402d81650f52281c45d82bd1fc6231c7ed90bb01e91b1e1368fd307c20f7c462460f8aea098412b825f1d4e3e9c7dc8fc28aeb09b47e980451f410ed61da82831e350ed63078ea71f4209b47e9856f008a1b1c13e8fad22fe1d1c20587ab151e09b47e9844d04ae10d42ba8fa71faa0f5c1da46c78c1e3a9c7d0826d1fa637ec7f583e32b0e10842158fe31fb61c2c7f3460f84c23fac1368fd31f4215bc84882831f863c6ca0987490ee609546e88fa68aeb09b47e9843508763f6c2108df484db09b41f885748b8b09847b04575a76e09b21fbcd591a9217946ae426d84da4d8475341b9884e028c9a781b90b7e109c87f84f516fd0d9612e87fe84db3fac1f28feb1f4209b411983291fda0d94181857507ee3f6c2e691ab050239dc1f4864d0d4d0fde1948fed0b8a015402e80571faa0fdc7f58fa104da50ac3a3875d0fc24f5c2cb824106523fb41b283030aea0f9ca4383cd0d8e1b6caeb8b428b8b3fac7d08569129e0d921fbc27d1f590f761ee84a486cb2d847e143299fd60ca478d8b611f8601e41b28fd502f6196c1f2864d02ca0f9c58e43658aca00cc32681650fe50ca67f58b3b1f420ca42e289891f850ca67d0942b0e9a1e3c3a3875d04da2d842a4827f1f8e09ec7d682831fda013c05f8dfd1f860fa445380cf07ee069411980790652183c126895d005e423415486d316d605642f28be714d60d941958db0865303d44c2832918e617945b548a7813a0094138832706520adc07a45c580f217141f38165114d2d86129826d1f412d0e03c8feb1f8605ec32d864d02ca2d0259dcfeb05063e84729942b04da1d243b9961b04a63f0a4eec4bf1e352626129826c894b017401b8bc122fe3b143a384a52c41253e0b28bc0918b3a9c1308fea8e63118416b80f484db3e9c398826d1e36224c1438fd2912700dc9f687490ee615a42bf83e31b6e12c4a14426d9f4e1cc401b93ed0e8e1eac1368fed11263edc7e9489387ce1acc9ef8fda8e6315fc02d803727da1d1c20580791faa229c1ee8e571d8909b67d38569006e45fc3a7871304da3f4c49881511f8509b601b917f0e9e1c4c1368fb903aa3f0a136c5751bf60f441f283db04da3fac7ea80130032162c9cc89dd200a18d43028ef50dea114a385c5cd098e51cc895802508c61e142a4869b27651b5e02e8dc5274519fe2b895330b7219fc6dc46d3918a45420f7c1ef127e074428c46cd83fe07e40eb46c791d6224c7b9454da49a0bea0a7c14f05f112063d087a90f46469c38a84808413153413f82090d9a0a0c7a78b608a9b082436381fb039e14d2104c27f0412073c3638283131108261048e591c2e01a414183710e8e102c2a6844f08a610d41e883b51d06107c2148e69087639822a6ce591c2e0dc43a787a70ade01142a583a084132cec12e8b4307ce253c369806904821b5c104804d24ba15343858d3d231e113c39880b101f51c2e36381fb0a6a238c0e7870a968701341d346d396761b1c369825f0ca92cee59d83f32b992cee034824124b20992576ca71198118063008276800f001c8fa466d990a0db45b142a18cda0a8498849f18d4e318c1868c84939f093c80549af921a1182494c0011a05229e7538b0d1fa907061108001012a023c0b681c11a1d22161108001114645544e79204815b088400081d903ba) (ReplayFast.packedGroup 6 0x2dde0908123000226c45b0c9b30899280e2868001044205248f087ff0242048c3aa8a0313660f2c90f85510c7253fa1e2c00116c204840918b772a3e11340a4938313660f1433a4b77a58e088429a86c3151e16c45b8cb71093234cc68f8b6b1a5d16c60a485b123c12dc66a38d271a862dae281954696c31ffcb30951e8a2711241f683ef0a252d0e42380f096771b7c9b64b31851e47a44e34b1d8ada4a1c8bf4affab5a09b215ec2bd01e92bd681484c784da0b1407a43b18ada40a211ec23d006e0ec2002c005098d281e0028a06876b00141da470b800a1c2a2a9c0050aa502ee00280ba838300140e0467f800a19fa423c005108d2bc60029108890f001424347d7800a1f5a497c005125d2bb60028fdc954b00146ff4aa3800a3d22101c00504052a860028ecc89c700142714a7f800a3eea43cc00510f123a600288e8877f00141df4431800a10c2519c0051bcd281600290b6816f001405b48d5800a23524fec0051545274e0028bbe88cb001423249c5800a3f223c0c0050f01132600284c89363001483b498d800a449a48fc005123d120e002848292ff001488a4969800a25a24b6c00514fd25460028ff2926b00145524235800a08d22aac0050aa91a0e00286829243001449a4911800a3d72470c0051f1d237e0028ec0916f001445b48d3800a2632464c00511a523060028920910f00144604815800a205243ac005110d204e00288128a570014295458f800a163a3c4c0050f111e1e00287868f0b00143c24755800a1d523a9c0050ea51ce600287388e5700143954719800a1c6237dc0050df51b6600286d88d570014355486f800a401a343c0050d0d19ae002866a8cc30014330410b800a042a312c0050c49184600286108c0b001430240af800a02ba2f4c0050bd1082e002820a8a6f14dc257849716610c3e02e884883d7530c48881eb061e21ba30cc0052a16186241dc0050fae09da410c21525a10436086923e8ff700548dd47e7809246b23b8c21b0be6036485588fa8e9700143e980e30aa50b0e161826c8e87083c1088a788e6b2b841828af48e3b403cb3b4701800a1f5c4c64675800a088443a45f7834a04a413681a502363b6c57045e7802e0aa45b845a38d4219d488f453f864e3dfa29ed52b17a912ee63b8c9b1926237c52e44a588ee09b2249c22113a510260ff843f21050f8e028941e87a70f4c1f18c5306c2318a1f1c36306ba33321e9cb7516be0d7c5be438b83fa3f2a1bec97f2afd0a8e9dc94c0848f0da47a8423186f21f9a106c0051466397a003c57f000d07ee0468093033905764a88f1680d3215c2294005800a01a48f6815d03f639d2103c03707ca168a0fdc1fb00d20e9c00241fb800a0144025815d040e07ec0bb90d284130e3c051870082bb00149db806982ba00141f883f300d20904869826482bb00141f3820707e20fcc1e881fb02ae05dc92e856302ba01a46de94291c25057670b8dc1094a399207bc20d298a2a82014c08d012600ba002c029000a39fa014c2310052057412e80f7050236fa07bc029046209746d680f7000a396424984be81ef08c401480f7041209746d4423184620a8c1188e051cb2091c726837b87be12fa123c28102b908c60ae8281046200141bd8247013201a42bf8e59007e232472c803f00d215fc2168e6d089a385421d83d30c9a3b1a1bdc00506fa4e74906430f8b822dfa014c2311cb200146dd815d005201e4123806907c615fc02d837d05020c3c70a842d241e1d0c424430f80d20f8c137c57f0193016c25e4029817e01a402d80390716384c13780e704f20a04a098e2d1bb639f43a3874f0e9602843ae96530e3a1fec0648117005109be05f8279050238b46ed8e0a82bb057413781511c9d0a8e07b82091b9909be002830304de0dec1be8aec84df0c0c002939c848f001473a415d82ba08c607b82091bbd0576002815d1c2e39640348e7f112637020aec9b104ba001473f8e59000a00fc05f837b1c763694034857f27aa4bca002c25f000a3964034837d1c0a09846d6815d1f5223841f0870d12da102c8d383ed1c1a131417282d71c05057600282611b5a097c7028e5906fa16dc0ae83e114190576130825f1f51001657f8ddf04c2370412f8e59000a0df41bd8a71196605740348e590ade00141bd837d073a50a48b98157018a398c05982311c8e39345478f1084630df490685b71419057672c800f885a32ca002ce591c2e15bc022815d04be09848bf874b0ff61d3c38e87470eba0c3c25d8113069e2bfc2cd82791f52377c216800f000a36bc4e28231041e00a2002ce590ade01148bf874f097e10b43a587fb0e3a1d1c3b891a70eba176c0028e23163a039c014400f885a15bc022917f0e9e1c747108409138a083c118400580d2016c1be82bd05ae4d0c123853d0a7e17dc2f382a3001e001441d808124ee2bc2014c42d1fde09bc9d689c52caa141c36f80290e6a473a204c56f008a45fc3a7842d0e3a1d1c3ae8e2108124eb49bb89c4861f396457f815d1c2e0c3c14083e11b7d0c3eac3828104c2097c2b784bb00d20df46ee8e3f1b7e281474f94291042074416b8157018a0c3c2db8b7682bb385c1408e5901ee2bfc1308db304be0d3c2cd815d13fa09e4717415d8ade01a474f842d1b7e37e402d839d02b927f62b794130e961fec3a7871d0e8e)) (q (ReplayFast.packedGroup 6 0x37cc15940ffa866117206fc753126a02d6222844c80ef136421f878a80bf09fcb26405580260074484402f805e4b1c02a939f0132017cb20963f028a24a45d88449044214341518367253a10c442b806f01be1a9a02fc02f01324e7c02a92c7151e0f441108157024607440e681bd0a6a57bc360844900be46e41f883e70a8a151c2a493832436136c20980b500ee1b6407f837d09d6363c24c8d9c86fb0df483c8efd20a2459c839857f09790df621183419dfe414c0dfcb0d229103fe281916b22ae109c7c040b5837a0734091812104423e4405d827918b501de963805503a257bc0de82210a6a1b04017805f07ce4e0c09191b90a92486c26d8367273e01dc05a8d8d1af257546bf40b5893235ec67f877b19b501de2bc86a680bf00bc02a81d10892088429a86c10db657bc1b3939f265e06f40e68099069e4b1c547800100be0fe41d7852b12ea4f5c132830309c602d494a881901ea03fc0df829518ee0d0464d8c9300ee0e0a0dfc37719d234046848cfd1a0e34141c1851f0cce17cca5040ff99ba33145378cd901d723ec03bd4c92881017e12f805503a200bc1f6859b2bde0d9c9cf81cd069e0f44963805f026229a42ba934d0436423c5f58c2f17b23c2c618405f80aa088429a86db2bde0d3c0178a8f07a22f3c1e2934d2bba1e6c393817f00ee4aa40758f2f1ede017c4a7407780ee44e4217913e80ef11cc216916a80ab00bc9638a8f0442000402a80bf019a032c4aa81bf0242073c41981bb11c61fd405d89b32bde0df436d86c101a20c0c9c1939f00ee4d5c71280ff2372151c2a4893124364a545b8823506824394233883f22250d0652e8a6b0a062f1211ac21b2ba506fe0008055019a032c4aa86e7005d01de13d8055805e088402a9235110901560178a8f050a048c02a80772372158c65d9175034a06fc887911d084e3d620dfd10f206243fc7ac407780aa00bc5478285197645d41e882c480ab00bc9638a8f050a01dc0df8099197645d402a80ff04e615743f940ff824600bc1108001134e25d412f80fb8a560fe202ac221005e2a3c1428077037e048c8dc85450682048465d854908c6151c2b193c922ea048c090802f151e0f44110800102ae4e7c1328ccb060605ac3eb8235107625d407d832700aa03fc07a83bf081e2f0416084ba881f3ae4826904b1e5e41147fe80330c2e03f446740ff82ae03fc1dfd05917823c1207fc157065203fc74d8f2f161a3dba07fc0ff084e454c77b904b0066369a1a0d39f0db101de0918cbb005e4b1c547828522ea088490a880f00ee1fcc40c91b90a8e275a03bc02f011e08840ed9201231a32ec0178a8f050a45d41e88253058a0f9c03b42c5931645ea15dc8a30326221206fc499194232ac64a8ca70d1632b2037c26d01ea11ac162904c805f01bc12e806f005e037c226402f80de00bc1df83f704420d042868a0305750efe0008013003a05144d88860805f01bc046806f044211341df80df00020fdc0bc85c30286011c065802e87ef000409181690ce9037e1108001040a019406f8f78877f097403743ab8002024c0468674868347b4037c22100de0d041df95cd2c8248141d5854511810efe1df898700de0d041be95ef1762088429a86c1089a10ec94a918909a90efe110806f0a6a1b04226834108764a54af792c706fa578c45583f710320efa1fbc06f2bde0d041be92c70442113421d85350d824a545d895e31156361c0ea863e877f354c68880ab1a9613b44de437d8442000449480cb019a14ac0dd8dee868301bc1a08bb12c7e0514494434180de4e0c110844d0a6a1b14ae688cb0246000409089b3088e08849fe8191081e2554105406f8a1a01bc0a48555092101be2868221054601bc1be819507ee0d040bd861504be525a1a0c22106fa000409181d116c2461c1a089a686fb0884000837d0242048c1df837d2b9a048c037850d258e08840008f9102fa461c4d381450a621a0c50a87cf082211323e7c4ad19bd10460a6865b0822111a1bec06f04421434151920506fa0fde1d383a5276e4f842a288c11bd245141ed8ef886fb08842868b7680df1f3c191806f0f9e4b1c03886f50442143415181a5000205ec7c8817d0246073c0e895cd028a3c444aa8683089a02741be83f708d243e21fbd11121fa2df47a9406fa58e1f3cb02807100de14342708cd11aaa33d41fb830519110fde6ae83550cce2a0c10d83f713d51f3e037850d09c24b1caf188ab170612646ae8a831912355410d835f0f9d2e0e3538d63151235c41af821b0dc60e1496a8b8c96fb10b4897434184e60d0230ad63f028a14c428692c70c2a1a0a5bbc2a31fc52d860908123000208841dfc16b16c20efa44bc52b07910a8e9fe929d0ea501be286806f05460524248c4912d9e225cb2042a385460c8ca8f406f8a1a4b1c1108b772a3e1bd4038868300d6051403783be96ef0a8c286825d0aab052400082212c7e0efc0908123037e01bc4d985550796154490f42a38a1a088450182a302f605e49b0820505771d4c7f142a39406547c963960500e21bd428680010442048409181cf03a206fc99780bb003a1a0c5bb820502d211341be865b003a1a0cae68b7d2a3e1044151898b13b23c441ed8b8307c20aec8544b83892e31ea5becd11092e347a208c41113d218c432c437d9b0e0df432d8839088d) (q (ReplayFast.packedGroup 6 0xad219ec5e9067a1ce21bac6e506e9104e20983e88d631ac456384f509e6354a358cd4b1f66359234ac2cd04d918b618182648b070264900449385de0c9223acaeb0bca2bba1f8c3f7092508f6813901f084e3c7a01ac03521e211d413640358b060f441f883f307ce43d476e902904da057c870805d006a08f43868af5081659444d790ea8b07160c2dfd3611db9160e9dc90f500f24a6487b826d07ca057c0bd8b1527c243ac4c492c921ce109c7a5425b87de096a2a6c0010a8a153c4e74287850e594201fc50913ca4a5a01cc03f0072011474445438a860b2c76e45439d52519c74e45398d7e1b9c559447191d60f3c2c9854c88230c5469543eb86aa00221cac00108e10b9e1f98b84852f443498140a7814e0a5c24c8bae852f029c14b8b9f0e322e440538695156a0a5c25c8b9e852f029c14b8bb30e1612dc55a429797221c2ca2980a70dd22ad418b83890f3220243cd87cb146e11245d680d908f622fc4618bb5052e17cc9b592932816510411a85bf0b3a167c1d793a301464cb43d7853916f21ee42a1948307d5029e053958d05ce0c8c5db42eb92ae482a173c0a70a5a114c56d8bb6852f28dc5da86ed12f22eb2053cbb5176e2ecc5c886ed0d622ad445f88c3146e1cfc5cf878706060c7c1ca8b790f2e1e6c3cc81370efa1f2c40480a7264a0bac17385830c5a11245d6940b24f251049b589790b7e53442b28410814f2edc5d986b1156a2ed45c8878706060e543cd87cb0f2e1cb418f8b79026e2d9c51b873f173e085c1b988bf11860a5c479849b02ce01f42248bad01b2502c93c944103e6029c36b4787976e1cfc56d8b9e8e7f1ac42578ab48d632e44358873b86462b6c226471989662eca385cb910e321c2c5db471997221a542548bb28d2b1a541898b668d2b1c648ca8079146e1a5439d8bac8e331c6439dc449095a2e7a38cca37176a0c0c47d879b0f961c9c112821b02922eb406c94410d2a502c44583af00f22e7c9c096cf0e9a05da385ca37176a18d44d083af0e3208945a886b10bea035c5d6844d0e1610e238cc149146e26841d78bb30e322eb4b1b84a7173d1c6610d86ed01b217cca208f6d23be1f243e6859b0f3a23ecaee83030d1227245dc470b8b621f341818f7a8d6358145bc8b67060a11245cf8bb5146e23ec3cd87990e4e20245a8879f07ca211234ac21b01b225e480186950d621c845db87c5126626821e0c3c11af212546c2470388c23dcc0ef46e78236047c56f46bf823604745b246b3951e0a12036c06d18d51a0e6738eca8ca71b2431a8aa28c7f22c47b583db1d2d185e7aa95188137005400e8847013518562f489e311bd173e7838f9f084e3e5a067c04d019e3f321bdc83306f640422c2c0371d410b2e165826c8af327343c3456b957a2ac41898aaa893f48e49b24231893e12dc698400b801608c22aac00b0d7d0fae00583ea8a47002c86e432f80160cba290c00b238d147e00587c089d7002cb4544d980161faa26ac00b0e7d07ce00581f2897b002c381449180161cea246c00b0fd9122e00587e48903344c68a44718de2440a234c05b0afe1202233c0670fb911760918674888b386c6b5850717490f2e1e583c8885305ac0b887f488473c444c289d4883f0c7c4204413840623da1bdc37b0fb9101e1858882880b1f5c14244038c6a104a1ebc82d005e1f4a1eac48b0b9e12321dcd6ad0cb9096e21d806b04b5075e28681970446075a1d9c4490a1a1052067c0cf02d605c438c437b80ce01943f8435988763f14777844b0a6614aa143c40b0fde267a11dc6f503c1002e0058e8504760eca12dc44b027a14c4443423b9c3208ec718800b04fa3a1211dc23b1cde096c6e182871cb60dec7338359076b33543d9437b84b6370c1bd800b1d0a3ec49f5843b1c3e00749f988931d010a1e1bd800b25323a1211dc37b00163a1411d92991cb508ee0058e85084210143de875104fa386411d8e3084b70a1c12d8de0850f002c1418e8484b7002c74282611d020a1c73795bf1cb638641ef825a850f002c74295bf050e396a1d9c2831bc10a1e0058e8508e611a4143437b80162a3c74242879ce61c2c73d425b8ade21f2005c00b1c3102c601f856b27a1002e12d8de10162396c25f800b01620f8472d425b8162396c005825b0e8e102c3d582871cde0d64733843b06f60f44226437b8162396c12d87470f560a1c737874f0f4e51dc2148e7b076a37dc7f143598a46148402e83d707650a1e20f962484b738e400540b1801600dc2b680b11bc21ed492c8e810a46102c9ee82871ccd02c605893b91d0102c6005852328561d1c20587ab27ba101c73386b31cdd002e6e1961f1b86002c6f080b106f6396a058c00b1bc200f42b693931d0202c473786b31cce096c12a8e1e84b715f4291852100c645fca1683b88163002c6f08523080e58a43de400b80164d8472d400b87aa39bc058800b085239ec70083b504da11c4739400b87aa39bc05889f31cce09fc13d8e551c62096c2e080450ada148c29083a1258a1e943d083590eba102c138800b07650f56291851f0b7e107c201890f0f79096e291852107aa3a0412d8e1f00c616141dc890f0f65104e903932b044a1bd440a95ee8823150c2fa85390ee64e842d291dd2575103e547827505090f163298910877f406c216902686fb44b47e342a38562) (ReplayFast.packedGroup 6 0x1654026801525fa155ca0a93b5255d165602686b3151e014400c80170026164613a8f370aee1af22b0c48708a513de0a3804904ca093c028804d002e005400987bf0dee14043838453151e1acc27b88190aee564445a8d5e8a0301440268453151e2364359448783d61644071c0e3052204a2071c2f706060124132831b00a2013409480e3090e13dc5488453231a088c65d85611032361ca0a921f047214022b0c46522ea0a1227bca8f1e7a1aca243c0e306360124026830304ca09040f582f7025213842b08cbb090e1a7c27b4561aaba188c06b88bb167e134c3ec91e7051e526227bc051009a121c547855c890f0c0c024805100262a44492840d9d56525a071c31b0092014400a830304ca07ac17b8129049e004c0ca92d3081a15dc13e8a8f068a187454882f3119626c40718443292d103600c80170026158435e887a85ef121c1a78303009209940f5824f063613dc37b82f7053e295409189cb259e5a8469342f7850201442bb82790092013400c801505ee055c091851b10323abc227861508761034272834085ef04a492b8819089e10fc30a82f7037913de14081eb06060124132831b00a2013400984f70b2204a492b83671032165421d892c8b2b3e2c1fc8a908b230c0c024854f828e494a27bc303053e4e7c8ca8eab292e4172243c34f03d60c6c181804906d20db4094814724a60cc6089854f0662121c2828595172d121e08984f7090e16443cd87370b2a06dc92380c514e916565e4831316d916461c392811b3d13de6758b9718261e3c53d43318a9e13dc19892cf09522e6a198c95909ee16440c284a922620cc22c8ca7317ee442c676454f814e29542a784fb259e29522a7c4a91a4d07ae181804904ca0c6c028804d0026094436a93d70a9e15442ca81eb199648348158157024616441a782810bde232430080a712b629a2300c4f706823aba2f7c281069e4834091902b00a2013400a85ef1396146c79b87ab0ca2106440c4591863607ac81580130606012413282510aa2213c8b141eb86060124132801304a216549eb86d50636014402680150b221804302854f009201440268015050217bc1fc87e10d0a23244558419103207aa2f7c83b2419164612885510a9e15149eb83030b2217bc302827919960d9c49f920d243e106428c919507f2206428090088b231bcc33b85908c0b1544665830322f21a9c1fc949718a9130e13c8e34890f084410f821b0ece048c51d431b8606196c18185b708a61bd481a85b708a61bd422685b306360c0c0288019002e004c41e8487029a19640f0855f1242194c33c88cb1e9a146415e8123098631d2243c017060616dc22986f5107a01442438303029a0784490887c890f005c18185b708a61bd441e859b0636121c38e8bd91936048c2fa80a711ae49da243c3730b6e114c37a85b30b5a0c6c181848702464dc42868af7141a23b437684af08ea2bbc5608ae715b21c149c886670bea0b6c2458802890f01240288019002604a490091952bde3aac28c89e31e6e0ba40c69093219d0c6e322830300920144026803100321bc439a854f0a8e155c2f5865b0b3616dc059844d08a604a42fd9225044a142cb02815724023e4430284e11282121c80a93b502fe0d3c18d887d11061b5c38588609107084410d8a2e90fb0af47a6486196de299c06296ae8e174a04847879b0f261e0c7a6870b057a28fa385cded0e162d2c5a4933316a90c6e7a682bd06351cd63788659136e16cc32d471dacee1c7439a483f957a0c445cd483b82460dba40acf5f0539203e15e948a8feb1b2448c895105f91faea93891e8c2b10f430a403d8fd600f479780371d3500f63f58033007a3ae23f6c16b02e2082a01cc03925fe3ab40198f228fd70974aff446782d2119a3f2c21b07021e6c39390030f3e2f6a3e0c7ab21e11ef610d87b482bb3dcc0ae94f08c33186423147b9a9b2042a3dac6e32c722e323d7c1852661175e1d685d712d91a7e8ba86b28cbf229432d865e8d370234469469782f6018443f804710c1181e0478095033915ee01084890d3e018434d85eb0bda157c90640218f5e1a7c34b802109120a442ed829f152255743da80791cbe0ccc1f486a70a2215ec2d08607235e435a3dac7af09121a7c34b80211522557433f82910252188c13283e901ae090435387690a211a5e34d8697029a1aea3d7c5ed0f5e051c34f80610bd6402c12a925308a51ebe34f80210e5716dcb5545718252156e29c826c89132a3c244872f0ae21a7c030855b09c2484c94c827d0e562294435861d17411cae5448d6d1a322ea437680c52a9e21ac30e8cf88c7304a4a27826c8ae32a3c2b845b9872e22f45cb45718d361a5c33585710f5e16e2244c69b0d2e0f443da84890ae21caa244c7b507a2122494c8e928913114c34b869f0d36163c4c785330f7218e49e084888f731a6c34b89688913122431c817d16691ed634f80610ab61a6c34b85710cd61ebe34f8061029a274a3d5c2bd20a51e9636186c90d9e4d5c39c42c9859209b23c5c3d1273228521d8cbc1076243da0dec7f1050a06f40e2820a8f0f2c145948a1d2b9e2c82021c0451b250106021804129091cfe5e791eb08391c6637486e31b451c2e5b18b4716de1b9e10d908e8daf326c63b908f17b100d616580348797110c1e5410f821e53ba35fc2b1232e)))) (q (q (ReplayFast.packedGroup 6 0x47844bd46d593e24204182831319c90fde1a2822123c21b541fb81230442051c2cb800100ea273436c46d5868a027413243f78242048c000807507ee493229dc02f0345117601783d103460d1411091e087ef26cc22e4345805e0264000808d12ea20d41fb40bb93b65af204ec0b30d7a088404c825f23c23e449008121024602ecaf1802f013a16dc1e88a8f019614ec997899706ce09cc1a2453b8a7606948bc917703a2166c29d87c10daa40ac1848275095213e46ea8d468dab18048d9817f179e1c7c86c46bd805e114a34fc8cb12ce2bfa33cc32315b50d5e1ab87ae8a032f7c2804661863e1caa329c633140d1946164895e855f0b2415746478dda1c622c2c0450b09179e01285e68a9b0c742a64345a6ae065430f8344846708cc35e416d82da267221bc43711a917a6330894082ab05542f444839286120a31dc2bd21b11856188871489c705c4271433d90820bd419e460d84da03d415f8af48c0f1424724460585020fa2300cf4b057a3cba2f7c26b1216200c05f91e7260d17562f285030b2b3a44ad945618c8e086630392008187029c2838d808107020c5968b050ac20d5457e8ac9069e16540618219164e2ca4446889123ee1c9450e459581062cb406184f9164d15860618a1d01062cb4582897d164d140606681c30aa5030e0418b2d0aea029c58292970f2a20043cd87cb0e4e0d84b078a1d0b2a140459486df111a22442b08b210f0e17cc4739003288249dc06185e11b6a15f438787d10d1d16560418b2d0aea141c053459185263cda2bacb05143a06942808b2901062cb436f821b1592035c570835f2bba1e6c39387cb0ac22c847ec89f924f115862808449162914062808303160a287410d8b2901062cb436f8ac90bea1584847860b2c0e0d3c1aa8361101a200c03c8afd014e1c9c8f3819525c6184c8ff92d3017e090413382652d220a122b0c50106062ca42cd85a1165621c424b8b228a032ca450e8b0501062cb436f88fb0f361e64393880915921e7c1f291ce81072c140418899143a2ca40538ae106ba4a0c3cc88090f26479c3cd87270dda2b242fa8613239e1e7c1208994810714045708b0506062ca496380a7138e1e6c39b81d501061f845924501960a0c0c593881f09c2140442a80a68a032c14593830328bd13de0af826c893b05ec9c9865a890f194c32a447d893a2a5a225c43b08963bbc09e85330a6214ac443440f9d7a2d141898aee86ff179459d43319a320d745d4431b86be241217bc0d704361bb4aee908f0f26166c8f3885b04c90b5e2578c0881c717d4390872723ce2034071828e8523529475e8aeb06262d02071c24104ca166c30540198606013418d80e30b36095c00c81230522557490686231ee60b5c17b8367032a4b4cb48828504ce1eec62e95e685ef2c2410d908f1d7a1b4a16bd4a51d7a2d0424c8b32858b086c10a8b0e821b17d406b890b01da1c9c40688450c161b946a340198032038c12b83030252043494d81eb9d4a18eca0a410d81c6166c18d8113269a0c24086834f03d609d617b837e83d7035c373896114d2083c28280c524ce06da086c05100920c6c0718257003204a40ab801705620434181804d002a07ac4558a8f0d664bf42ea85571e9e2f948b1902a83d70c6c184934d01ae006400b80e306060124028804d002a0f44b35918904ee4bf45f2840f0bb61a9c2c5909306a22e242fa86e508fa2d7c1868960821b0c0c0c6836f14e240c488280f51dca41b42b782d728520e7462b401981c6095c18d8303009201440268113002a04341a7828104f20da409481eb269a0c2413a88ab0032155c16287031196146428d92b50892105a162c55706063cdc4a68519083206040fe881924a6029c3078a690452320a00cc0e30636043402680510092095c140827906d204a40f58015069e0c2413a88ab0b6a16bc1818019199648041a642758b360f44b35918919963cdc28c84191032029c3a182c483d70c0c75282ab0606051c7b98017060605f4112851b21c50436071825706360c0c028804d03d604a413a810d04fa262c703870311fd043614286b3081e36e48c4854d021909d60f580e304ae0c6c181804d00320cc494d854d0d861b2431d898f1202103c13a84e9095a2752207c2850d664012198c59b269a0c241988267050a1acc8028db923120432198c331081e083c4b043098612529c5f986a686132fa45ea8309182d103e06b833112c20314961837f999232041848d4286630dfc3dd82f798be21620f5c0e304ae0c6c181804d0032029c09484870e8607ac82e86b3081e16d4133900b14d215d49a686ed23fe479c3c9838706ba400435341eb814e0c6c071825702521d0c243859b06060124028801307a207ac1628f732732424a162ca69211e15d20f5c3d104ae235c0f586c30de6392c253902a83d7462446b86770cd6263a071c303009207ac162854f01c60c6c14f42c581c60c6c7e880e305ee07ac181804904ca0c6c028804d0032005c0098123058a13dc28d8021050a164419844f7858a038c17b80490636014402684530d660cc4306888107590cc6091835106610b1607182f708a6048c28a8051009a0f4454786b322ea1aa446b82c4890f30bc605831317b1038e17b80e30246121c27b85150a0113de181831b03d60bdc071848709ee01241328561151e) (ReplayFast.packedGroup 6 0x1734547845308763a4c140865b00f206ac024809b0242106400f808d1976049a0d5c1dd035628d45c78ba921422d3a090c1210fb915ae37e8ed321aa11342b587b30ea250ac80d456b886a10ec9ee90cc89df10f422642f9823a09b2090c16f009205cc0008847087e234a078c0f1244a114a078c4532b9a03c413f84ef02e6098432d825502d205bc024809d0002048428591ad0d56247c9fe843f05f2157480487cf10d503c62778261011a57342bb86a902d205bc0248173013a00044e282850fae1c0411b80f103fe381c44786f310a113be0b982610cb6095404681690092027400082810bda17ac13e8f8d09de29c435388a5095a2e8223ac47501050b3613682cd1d7113f627e8b6315560c2c5af44fd89fa2ac41828aac89fb0c441838b74862b13f42b58315107d1abe8308a28877f0efc78f41f383e61db41474537893612c454f428981ae23d411a82890f25147628e85368d5b546c08d811d16d906266f681888c9f193c40b93628d2f17cc34b404180823e4a34bc6e50c1519fe87188cb020e231a2d5c5ab241500b6016880d26d5192e28c95ee8c7b13fc9a2462184c22852090c14901260fd41e581208577027415d46198252178ea6a826c8ab315ec3524357830a0c44108835d026e0a5449183850d5a1abc2ac83568b871ab435b860a8b532814457411182221ce22c4c09d235915e62d4809d0e9915d60ce834a8adb4b1c2a9d225025114ee234880a873f2e3c5d592d917450d1e1a381d5073d0d1e0009213068e0db472843478ce619c41a344d5813a21fa1cfd21323910cbe094886d04d904e6378832303c1001e376832f0616001c3cc95dd0272086c1b980d709aa0cac1cf400781ae1bb48ce876b101220843cf828f272221142f18006873f0cbc29d8727101a0e7a29dc1650f3d14962f2876304e10e7e1b9821b01ae04e41978311073e12f405291e7051e1bb49c888450bc609c42bf875f0ee6128c2d2439f8dda1c843c9880325c657749c8826b018a1d8c9d6432f81ae1bb42fa821b11f656bc9a5823524fa22543cb87930bc602043be91e7051e15fc00385a5264a1fbc197839e87e3112439d4095813a2ec2047c08f012a0fc2278c09d2c81138e1129328879720b4355812d020e0f2a264d3c124022302262c09d0f6d124e04e8221246a1a5a23dc1df10623dcc5c34477951e19fa1fac09d07250fbe3cd82f70e4e4c72086c20f018a0432144d1e705120a321d0c02f0ae90dee8d6809d281d09de2ab82ab04ed089e0b8822685cb2ce45e484951785096e72f87dd15e20cca085c57f0afa41d204bc20b02161d82043d361010e44fc04b837b0949025e13082e51f0e416489f804522da0f7c04b842b22d6096c8a7857d04ba4d9c7634097a27e0f7c82c804502fe025c1d042e59f0e44fc8ae826122da506404bc7a30ee6095483f8dd1012d021e0439058812f097487b40878132021c130916c810f0b9489f825d21ee166c1f79367229e11dc043826d057a025ca0742e584ba43dc1e8820107ea4d9c8a7916d08ba267c3f7840b234e095483f91bf05ca131423d873122c911762b695a488b72ef424c8bba88ab0d2c6ec86428863162c80244298b12401220bc10526a6027409644098cb61a9a1bfc5091bd90b7e16f84c8868b097c32542e389e22e32164c6a309121a92161c6352a050afe3dc86188537083c062837e83b3027411081d8852f086c4c886b72b5d073694b94b5251d0546309930b051902ee04e8c5080d3054401780991a2a01a405d41518d7a0274110815100aa24a20e1c0010af1064604e885680d300bc04e806882a300bc0a8834f18fe070c3ea878d039a01c4675819123824ccc149924b198d070e01781c309c207340388ceb052e064669a802f00e231fc04e8221000209b40c882bf01ea32fc41882b108620acc01285510aae152422d8409082d0a5e40d94f51a5a1154b0a4191813a00bc0388ceb18fe064414b8cc7052a03d40ef82a32b3d0a5e04e8221197d07360178d3f247a064404e82210ff9070e0c881bb813a170a0c8c151005e31fc0c88d41063a331c1918d3f0ef60d9c675419186da05460178c7f013a228c1109255005e06ec69181c90386455416482c302a2567c0ea8191063a0ac20c8d64f0a4905460c886210aba054432841c390c6064491841bb805e0274451822124aa343490293612d49048e06882e3170101de3f4812280c3094c0e1809d009a10a403085530886113a030c34508520c0c04e81cf039a114c2db829700c20134a1281210376070c2a980cb272e01dc068940f017e16046c886ed046a0a6c8728ec8868b10a404e804d068a0c92214c1cf0386027402693790a6a1b0c24943f7aace0fda1a2d39722bd0a5e14b943a83b7113c91c84528327565c77641239d2a2dec77e4121804a212a02ac00100a9043e99a929a813b043c0918121013a05ac01789b1000218f2087c09d03aa0d1404e8121024600bc1108001021e18f4214410fa42a076c142819304ee151c2ab925d021e232a1a2c09d0242048c2718001136600bc22741eb83d60bfa1a0c34122d1027604e87a906890fde640835518dd0ec636c89ff04a10d161d883f7068a027401782212bc6478429d83f9282225ec87b43b18dae0fdc22e83450bb6055c8708edd00ba0ec481446d7868a461c1a2802f0442)) (q (ReplayFast.packedGroup 6 0xec2106c02102120ad42a88549059209f41588281041a2a3c0ef861b0c8607f4247851c85930834141c02102120ad430f81d50c364dec90681d51b0e0a04164420d8042042415a861b0a92155c2a882b103be07543e08827151e4dec1129005099209940fd854904fa0a0422a4109951e005caf881050b920086547882700420894111827d05024a64877883a8043075441381090de60082084c20d03aa209c08482f30482163474c8d87078a075414082830b8e181432f883913aa235c51e853d018a035c3b48b6e878b0f141408283170108360ea8827041a153c08482f30b1a3a6414084611b0e19c4379855888c30a0c140827d12ce041415b93f708ca1184a4b921f1335118654887670c2d083612a8109821211846c381d5104e16340fa81f703f20bfc3648265041a0adc13e8281069504260ea88270b1a09940ea84611b0e3dccade88430212119c7044843ab7a209c0ea82ff03aa1c0c3f3883b1cbe09f414087a48fcf00bc3f34021804214d2230c1d51ee60084230869e8fcf1f9c0bc458d83aa05540ea9005085259ac2c682ff03ee5a4423b930e907704a47f14839a0663d2a413ca8f08a5100641381e726890c1e476840106220c1c536483586f2035c248481b8132114a3c2c27f258e4eec28586f329561e1496493bb22de3f8a40bc9d5028103ee07d89488b0b086c51d40438bea0a22020c0430b0a0102291c3291efa3c02000c0010a451a6e000869a84ef000413b4029800200a210cc001043116ae00085aa812f000404b480b80023f920aec00102b91586000856085d70004175455f8002157a3fec00116851fa60008d828177000405d4675800219d20fdc00103f513a600084e8833b00040ce47d780023b823eac0011f5d1f46000886482db00040b647cf800227f23e0c00113190d36000834c8f7f000480547bb800221d23dcc0011bdd1ede000889c8037000400d47b5800227a23d7c00113bd1eae00089c08f4700044d345fd800217f23c6c00112b91046843831108211dae86884e48ea32b8c08f8ab68e17105c8bc46afaaae30522e3c6050d4d14de29b86ae819f01840674523817622621f5c27f00ed0be610e82150ed634540178b02828304a43a8413982722c6c1f5870b05f208ec24d8d5882730fac0178ba7150e345c09c8d6f16024a5c3d1879a82730fac0178ba7150e083c38595ef0a16353c6b080c5030e04e46ac960519a605042918c2087d7359c2e3870b07d6345a385c70b174e345c3c68d4e8e1735b43da802f0952359a2e3c4ab16350be63858d1705f21ebc3db8ba7069e0c0c10883810f36171c58d95ef150e13846f68d4e8b8f0be418187af0f6e2e9c0ea8c8f0b8e35843d587e11add1ede01792c706ce2c6c6b78d1719ee323c33495cb09c24de23d7c7af005e1ed6a678b1a8f5f1ebc6b68c8f05f20d3c1818ba7023e345c1b789c30b8e1e5c6b087790f67164416847af991e075418192c7174e345c2e387e11ac10be63d78ba705f200bc385cd670606345c43b8d4e85f31ebc5d38c8f1636345c3858d6f05f201843d9470ba58e1c2a3d9c21706be12ac6b38cbb258e35846b784ed0f691ebe64787af06ba345a3d7ca870f5e03146a747af991e069408f8fc7283604a40ab87b70f661eba3dbcc8f034a047c0678fc68f673a340ea8f570aca3c84a1482531e651ebe12f911a839b084445081cd06c2109c96c47ab974e085c371868516020e1c3cd8a870f470dfc6a7478f8a0e5372377c15f1f8d15d64528408808f0004023827b0ae91a6e04982250d35105e028841687d7353c6b386ef174e01c41a38cf707d635ba377c6ef150e031427f878f26891e363c6835d191d1e3e06b8c208f1b548454380c525563082164c6f305911e1e0628c7087df086c06b83ee8a43199c0c382d981ae1234290876f05b2184a397c5db2d321cba3a5c7f70e951dae107821b171d19460628314867b041419e45738aa2093c665449d850245e20ccc65103310fbe1f795dc826b28d453b8a8b039a2a12099c3230cb616dc32d857307521272008c133026a00423b3c1d5253241a23b1d14708d711ac1364761894a3bb23acc4a522791d4629c8fc68e9b210c105473b80261eb239cd51d0a791ab6356881f289d046608c8c748e6b0da4444473182521ab4136472b87a2112ca4b4719925a4f5a38ac8f301051c3e8808d4689130d84244470b8956359a383d0511e5210b481b4705a08653447fd4701966e36646ca442b9de23b8a093d3b9024d1056796842b2075055631b937a827b04f47778415225637ac105801d004a055237ec32922b11b5e2f2859481872f1c061458980a21622335c6c105d109de13b8d7d056d03262bf83e50191149605085251c3918863ac93428b9b0c4c597456b894a40f2244c5090b2910866379351196110462089086876b188474941dd9e6241942169062835706ac8208f4a835702cc2448838824f049c79f83e11d15049e05990d9084210b4093848910720f8476b412787a202cc8c1844b129502ce37e812701660f44226843b142902ce5e78a8f179e1bf42e6827d089a10d421d81ab2d22114c379843d00022bb43358677050207740598ba08357049c2b581ab08563c7c7a08f471d1650bc1b841dd98c2431a0d5cf4521b643b484490231db20ed49ee4127979e448c5e786fd04c2) (q (ReplayFast.packedGroup 6 0x38e04a8a7902760c84688835b2c0a001418f80830c1e302c692887101ae0984071882086b70c84688813b0c8229e4693835b1c96090460580d70ed234921adc399064304ec04a8321273e020a190c35b012a171c0a9c13b02a6025419086f529ae3ad4ab196c0864329e404a852d00d2020c10a92c71a52069409d82d51a4e1b74692839908924cb468e83af01b217cc98d843900fa1f343e2876f0e52200c076860b0b3a302c65792ef0eae4d0a09dc09502760e84190835b8962349a190c09506420aec6884321812a04ec0d7c4af074104ee692813b012a0d6c6938403064211240d744038962020a1adc09514f20014246413b814e025409d86f508060d6c246c5c71a210d6e28c922106b5100e04a85c71a22100c1adc4af010504ee60585f51a52183c66280951a4e18a409d8d210a0e12c426c808319d204fc0d7c4ad1a2104fe22485da82773314314860f1a52302c2fa8377012a199c28f8555091a16848ce813b035e344209dca7901b20ddc4b989770e86061c80180ed092213ac01980c1027e04ea190c0950c0a11320d7c4491a39025604a8c0a822b04540d740959a4602542558082843b316419080ad81ae0d6a04ac1571a4a17d453c80d71a461bac10e897312ee025403c845307a202b430d852f268a501c6e987d90aca479c3c191ff0c2615fc02d82a0815b0274278817b06462c6204acd2514f2348c0da84e11036114c30d80ad01290d6e0c2818302a104ee09d84568543170405080330112115c38687110eba1d141ad82a104e1186e05384fb1a4518161128825089206ec01780a7044a20946908a8f0e864e7c6629319048e33a22edc1a10132089401784e3038221ba2e4ca8f2bf61eac70845c787e218e21cbc3f101060aec24d8d1e857718d437a85b70ca9023e04782bb18fd023e52c808f16c6083c64081430be6036437584a909f61f2425584950d4e0ebc56e89a118f50aee0a18435001a0aec64287e103750aee52c808f05762d8a047c08f15ba0e5c2558c7e896f0d9cb1d4397828610d40dd850d26f2023c7b28adc828731e40a183970892320452c8c7f113e2f542fa8c77084a27d4642866d01c10e5e1cb8a59011e2d8c63a8005190a0aee64082bb18ed0e5e63a84af15b9050e63c86a702860e5c56e84b718fd0e5e63c8449072d050e1cb844918fe023c5b18c771902050c52c4397872e1a9a047c02f011d0d261748348872f12b463a42bba68e2f520ddcc7714b2320463e8c7903621f1440181bb216232120ddca5918fa320463b8c7903621f143ec943918fe1f3439492c70b0a2d8a0a1c42517a9048e06c8e78811f0e5c63a808f024602b613f80ac8247023c63f81d3024603848b14123811e0e5c63a809d0442015463f8a59190a1b840e984e1013a1fa40668929028619d403c8122811f31fc1cb8c75113e0aec04784e106da321437092df0fb62004270834f0d1e19a41b38c64811f02740dd86cd011e0252293d595163a3d32131c9351fc500162a5852703c212bc1e8834701c204a400291ed276e0e9c041827f2876004c00b8cc305e218fcb098aa6800b0f441a3812903aa1f8407086f1118e3f8c34c87850a66037c04185410c6a098c3088005089a110485c45b98d722252293c32303c3149c2dc86f10cb218c432d800d0e121a840a681e107a20d1c09493b704b31bc47f18e0904b224d40cd94bb08a516e603c86f10cb207841e88347026605ec7c8882d198611dc22982250b71149e00686f10e121a8429381330cb2196c0f083d1068e09840bd8f91105a330c229853308ee16e600c86aa8a4f196c1e8834702520f4413093b70ec1038629381d5276a0384a1d4527801a149a2d4c86d289e2594021c6ed008513f607b92810f3613f42c6c5051bd913f627e8771156e04745b441fd9426142c0418ae70b0a49ac97b417983ea07f40ff81790eaa4802279c7250a5d043e0a3810e838307e43f5408f8382023a0e6c4f30399161610787868af70c7c42f45758b5225422acc1d505090a66557829888631b04218435987da0d62056c09d015914f6030916e85f3086c17c400186da0002043c0871e09130e54791d6893f00342ae449d902a114a23bc78b292d1196082883c88c309ec26141c182e6070222ac04b1bd110c636587f488533b5476e403f86c200fa211c49f231d0f164a288c682bb19040ae439787a21af21b5c09d02f50b762f28b0e85b70f944ec41f386f20b6c16e81f284fb22f413e42c99ee21a0a13ec3970b0a16e2106c01700323822010c1d50af50036413820d0b3600840ea8a8f050209f48bc800d0e1205340aa937b0dea229c318863300360b2409c8c7517ae296c78886e685930834547800d03aa4dec318836b04760b249cc801f07ae3822164c20d03aa0dac1308a15041a00340ea937b0c660984318801b04fa1bd41408155029a1c24453823b004245e4849818d0926213425186d2801b0834547825700420754802843108520bec0068db906d611dc1da9225241900361068a8f0042075414091790d4e09f42cd85db027231d45eb8a5b078a0032106ca8f0502209c106827d004207542ba865b0d4e0b241e2c13917ae296c21186e50e5e4b1c5b242c9841a075432d95de8507094439d86d8841b0754010849c82130af47744021904e08340108109056a15440ea8283044a) (ReplayFast.packedGroup 6 0xc0c01483f908920ebc0518059151a29e40148a950be600cc01780a707a2055c10895890f361f2c21c809f00ae0214388871b018d0166051803302e600a41fc83af005e0154053830307a2039c06080a901c603ac181815706460c7402c40a980aa038c02a8029089235cc01780a7014602a454783d1060623ec3c98783135a26a40728157063a3364aa68c2516624d2c1228243054101664dd89bf1936362466e93630c521e5c3be886908ae016402d9368814700a402a802f014e11241e880a902e60c0c08980e30e8612ec1ae83810f2e1e6c3bc87370e4e049c77380a31d5a1a440dc80ef03ce06ca093c303022612fc16940a984a605cc014825f00aa2a3c1e88157015256840939587285241ba093ca8f07a2561c77540a99d6e3fec02d954d109240ea02ac029151e033c2ae8055015200a40938427279249742b1813507ce450a09ac329084e0f748254127815201540178029151e055c028803307a2457482c838f014608ac1f3914f00ba115c079812c815302a40148a8f019e3e1a054c029019e2a3c2ae93c900520f9c1948055019e3dbc2b283dd1e5d015606781731d3600a4547808702e6109c77b40298052007402a80a9024e033cae681d504be0482093c01d02d600bc47780a900aa00a4ae6817d03aa089409a8127089a01dc21d83e107b652c4890842f1eb504d6af7872b09de1842093c72b2cd602ba054c01d03aa089401780a9024e04d491288251bd61fb435582472d7104d6017801d0152033c1b781272b9a01540ea802902ae04d4226807704be10ec21f8eaf0fda068435881bf0e0d04d629884e1015200bc00e836f02d6049c1fd834f019e01540ea8303044a02bc2e885751e6e04d417c8139030a17945d581891a35061617c8f87018a0e7a0bec2250d82174c0579220824f573402a801d019e07542ae40b58bf61762054d5cd003a0154067816b03aa089401780a903aa262c71e85d7050902bea1f896d2c86082a054cba11ea2275202ac055003a00a4ae6825f130d015600e80af02d6044c6438139005e029c1818225016a015427092252442113405486c1024e068418e89f6824f082c21f84dc816b029c07189c70f2e1de46438d51030a061c6798d4b104a354c2c89668815f0c8c00e405581c6029c09c8a8108f21bb46414031abde1bd4afc82df29ad0076014919502260894017817d2402153c0a28055014e00c400e93b9273202d437a95ef08ca138409380af199e354c540820f267633cc3848348824f1bd42329399190e1c2446b8320816b4e648c49479016a321c3538c5708ee0c3407140b5816a27dc79b80a8816b4e64057c80f08ed02a66a98a811aa202a46a5401d806200bc02a8029089a4654ae680af2bde007432540af930e4022018c055044a00a40be81451f22465401788252b9a1aac9fe80310cb6103480440318de61a140188015001a113443585270b76106446286592312083202ac22500523e44057800d232a00bc0ab80550dea04cc09d916f0d56196c0bf8019024e02d202ad5cd044a00a47c880af0a9e465401780550de620948b786ab002a127c061c8df1166106202ac225005205f40a2854f1f2211348ca802f00aa4884362819f088e030c47788ab0165067e11280291f2200340be9195005e3ed4474881880ab0894014817d028a153c8ca80551d56030a090c2db0df9030e0068477296609d42f286d480ab00a4006854f005e015205aca01077e50a40ee825721e62c348668f41097e437a02ac8ab13aa015404dd0f71e96025e21690d880ab37dc13f90c4805300a4343817300aa11343db95cd119501560148687106657342268055087e127a02ac0290d0e0894017817304c205a43f3844d08860e4c08395cd001a03444198079014e015428c86850cb65654b57886b1e9a0af45bf8a5d1936321c35385bd041e27b2014c17303fe1a6c0cf8029244200bc07885188053040c0ff86c5089a025c223809b0051025e024806b0f5e08940b48173089a07ec21d85310de61b0c36d81ff030220cc089802f2b9a030c04b8819014e038c1a88743279a0e1a04bcdb91b0e132404b848e80ab1a1c02a844d0d821edc29884da80ab1a1c05a82250c4a098422681210f6e137c364800d0aee09543e7401d803a015429882251f2205f49008447118a1b2c26f921b0a9219642c394972011015611288250c1e14c42708113005e029c3a180e3099e133421e843f106e1a1c2f488d7070e1e6c39b924700aa0c86174909280ab3cdc679401d80aa1124190801d079a0d6c2a283a50a62231a1adc01d079a15442a28321075214c433f401d844a004c00e806b07ae1ee202ac225005e01541e4946527f220ba02ac35b0026089402a801f005e04b21adc35b07ce0f3c1bbc5510cfd0d6e2988321805e0894412922106420d6c1f383770b1e1a04415835106de23fa1bbc22524420c841ad83e70a260f5c1e7435b8df6134444b4321805e08944129221089210ec3c092b506a20dbc47f95cd06f904ee264858b0b261972071c0951a4e038c24c8d1e812b04ec6888397012904ee04a813b06461bd419085ad0c661972190cc0b012a04ec69285f514f2001430780e31a3e5814662862f06ee00bc053874302660c8c1128d2907a21bd426483b50a42348404789b919d23cdc23289aa8277038c68f84a30105))))) (q (q (q (ReplayFast.packedGroup 6 0x142c012806f119214cc0bb8111089a231499486f302f6051c94e87530646030c00a83a71fc50446012801b02f609fc01d853302ee4ca4285929d0ea61bcc037820311920d3c27092c707a211240f1811102664ee40068acd08ba1d8c0bd830302ae05140dd875a828b1a9c047823f11061ba41c2874f0f361c4c3c88db5097605145318a6114be28bc1fe84c0828b220c1c2879b1bda25e45b44111803614cc0bb802500de232422481e3117205ea037c01b037e0094299806f022205ec0bb827f04f205b2088c06f0d9e425c995801b0a1614cc3798fe301be1d4c22f844929b101be00d853326c24ca40bb814500de1104aa0406f80364d84099817b004a14cc0bb814706d20a8c13f803b2652142c94e875306064ee42f8834f02ae003427092c700de023c566876308ba45fc3a7871302220f442248db509761f945e241119c6e04420ddcdc9161a2b320a1c2bf1fc5044609c86a716ca3224645837518cd009600d8533004a4d84994850b253a1d4c902800d0de64b1c35194ab1ea2104c08883d108920f9c3b1800d27722b3422e837d26c205ec181815709c2050c05f81bb06a22e243768bc5046a035c0ee4143959a00ec11f874f0e2636d42358efa8223006c299844d074a0e9c2a28015118238ca012c5c5001a1bcc6bb800d276a0094919932b07861132012c00d0de60f14351401b82221aa408880e10de62b942f581430036130c20c802503e248841ea8b34803717b40888ae5089a07b42fe86f30036111c0fc853480370444572844d03da006c1e181430de617b40888ae5089a07b42fe89350d3d07b608886f303d9050e23681118502050c12981112bf619cc33887b513b904460a186f3244215b4192853503ee48dc350943d060219dc0888afe8317049c59a4143a44a050c0c593610535062e1ca909d0de6062c0f981431ee648320f9c1430de64b1c0f9825b089202b4144829ba7720992144c7e10e7d096e1a78619065e18e407b83810f322024094826d0ae200144b28243abca09120f9c71504da168c7f482e72b99050e37986a10ce2050c91092c7025257ac27480e90de64884963861902520d3c136944f03e60cba0a1c22b04ae050a115d2c7005204a20a1c22b0de61a8433b867104b6090c2cb82b3072a1834353844d086a0d3c0a186e905120954a4b428982722f5c1f78a5a84b7389c1d24245a8a21a9a115c6f32aea08aa121c6f30aee1f42115c6f3246e0bf435087e10862558c57f41f385ee25920c7c707085e526a0c5c6a11d0e11ba0add3632b1236220a8c15119de350c53e8d2702b62e6c14d8d470a16031404789e10a0a047c2a98f1504fe3f1a0adca7d005e2c4410a8d43258e351c693815119de305c135890b100a02fc4008cbb069e11fa0a8cd4302a2351c69381a10d0229f460b85f501ae4d1c1358b9b1006479c146826706ce0d2a0a8c6810de6142c1b486a4829317d406b837903e60b62074c0e907e615aa074c0ad01d20fcc326875881d302b41658408815b01e402c839b151e0f4409a847321ee21ac81490f1020e0fd403c80592a8a12fc7a540a586460292018c1490062138a052d5ff003901f61068d6b00fa2c7c68d80a5015a581466b8305192102b668d80a51ae20c4c64840a59a362a2c09c88fb0f361c9c052820d1ad601f458f802f175600a46a990d700f205ea054c0c521ae08d406980d50006115a052cc231a362a2c09c830311f61e6c393820d1ad601f458f802f175612146a9407d80fa346c1888c9080fb029403e8cfa814b02a40c5831f19ae04dc54581391a3623ec3c9821506e6308c06b84bd192208346b586f506ae063c5d58eb51ac901f609c8c230bea346c37680a903aa2a2c193807d17560d9c144407d82722a2c68d8c23269602a40c5831f19ae04dc47d8793042a0dcc06b84bd014a17d464891e70dda26944d18615030601f40a885c12d32354a054ca8b0272346c47d879910121e4c8f386ed06e608544d289a301523b7403e815b01d22eac61185f501ae4d2c25e80a5015a17049c840e981d202a476e815f04da08346b581d126f2062e2588d7081d32a2c10a80a91dba056c074832700fa04e468d88fb0f3220243c991e70dda0dcc4d289a31846354c2fa80d726964e442ef84bd04ce02940a893f703163592074cf110272346c3768a8b07de308a054c00d151604e468d88fb04563c44054807900b20e6c0ab879b0e4e1e5c396826d01d2096c05f8f0e8457055c72f820d1ad602a413683330fba088c0ca8624841b14b422940eb805e363407180831532362c10b8317089235d407588f1075e166c1fc405f80be075a105c2250c6a16c20fdd013089d07765a3954f17a506fe21e81bf225507360ff880a837f142c22741b99972179465a41ab85ba2c4a0cfc43f29b103d616080f4830f0b2c82c418586da038200ec01d02f505f66718ee4826b368402c412792e21bfa073ce89084e3ac2034cac500d22d32072c411210e173458340c78ca25572059c3f9292e04e2054c1131b42057c02c40a39536199c22780a3143e24e452f40a3805e073451c409f84fa0dac45d408588761fe437f83ed249e42ec2384063a7723cfc0d580b329820d647a0808504c2018c12b81dc80c73b7478f8f3f0ade018c6e78bc10e8e102c24d91be810b098445440598b7e436202bc05502e6) (ReplayFast.packedGroup 6 0x1be0378aeb14ce00440a192cf09c213e465e80050b9204e20a1c34f01c232f41b083f700e22dba037c4ab002332640088303196a2994047821b00de32340b68ae902b60d3c0a186a70b42124c5f08b6d01ae211406292b882b701bc6468a65011e086c65a86ed070e1e64404815b000a06ec353415b811e299410d8cb51932175465c406f94ca023c10d8cb50dda326403783870f3220240ad8cb904d62f820adc08f14ca086c65a86ed00de0e1c3cd8c9902b60db42c68b6c82b732d404786ed193200441818a6501c22cfc2498be103ca2db2037ca65011e086c0088303196a0d3c0ad80e120562cfc2c184932cc22f844fd801902ee01bc90b824d1331056e1a78b1700220c0c2498ae902ca056a0bbd6610132051c2a681eb1c961b0c36782650b3616d4847834f0ac1050e1a780e1162e01c478c401197c206245328cb5011e23ec3cc88090f261e0c8f3879b0e4e086c1b9814307a205dc493892b0bea035c3cf934b108a184c971803304ce02842e085650afe016c05f855903720a840ee84bd026e004431041dd8c26016c0508033043906e653281b9018a0db45b6418994ca32d404788fb0f322024376939117c1050e0c48cb514ca023c376814324f906266468177196a29940408ae906460774353417783c206240bb8ae903da2b6c7b2417783da0f440f08edd196a249c4958a6502ae02740bb8b6d0d4e1b9404788fb0f361e4c3cc872723ce1e0c4048be10bea21149a5861325c64e442cf859d00b6031415041ed94ca078476e8c8d01022ba40bb86a714ca32d40eec08f11f607743cc41e1815a3234aef80ad03c209b40bb81e38fa61f720f0c079022604d20eec809037757945f0418984da3b740bd815f15d105de047865b14ca32d42cd809d16da083c7bb889482db2f845328c8d196a023c25c86a7000a020410a879f0e4246748f3879923fe4a04133834f162e31b4384935682b7023c65a8a65042a055c0a28b3f0b6e056c390919d23ce1e64940834f01c22c5c6368be123fe099c15c415b811e29943cf8be0828b02b476e414381ae2f82090c34f01c1044600d939f0da9015604786f5003601540888a3d14d64de475a85e50892138453188730145044604785f5043604442f295af06062b6a088c08f00362bbc2bd8c6306161dc404a4055811e1bb400d85f500aa035caee95e927121e6c2f284270f9649e404ac449194901565098a6b042e179419b4025804a0294229402581ae17d402a8007004a3d8c25a81b9193100960478215012a57a46468c87069e27d4070807c800f015410a80d70bea006c006808f000e02546488025190d025641091af2a19001e04786ed0036015432280d71ec60204410840724fa1c8418191e7047647fc003815518ad001e2f280071959015656f80830bea023c002821b001a2bbc23a8025abd20d3c2f740219106086c0178a128037009484e80950606008401281130036142c27092c70052112406f8055014e0c8c071874302b6091c3cd83510e6e3dd49238d0081bf37ac77787ec812b009400d8533258e0254ae68051089210dc00d8025012a49742a2936127720994ae68533273e0ec204ac0250036142c29992c704561fec09480990f4647847c88753003221aa037c21924310086012801b151e00a4010402584da01bc9dc8fe300360094224850b0a661bcc15f402580de097c963802529aa006c299850b0de602544b285f52ac6037c29c806f0b3623aca6a80f7289e07849068894812b01bc9dc8fe280df009400d800d0a161bcc963806f02221c5429c809526c20e949f083a70a8e15240098015002e1064231812108aa148a090c53929aa00341d78487048a16844c99160812b009403792c7022214e400d8715001a02543c281430a72003412e81208287006c12e872a8223009400d800d00de02543c2811102862cd40a288cd08964cb419241458036142c1d293e1074e151c2a48015002e10642318fd71e26109c7f041438222006c006806f0f0a142c29986f30a82037c0a18fdf1b364f847e74143803614cc03786f30a16150406f86f929a6050c1f2825908d64d84751414380361be42a0806f29a6044400680950f0a006c29986f30a16037c322825908d60e941d38f131fc23e642a38015084e19bc12984191f49044600d806f004a142c29986f301060444a6985410df2037c12c936127c23a8c7ef849b07ca3522088c02500de185a04ac02500de09b432d92c7048a12b429c406f80de196c01292c7012a09141364095804a09b4963832f0892006c38a944f012a0c540728313062e07f43114095a9aa02b476e877102be1d42037c4490036142c29986f30286006c088834f012a0f9c0378449004a13849638325265a178c29b80f7060609b4a2781890ee2116a088c09507ce006c037830308920094006850b09c24b1c192932d01863f1c5848145171204445188bc4828b003412341118ee2010c61a84991865030e2d494d4812b01bc012809520d60c9204ac0252cdd01be18180250036142c37992c70c8a39ac07094d30a8218dc1a7893500de0f9c0618715014e583c0418acd0ec64d7c04a83810f2e1cb40b38ec51e11030e070834f089200947358637258e171c13694d509fa21b2037c01b0a161bcca69854104c500960128365003600949b0806f0a161bcc13140258036)) (q (ReplayFast.packedGroup 6 0x2dac0414021804200945134021944201bc37a8055142e19a40108a270dbe1a3441187912c963ad4511406f80aa285c334802114320dcc51386df1452189c346881d091612842f98a1b0892287a02ac021144e28442fa8031010601548fe8a2280ab06541b392d30a1a11849fb4031804228644828a24804b17940414021943200461af80068017073c067841c800f023c012807b0dda00440378021000e002c00d88fb2bba3af4185857b07a5009603d806f0042004401286a70062029c856805480631e6c393809500de004403d815700610256005801b004200445b98c9f018a4b8c5f340558042001c06a800a804b002c00d802100f601bc0ab8007004a235c02a8738804b1e6c39380110042001c005801b004a2dcc64f858501290096003800b0f32202403d8021004a029c85880d4804b01ec0088c9d000e002c03781570a0e00942248c9280f701bc01080110016006c65e8b6f06c201ec3cd8737193603143c7407b8016006c65e802116de0d8437195dd002101be003800b003601ec353806f07e22bba037c0bb00f61a9c0108011018201ba069cc9d0105030600383f1001502ee005807b0d4e0084008801b197a2bac5b78143252e181c64d407b8042001c008800b003601ec65e8b6f08924a5c651879b0e4e161464d407b8c8a001c008800b003601ec5778111089232943b88c9e80f7008405d80d3014e034c003801100160d8494b879b0f2a1e643e588011012245c48d850710224d74403844923aa01ec35b86630cca170c2f080c101b21d02069c021000e00440058c9d01a603562248b6881a70084003801100161dc4186939f16bd02ee010801100df2aac018cc9d0bed0086003800b0892002c017801b00422bbc0378ca4804300c4008821b0042328c2ea8c92804302ec35386e30062069400383d10022086c06c802111ce573caee85e50f361e6439387cb1012400c94994410d2e00cc02e89f9277a15f438b840b1cad008664d80310dc6004410d800b005e02ec3538511070a1e544008021054e31ba05dc6e30062002c01780070022086c37a8eb526f2138403d8025193632c41fe857b15ee0e143cd8791084200861b38020804b191400380110436002c2ca80250bca0c0c42f871c80f7004410d8ca30dae324a018c00b005e001c00d80311946329464985e500f601545ed407b8022328c10d80e52b5e17d45ed4031801600bc00d803115de01be64f800b003632f400890ad0ee21a9c181830b02aa318a018c35500220d3c005802f000e006c01086d318de1fcc85687710d4e0c2c02a857b17a1008637180110016088c01780070042191437a8eb500620c0c0128c9b196242945f14031832a4b4c2d5956926ae194c2ff86bb1082536424140258022001c1e888fb0ee2502c48b891b00de020a010c011001600bc3538021004a1dc420140258022002c017821b1d7a0a7c091868b017e32ec5734021801600bc7b28aea800f002c01886a70042006c01280a5000e2f9a012c0310d4e0084005801b002201ec012801117b232745a3407b804200c4353800b005e01ec003c011000e002a03dc00b005e01ec2578ac080f700c435380110042002c00d802517ad01be06c85f30dda086c1b9879b0f261e6439387cb1012400c21c936b00f615f42f085dd1c1e169433187ef0916102c31583b68063191400880210016006c018807d09721684577802f16e601bc39c810d193d01be005801b00620084008807d0b42086c8478be6806312b40108011001600c40178b65193a321a018c4b115bd008601095df02710086005801b197a04e40088021005e2dbc94b8be30f361c9c3cf80790062125c6554021827212bc5754011801601bc00880210476126c530406f80de0c0c005808f0042085c00d8a6b14ce297422480dd14bd01be52d84af0043002c00d8a13005e28f4047802114ce29ac2ea8a5c80a7089437a820b134218d440940118016004400d8a6b0a062972008c08f0d4e002c00d8a6b00a628f4441801100de0c0c24c8af314c2199c33484ad14c6295c09f8a5a80df1a9c005806f0132465424c8a6080df023c441800b003628f45338a5b0b42423c51f4053801600bc008cf651425002e008916300a6002c51f405381a6061405d801100de023c10f91f70fc61e740058827238a23ec1a7830317ce0d545e9807115820c2c5e886370bce51643f48285069e18dc18185e728b21fa40ca92d304e632a400c81cb05fe599c12a823300a60e8c22940d381a62d1c005c00b0177004425486a7094e13840698bdd030a17245b2400b80de17d40698011011e087c40f92cf24de47dc181834f0b361f648f3800b145e035414582670176038453583550572295a05dc30300221a9caae84b30176026452d40d58b36004404782410c5a03543538ebd09665a4c52d40d5869e0044047821f00de17d40708a6b13ea2972005d1f70fb2479c3ef87e30bea49c493786eb288606d48ff861300661494195832d106a002c0a481590c920c643bf91f481a7004427d80d30d4e0354008821300de47dc0d2808f259e4adc1a780e1147a24ec49b872512a5035606986a70022084c03784fb23ee1f8c3ce80d501c2219c04740d580222f9c95b808e81a712a400840038802034c06a8003022e152c22b406f80de023a0adc0c50c7901be03791630021) (q (ReplayFast.packedGroup 6 0x29340028c1e814700ac624807d014a12bc56b402b8b6e00ac05184f9103e0c0c32d40a38cf205e4070822b005700fc015817901c2028c0c883f118922d5c64e8c2a814700ac0bc80e1007e028c56b8ad10dea034c0418eb508922b3c3458aca814700fc015817901c2001c188811d093623ec3cb87950ef220040518c4918720d7c7e382d126ba04a41498c3f096e07e4109829517dd028e015803f000e0c4447d87970efa1de4396849b023a086c0bc80e10b6e19142bd82bb187a2fb41af80a3026e446c16986b502ce081c17640a3800e0d7cae58fc709c24de4094402b805629340518191032d028e0158a4d02f2038410f8a52805715ec5208007060a1bd40bc80e114a600fc0158a2d26f23ad4524844909c2292c2f2868b014500ae01f802b149105e60bc81a1149a15ec520818514a600fc0038305043a0d9c5168507127a1794524421d800e05e40d0818514a629340fc836f0cd206449bc802109c2572a0bcc1a1030a0d3c01f86ed2bba1e54400821d02f20d9c0fc8669241213849bc81a102f2001c1b381f9032200fc376834f2bba1e5c3bc8ad10622047424d94491872084c5f74179846a0fc40d08185046a087401f857b069e05e45f58007060a0dbc37695dd0f2a20049ae8c290f2e1de44b287b2846b068433c8730830b2a3c00d86610cf2061439a8bef15a22d5c003835703f1087601f86ed069e57743c987830342312437a857b17ea08740bc8c30843b0d3c1b38eb503f2001c9998c4283430d3c2db8a8f0342471427084f909f612ac4ee8ad703222d720d0c679032f12ac0104179807e1bb4aee8799101205e45ae90b108922d4a0bcc03f0dda57743cd8727193a1614101407b807e1bb4aee87951002086c5ae85e50cfa16545aa8f3709c24342029c4a902b500fe01f8c4d00363114527805315a612a4625800506462b6c09c4053807e313400d807a807f00fc56980530962312a029c17900a62d643428a4f04361bd40d0831f17e2001c45681970f2a200475a8c2d05c631020d0c03f15a62b6c257813882f300fc569807b89563112029d2970f360d84527837f185900fe01f8bf10d0a014c0ba8c45273e087409c4053807e2fc43429605047d00fe029807b007e30b203dcc4b061a1a140ba8c45005e2d64a5b879510021e5c3be805305aa001c03d898118821a040d0813f18764c94149834880a704e410e81390d0a0c8c11a82450dea089402981f905aa001c1b7897f13a1014e19182eb2bde0c8c0bc8053092e30ea122c685047f08d45ac92b7188908d6038802f042a311201fca4f10ae06440898b59018a00fa10ec4ad1895050e2d083130285085610a81f9183208745ae8175094e01f40c8822b89562b5a10eca5306a64b7210ac21503f208ac10e8b4d24c2001a10ec4f9043908ae522821fa56e28b210ac175042a12ac0108191094e291a10ac1f9042a30541aa8904842b07e427c925b0fb6200410a821d86aa471210cc4ab158908560fc86692ad62452109c31f124905d6254817483f307e460284a91802084c5a5802f1586300c5218bf709722fe45fd90ad08922ff2109ca431806084c603821917ed084e0fc8c05003612a460041f9842a07e46038213000d07e60fc81851695085600d8c07043a2d2c10a8006843b2fdc6018a43043332745fd41f997ee290c00d81f91801085610a8213030a301a10acbf71806006c37a802f180e2b0c1af935b0f2a20049ae8eb517fd084e600831b17ed05d61078c4e82b70384001c02702ae084c00d8c4b1206241c0ba8b5b185e13ec37580c5054a000c0ad4175982e009c04e8c2f10ee0c0c184824902e9084e2548a50841f12a460b800706be00246174175813a08840a383ab02e9082e2548c168407112461b41fd86fa1a5456641fb8b96001a069cad701a62aa20fcc0e1069e4b7204bd3b900aa150c04a827f09ee020c0fc809700c507e6b5d82cb085a3cba0fbc5e500f907ce07086f106d21e220f8c1931e9a2f04a14805d20e907b62db825704c20d1442980731d5507ae00b81eb058e40f41f08eb883d73b941f0910483cb532c32389ef1a7d03ae1af80ea83c345fc83883352249063e383818f0829077622e917e83b30a1435f87a51369073e0dd82848397135c142837b0377004c00a827704a106e6137906c832f31341af8c14832b294c1af8a44831307ec0574187988e126461c404d84fe01341bd80c082ef561c7fb8848829300a4229406f9e9643dc86c84bf2051005e0a483d1074a0e9c02a8549002e0c7415a806e82db2f3469b8b9909ea35120accee507ca446a0a4c3d12b99050e2dc864e82471a5482b40318dbe1794284803082430ef4522402d9a8e1c3c69c8d2b0dbe00b208bcb99173a2e4c3458b948223065c28781d8821b14ac1e740dd8596415a06cc63b207903563ad83e51b9103068bc800681770af487b4095830e43da047c60d000d01ee6258c4d18061dec5f8406f91ee001a02ac3e9000d00c61bf880d104649fa012cb4500362cf2010ca27006228ac5088021141e28641b08025259900c600d8a25010600845078a1900aa04844ac402180de06145158021006101be0108a2500ab12a45144021803628ac0038a1906be01ec02a802100de288c27688db06062494183406f803601bc515407b803628ac3348055142d01be513850d001a) (ReplayFast.packedGroup 6 0x14c1bd916f003201ba009c6572209003e02a80058082003c66585512a4a077c9978007001a001412f954d020a0bc41818113069e0a4c024800306ce04a441681570fda481c06881c106860f34059949705a21ddc8f3828f2852064a007c005063a0104094925706ce20c44654005808209e413f800504ae1c0c026800f19964cbc8c4832707a2003402d95872b2a10b4b57400f800a003c1e8825700821c0c0828257009209fc97f800d02fe45fc3a787a70026043c193805b2b2a02c4b57401380be04a2007c00504ae3dcc16a804106f6004c024827f25fe1c0c006817f27325654b578193001e0782002c04100920994002924f0ae60944020837b04fe00342bb804904ca001492783f907a215cc026810505e60bd40dd96b1037a04a49298069064e0da4119805b0dee22dc24f958680d301244928829093e0f0202dd13f1ece597c84a400580820dec009804904ca15cc128804904ca0104003800d2a9a09fc97f917f0e8e1d741bd801300a604e42bb8573009a041417a8003037617d402d832704660da41b3807d025201bc0ab854f2092027c37b844513ea001445b958701163afa02dc0411062016c02fc1d11195016e49280490252153c0d140538092261a026c041001a012432d82570b6e16cc0bf804d19964cbc0ef855700a60dec00983670252055c3e0939903e1014e020865b009a04140a688410dea152a026c5b704ae3dcc0aa96030a39010613f84a5009a097c026913d009201040ea817f22fe1d1c8d3805304a609b47b3907100b6092c16a81df226609e41c880f92ca64252029c0491dd9013602480070a860b2c006809521b2003c7a5404984ba017c0268079028a0124003837b057901369b0805300d205cc026805300d205bc233800d00e200fe01f81730092001c046823722f101c6029808d04f201a4130800d000e03c4038813900fa01ecac3849f0bca1ff4aca407b82e601241bd80d880e302741b7832702e60124003837b057a180405d80d92cbe0f7c845406984ba017a029d36103c6014a02fc007059601e409a405384aa0974003808f05961c0cacf403f8bf21012018c0e30062183c54b8d891b960fba018d67d01c500ae21585e51b21009e3ff89ab011d008e69e83f8802307d40ff8a7f240900162fa80d71ba606d4a21925b0bba00cc3ec91e7051e0a3402d8f7f29260222001c003000a305c2588010800b000c00280310b8e008c3e380050062000c0718c15148a4de42868449182206c46064023800e2004399800301c6001400d86af0046305460c86df148a009c0158b4d0a1a583460840318062004600380050006038c00d8c19182a2914296801100d100c600182d68057000c07180050036008c60c8a45000e009c9bc8b4c804f03142848363036d008e00280030046305c0138c0907e200aa013c0270006038c1ce8005003630642818a450d5e14b441187c3086603142578068804f000c0718005003630642818c150d5e044c36f960d0d2630441a7964d004e2d32011c003004612b4604402b958a04740034023800a14b4001802300d2009e08f80068047000c60a80e3000a006c60c811302362d3402f844918221a2c606401186c600c2002c0030022082c0018a45004e0c8c0118c1915b6001460440238022000c0118685042a0d9c5a68007023e004400180230d0a08541b38b4d000e478c09080e2804f000c10c8010804700440138685042a083c001802300e20862011c0030022009c0158a45017e1b845a6803f00462b1201fc0270022083c0158685042a09ec001861d2c2a00fa015c0110056000c10c403f892a303a015c011004e083c001832309aa2d340018c15000e0d8c13480e2804f004400180531831008e27d811b0801004660980038056000c00d80110046085c01f8027189e1754617402b8006006c00880231d7a001c01f835f032a313c25c8c2318621dc410140038022008c2588002804f12c4011c011007e008c0158021004e2b4400d80d28057008c05180a500fe006c39c8007007e28b45ae802b169e4e7c5a4877b03f201ec053407f8046028c00d8739000e029403f8c310036294c01f86ed06260e0c2c6879a80ff00fc37680230146006c39c8007014a0c4c1c1879510021e5c3be807f13022924614802b18364e7c5f5877b03f204fc61385912649029600d8011007e29445ad8c4f193a30ba051c0110146000e623800302e9028e2548007004612b4189827d007e293447e88f916ae30ac47d879b0e4e1bb4054818311f61e6c393873706ba1bb406281150151008e00880a3005e0294077836d0222152c011411182b6311a011c011005e0294077836d0222001c1898023183630746eb8c1e8047004401780a501de0db4110809d0392026401181fa81df05d462440a5805e001c008803f041e311c526802b183e026427881868147001c008803f0c46008456a802715a2006c56b83a10bca0a5a015c21b02850046008802b04190046008802b1836059c0518011035d028e00880a7007e04dc10d802b014a001ca8e92810f3220243ca88010f361c9c39b801101461bb408f81e90a0e06cc0f385c301de0f9460d4167802230aa09bca490023028c09b8a4d007e17940b38a2d005e00842818217002216520b3c5e50422122209bc0a3007e086c00885d4814700ac05180a58036)))) (q (q (ReplayFast.packedGroup 6 0x54c48dc408789ee1d6a02dc27f04f201c4003808f00b6001418183e7121a463c18f85c903be017c3568f9a80b7001418184491e5e016c0028f2f09ee021c74e8eb3085e3b6a054c0051f05028e002805b1e5d023e002803b1d1e23743ad8f2f1e8602ec193836f003613dc0544071a2e2001c04780b302ae09fc13c80a300e21cf41514071a53a089403840a3800a00ec7478dc911ba1d6c7978f4301760c9c1b7801b014502ee050875b1b9209c43b2875f07ce1ec438987731c565152047d171000e023c059c8f703be07f2047c15704fe09e4047801b0152077c0028acc815300ec052cdc90eb6028e1e883e7089e515421a8a92811f001404781df1599023e1b79205006a24fc27280528117038c54b934b1b110106b26808300421124020821b058a2c4c583868b1615022609c8a3500862e3a022c00507ca057c0228f9e80ff0014818407780060084041877500ee10944c18b0e80ef0084558934b15750106010808301ae03b48ce879900822c4c2f78b0e803300143598267003611241d680191d123c84796807711360084041934b03550066002805b003201dc75b8e9d01ce069c0534077800a00640af85cf01c6371c053804306c22a62004c021010603145588abf00122ae2037c00509ee3ae202dc021010603145588abb0ee22ada029c00520a500ae015829c8093146400d8514808b011401bc1f70271004e1d88282800b004c0038037000a45e201bc007002600dc006827f009101369eb83f91155012600280490c0202ec08484bf01b100de00393b9002600dc00282bd21e900de0098007000a0124214801300924ee4132800728561d243b9874f0e261d1c20580370ad2001415e8e2b21c20f9c11c4035803619ac9104013800e016c129825f000a0124026801304fe00d2009c04d000e016c12f8253000a01240098035a23605f48368edf04dd004e003825f009a00d4129827900de014c009958708e6495c0ea80491d5e01dc064907a80df001c0ea8035000a05c40b5809d00fe0224037855d015e062400d81ef06dd02261e8814880ff0754024807f07d63abc1f280c9002641fc25f8f3480ff01244c3806fab0e004a026c00700b6094c12f80050092013413f806e809b001c02d825f04a60014024804d00df446c0be80c920d9016e00280f4809b0d3c12f8253009a15e4028800500b6495c037807f038a02249bc88bb089e114c161829d0b0210ac2ea8d908113094c0268051000a0c949e5918f0a6a1b0c177407f8f5a097c09282e902021b24708911880df07541b689dd246e50843eb832480b7097c0268005013a016c79b83690a32097c02d8369000a3cdc026809d02e201440a483e700de01ee224891e80df0124272844f1dfe45a4b4e914880b7013404e816b02e20c8c2bc804906de006c02d801124ba223c2a380ae80b7013404e836f003605c40ab857903aa11740249237240e29fc0ff812f2b9a08a41e88eff1f02022c027c2e5018a0f02026c007006b131c002c005006a013c026805b06f6015202dc04d000a00d402793b904a60dec02d404d84fe00d60268005277200d4129841700b7001c02486951dca446c0ac81b8809b001420b8279006a094c00293b903aa11740038049007607743a3874f0e92102c8d387130ee6013416a806f07a2016c03f883107ce01ec7798ebb0b4e3bea03dc26f1c5641d2037c035009a0c7c0ea80052772012401d81dd0e8e469c037827904a6001c02d818a809b00d40ea80052772012401d81dd0e9e1c4c0378253064a191403d83d100fe0f9c026407f84da012478182e120f901ee01a81d500de0c9400293b90c8a09e40018253060601a41b3807f003e1bd403d401fa9a6107c00f848680ff09b407b8049007638dc09c8119009a036a037c0050b1201bc01a831d2a4a0014024807f044a138c883852b0aa2247203fc03503aa0014037831d04f201ec1f3806880f70c9c1b483670a364344272909922d6597c7c0406f800a01bc20b8049006a0c7411291070a92077c94e807b089221e42988afe80f70e940024071889214c443c406f806a0c740ef8157000a4ee4024806f06d20d9c78680638a36018a037c2a3000901a615894310565018e272834080b70b5400293b9064e0aa4155805b1f0a45b4b2f909a80b709b4024805b00c6597c19c91f520b5018e0248e9b23ea3cd202fc36f26fa139202dc08723ea41fa026c10b1d8d00d60038005082e00d200ac0151be1011600d84528083191c1c440198dde3b9200ac70108b217bc6cb400fa772196a002c00f03aa094c12f80190082041429e800503be5abcaca84bf00250016020837b002a003c08282f10a7a006412f825303aa00142ac857704ee004cac389e70aba56442cc4041800a001c34a96a48033003c12f80528027012489e8eed019241c2007c00500aa0414024800f001a001c009804506e21d3c00c825703b2010413d82c71e9643dc2168ee90261006600281050092003c00682650aee15cc0e5400f801e0014026800f00320414024826527ae0ad432d83f9105a244a00cc00f000a0064026c257000e004c022800d02fe01248bf874f00820b1c76e906721ee3ba40989429097e055c7e6806280831c4c77283e120da3ee4865401980920994127800f020a001400c854f001a53f4a0f8577039d00660078105104e) (q (ReplayFast.packedGroup 6 0xdac900836f028e2464174833d03b6355a005c3e7000a004c13f8007069e002400582650482000c01085791d1e43a400f802b15f22cfc188932d046100ae0028edd204a40741439020804300141a7816121d2007e01080d7167a2d043018b10801700140ab817b06d615e474790e90016138402f40138012001c132852d00260fe457d93d7124a46541b38129000a007a009c00500120d3c13f827904ca000c224801321d2009414f82912aba0bdc0a8802c804b0014814401f82c2020c00290e9012a2d042f2802480271124b3085831f220dac11287d5273e004c05e836f125e59c200cc005031d005e0028edd203a0c3c80d400b8a3600147598f29209e508c81f400984ba002c00f8009000e001434195cd0055002e0048453000a00d40048017068e01f409c801f0032001c18182230dea4de475a84e1007200f42f28eb720aa40bc1af8b0314ee094c0b180450936002c2f7844b0e09002e002800b1e4d00f603e80ab150234443de8d4a8073001481892c92b9a495478840358012007c00c8017000e4d94002801b00fa41648188b35006e0d7c0a9401f8072005c00f801926f2495c0e9805b218600d200fc01904a60c9400b800906ce062a00cc0090d7a005e00c8017000e00f400c801f01c2005c0048816803f006400b8009000e007c01ec02b000a40c434183e320ae0f94671402b800a40c416683e50245007e18181411e72006c001808906ba560200cc01702520024003802b0086012418f80190de2007a00cc36f04f200f449f896309ca0062024c0070056010c00486f5003d010e003801700560d3c1818003000a03dc06a829300920e04a2780431f39012600287970f321de440482cf04865352021c00507ca3a7200fc005128e007c06a402b8012156c00bc0050056010c00b868280870c8c18180090272001c015804304fa1b1c001808900fe1b441ae8a7712d625bc68a84fb09e5010e00d800513aa40c201dc9db1a2900ae0048149000a00ac341802b063a0024003803b008603541b480688087035401ec51b0ed6006201dc02b063a002400384e3044a0014902894701aa23042a891068057016c01580398012114a015c0050012006c271813320b200dc804402386de19ec2734019800a3acc1f2904e80230014825902d20b1002612e80090022018413f800704f623dc87781fc8023001400c83f90046004422788811e4e1272008c02b04a6008c00c83f900120f4411186f508924de475a813d002228cc7354011800e00147938011023a020a015c00504a6008c00c8009000e0c94015801b00b61fdc01c9257076601fc79380eb01c500e6192805b0fa6088c01c9337024d00e61bb89488057108c2274023800a0064004802f09e2113c44084c5008500661f3801904a6002401d8039089e10d401e802300a215e43fb925d025638442a380f3020200ac0e39257015e03849f2402b800a2774a34829908323acc7fc90511e52411c7fb822d0411008e01c8009003200ec01596472bf20814a3194d31312008a015c00700920384015404986da00ae0028acd135e00ac46e40398012006401d82230892150401c403b864a41ac8c7832520d6088c2248039806a01443a54035800a075c07f8acc80330024003809d00760f9c002809d005e055c56689af01490046002954d00763a747c48f9f1f3a3c1c7c984690161002600480cf001204a401c8009020a0bc401a801102d605c418e910703be4cbc2a88559240e0cfc07d8019016d00e60048129000a0c8c01a83f9075e004418185590006099c7df803911020eec22480439e4e0f0201cc0050006106c79380e3151a010c6b94035800a004400480510af240c401a8129025a05ac0b881030072006c02b403980a20dec0c6963b0a3100d6004805106f6004400386a9000a40c41818a3d031a1564001963b1e5e428c13384e5035a05b49a58449022e029a008c0090252004400480350072012400284cb1e9900e63f68343038100d6002832300220fe401a818f0036113c1dd83c08023002409480090af200d400d822702d600e400880578312223a01cc253006a0024028857907ce00e400d8227025a1aac00280091d1e00d400d86850382067c21a82291f0241448169046807304bc0cd9251039900d6004812906de00240b8831d006a041466581df06760bc42a887ed240e105c1fc8343021900d6191836f001209e41a7893f00c600d428b811300321fb4002818107f2063c0f2844f09ca038c05383bb190611f201ac00500725534004825307a2112401a80df1e4e015c7448f2b1e3a14ec7914035800a044c0038303006a48840c080b90db63c9c02b80e32a5e029a031c00906de09e449f817102ae0f9c031805100f501be3a6891080b700142b54009800a00242b540198686113a004c007001223dc00c827b000a0f9c2948acc80330014004855904ce000c0039031024623dc747807106060f9c486801900ee463c322831f03be02ca004c071000e09fc13c805b010e0014051834f1d1e0f9c047806f0c8a0c7ca6981df03e6002405480b3800a3ae4002815f1f320a1c7ca40a3800a3cba037c08f09c20c0c34e851b06d21a6455281bf00de001404186ad0b9d021e29884490a66021c18f94d3011e107ca6c8878810f14cc224853100360dbc18183250146021c5508a052a4e) (ReplayFast.packedGroup 6 0x14ae6800900aa002c0008e5f04aa0014a5180090026001c00793b900f2006457c814f009651f415682b700ce0194100800d04fe0d9c037804501ba20fc29983d900a600840d48010802b150c148955f01ba168417b8081162100160098003001600240008007001a005c4c380431dd2001400e8af9068a0f1c1e68443087601cc14f8097002a1fc42ae401d8002003400980090dea055411d8709029a16ccb228b8b0abe10ec13c80b4802f003403c82610032013403580171b561f7457c83c70876234414f4015802a4f3c2ae40178dea0ee200ac01b0061002e0048001002e007400b8001002a002c00384c5003e038479c807e803f005c004809f000600540058001001a0d3c00f865b072a166c270804e803f09e41a780170016002404f84c50006005400087a90b36095c027960309c2008a00bc0092bfe002a00ac00b0012000400a86f5044a08ec09d8133009a0984021401580160024aff800b000e002400081331dd2010c228843b03d6002c0048133130e053402181ed0b66001426292010e12003413c85d90f760054174400b804e0004003801f003600bc79c807f002e024c046801f005e089400d802700f20004004836f033a00a412488370015007e0138001002e0984003800d0012023400182550076009402484931e721b441988677007e011c00f403f91560c4c7b984808077005c000800d02de05a401f8025802e009c00086c7000609840048024804f000400b8009007601048f680268083002400b80790002098400c8255000e015c02c403b8002005c04e816902de024c13095cd0796013200bc00700a2005c9dc803b0086000400492010082027412b93b900863ba441693991ee60166253885c80770004004801d002e000412b91890012001c01d884f00af3dcc0d1403b80a20274000801704fa000c09c859b069e423c01d401780a200240008017130e38dc2bc899b04c9005e0288001001a055c00480570036153c00b40578002000c004800700a2027402b8049008a0cc202bc0010012000c3638025869e01140124051801205ea027c1390bea423c9378d1480931b1c88d80330c9a0092020c225232a238200bd5cd002d009609c8d1907de2a2200bd54d04ca4f5ca4b88ab002e00dc016401f80060024000826d006a069c04440179156005a00cc03907be0162009c00108a5002e45581348013075412f80088003002c130800080170064009800b00022a3c00f80c104ae0414012827b03b253f2012c0070032000400585b7151e004c00f802515f2030408285b50b5e0a143fb8276803f004c00580548033002c00980012402015406081050b6a095c00c810f25a61efa00cc00b018200049dc801583be013a009c00b002a009400085b7002609fc9dc8a8f003204a200ac0070006000412b801304fe4ee4547817f069e002c0ab836b002a007c00d83690082041c027404182ae16dc9dc859b07a2043c158934d04ea217421480d905ee17d4a0383ed12c213fc0bb401f80024ee4005825724020dac2da85af04f20dbc1a68703009d00561e88145007a026c391801e802700049dc805a8017097c000c001151e004a000c0570082000c5478009001622640008049019a032c0038af902ba1e34028805d1176005202ec2230892070a028c24d01220992024c0570082000c547800900162264000828504ce012445d81e5000e557c1488a0b0bea47fc3b691e70fbe1c9c40184d32326182c30481650c9a01fc3448b4480932a3c000828504ce015c02080030012002c44c84491976001caaf829101ca0a7c8ff95c523ce0ff4401826b081e34ea020ca8f001202b4020809f0002001c00580571132000c547844f002a0eec486917880832a3c00480ad0016015c44c80010892014405f8265000601b4280804900810146547800900ae00041428cbb04ce000c8ba8051008a022a02bca8f000e002c07b80010012015c03c83f3015a2be4aaf82910006095406b91930bea1c848f3828d04ce017419983ff029501760cc847b1fc5015e5478007001603dc00482650006090402b955f0522035c147876d0e4e03b4063829e80af2a3c000800b0252030c1364005800a0b22028c0050479013e0028f4c809b00144724049800a0582022c00521d1010e002948a807b001480d4039800a409201ac0051e3d00ce0029018805b0014813402b800a3ffa010c0051e49007e0028ff0802300147ca400b803e00040048493001659842b3809907a2099402683f9075e000caa684930d66099c7df807f0042001434286a91e5e02140084021800a43a4480401f80020024b30870b000d002e00480248003002432d827f000200240568255013248347b9918f003603a41f9800b0033074400c829e801709541ff836f07160bec36482e88003002c1b480090036196c0008025241a24948c74001800a0024005865b000e0da4000827904fe006c342834f02ae05ec132801f00420fe438c843b1e4e038c0538a55062648b4967402182f615e41f396cf0cb6001c00d85890c02013c54e401f800a0f4476e90271ffe3c7c11785c100660284adb901b07ce01442bc901d06f640841c6805d201a03f422b400b8016004e004865a8017004c003834f0012000c005800504ca0904874801f004a0c44a4f400b8012002c13283f927ae01d400986f702f6))) (q (ReplayFast.packedGroup 2 0x240aa8a0d005a00dc0078011941200ca007c0010012004c005800302aa283409c801b00fa003401685e1001e177401b827f04f200d4002802a801f003c01e4005814202c438f87a1034a1d7429f836e8007000c0058009000200149dc8007001e004471b8265133615e4157854307ca005401c40118002) (q (ReplayFast.packedGroup 1 0x400181390026006c03e8009001a002c0078a91005a17842ee803704fe09e401a802b000a00f49dc80451aa1003e0008007001a004c00d80030016) (ReplayFast.packedGroup 0 0x16002400080130036000c003800d001e2a4401680370022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35046 : (runProg 6 (evenMask 217) (s35046,get4 s35046 0) p35046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h58 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7191 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R Z5450 u87 87),Z1886,Z1886⟩,⟨Z2860,(R Z6176 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z159,Z4070,Z7411,Z159⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4859 u72 72) u102 102),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u44 Z2198 44),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3166 127),(R (R Z6707 u58 58) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4358 u87 87) u120 120),Z7694,(R u65 Z434 65)⟩,⟨Z1393,Z5001,Z1393,Z1393⟩,⟨Z2364,(R Z5675 u102 102),Z2364,Z2364⟩,⟨Z3321,Z6881,Z3321,Z3321⟩⟩,⟨⟨Z618,(R Z4532 u96 96),Z618,Z618⟩,⟨(R Z1627 u24 24),Z5128,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),(R Z5810 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3582,(R (R Z7033 u58 58) u122 122),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7232 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R Z4745 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R (R Z5470 u87 87) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2958 113),Z6298,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,Z7584,(R u1 Z200 1)⟩,⟨Z1254,(R Z4894 u72 72),Z1254,Z1254⟩,⟨(R u44 Z2250 44),(R Z5560 u90 90),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3224 u122 122),Z6738,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z486,(R Z4398 u90 90),Z7737,Z486⟩,⟨Z1430,(R Z5021 u102 102),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5720 u96 96) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R Z6906 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z4584,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,Z5151,Z1735,Z1735⟩,⟨Z2664,Z5871,Z2664,Z2664⟩,⟨Z3632,(R (R (R Z7052 u58 58) u82 82) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R Z7262 u82 82),(R u1 Z43 1)⟩,⟨Z917,(R (R Z4800 u72 72) u87 87),Z917,Z917⟩,⟨(R u104 Z2009 104),(R (R Z5500 u87 87) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),(R (R Z6445 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,(R Z4154 u102 102),(R (R Z7632 u58 58) u122 122),Z249⟩,⟨Z1293,(R (R Z4952 u87 87) u90 90),Z1293,Z1293⟩,⟨Z2317,(R Z5589 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3248 127),Z6784,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4430,Z7774,(R u15 Z531 15)⟩,⟨Z1491,(R Z5054 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2516 49),(R Z5749 u96 96),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3464,Z6973,Z3464,Z3464⟩⟩,⟨⟨Z707,(R (R Z4612 u102 102) u120 120),Z707,Z707⟩,⟨Z1799,(R Z5180 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R (R Z6026 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3675,Z7114,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),Z7332,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4820 u72 72) u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5519 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,Z6586,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4314 u87 87) u90 90),(R (R Z7659 u58 58) u122 122),(R u79 Z344 79)⟩,⟨Z1356,(R (R Z4970 u90 90) u102 102),Z1356,Z1356⟩,⟨Z2348,Z5648,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z6835,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4498,Z7840,(R u44 Z581 44)⟩,⟨Z1516,(R Z5103 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z5780 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,Z6997,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z726 15),(R Z4682 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1833 44),(R (R Z5427 u87 87) u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2764,(R (R Z6099 u58 58) u122 122),Z2764,Z2764⟩,⟨Z3763,Z7161,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7200 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R Z4726 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R (R Z5454 u87 87) u96 96),Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6194 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4080 u96 96),Z7430,(R Z165 u20 20)⟩,⟨Z1142,(R Z4866 u72 72),Z1142,Z1142⟩,⟨Z2235,(R Z5545 u90 90),Z2235,Z2235⟩,⟨Z3197,(R Z6714 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),(R Z4366 u87 87),(R (R Z7704 u58 58) u122 122),(R u65 Z446 65)⟩,⟨Z1398,(R Z5006 u96 96),Z1398,Z1398⟩,⟨Z2368,(R Z5679 u102 102),Z2368,Z2368⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z630 15),(R Z4540 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),(R Z5135 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R (R Z5814 u102 102) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3594,(R Z7037 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R (R Z7237 u58 58) u82 82) u122 122),(R u65 Z30 65)⟩,⟨Z811,(R Z4749 u72 72),Z811,Z811⟩,⟨Z1941,(R (R Z5476 u87 87) u102 102),Z1941,Z1941⟩,⟨(R u63 Z3025 63),Z6318,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4116,Z7588,(R u1 Z213 1)⟩,⟨Z1273,(R Z4906 u87 87),Z1273,Z1273⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5573 u90 90),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3228 u122 122),(R Z6752 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4406 u90 90),Z7744,(R (R Z508 u90 90) u106 106)⟩,⟨Z1452,(R (R Z5026 u102 102) u120 120),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5724 u96 96) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R Z6913 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z689,(R Z4589 u102 102),Z689,Z689⟩,⟨(R Z1761 u102 102),Z5155,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2673 u20 20),Z5954,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3641,Z7069,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u72 72),(R Z7270 u82 82),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4804 u72 72) u87 87) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2061 104),(R Z5505 u87 87),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3080,Z6451,Z3080,Z3080⟩⟩,⟨⟨(R Z272 u22 22),Z4160,Z7641,(R Z272 u22 22)⟩,⟨Z1300,(R (R Z4957 u87 87) u102 102),Z1300,Z1300⟩,⟨Z2327,(R (R Z5605 u96 96) u120 120),Z2327,Z2327⟩,⟨(R u127 Z3253 127),Z6807,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4450,(R (R Z7793 u58 58) u122 122),(R u79 Z545 79)⟩,⟨Z1496,(R Z5089 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z5755 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,Z6980,Z3489,Z3489⟩⟩,⟨⟨Z712,(R Z4620 u102 102),Z712,Z712⟩,⟨Z1813,Z5188,Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6042,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,Z7129,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u72 72),Z7344,(R u65 Z117 65)⟩,⟨Z1037,(R (R Z4824 u72 72) u90 90),Z1037,Z1037⟩,⟨(R u44 (R u42 Z2138 42) 44),(R (R Z5523 u90 90) u102 102),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u63 Z3128 63),Z6614,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4328 u87 87) u96 96),Z7674,(R Z375 u40 40)⟩,⟨Z1363,(R Z4975 u90 90),Z1363,Z1363⟩,⟨Z2352,(R (R Z5654 u96 96) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3271 63),Z6844,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z593,Z4510,(R (R Z7850 u58 58) u122 122),Z593⟩,⟨(R u86 Z1535 86),(R Z5107 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2545 49),Z5784,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,Z7001,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),Z4692,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1847,(R (R Z5432 u87 87) u96 96),Z1847,Z1847⟩,⟨(R Z2778 u22 22),Z6118,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3769,Z7170,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7217 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R Z4736 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R (R Z5459 u87 87) u96 96),Z1913,Z1913⟩,⟨(R u49 Z2926 49),(R Z6210 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4087 u102 102),Z7444,(R u84 Z177 84)⟩,⟨Z1155,(R (R Z4871 u72 72) u102 102),Z1155,Z1155⟩,⟨(R Z2240 u108 108),(R Z5550 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,Z6722,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4378 u90 90) u96 96),Z7721,(R u65 Z452 65)⟩,⟨Z1406,(R Z5010 u96 96),Z1406,Z1406⟩,⟨Z2390,(R (R Z5708 u96 96) u102 102),Z2390,Z2390⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z645 79),(R Z4550 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5139 u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5857 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7042 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R (R Z7247 u58 58) u82 82) u122 122),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4756 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1945 u40 40),(R (R Z5480 u87 87) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z3045 127),(R (R Z6347 u58 58) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4134 u90 90),Z7599,(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z4910 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R (R Z5578 u90 90) u120 120),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3234 63),(R Z6756 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R Z4414 u90 90),Z7757,Z512⟩,⟨Z1465,Z5043,Z1465,Z1465⟩,⟨(R u104 Z2494 104),(R Z5741 u96 96),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3451,Z6920,Z3451,Z3451⟩⟩,⟨⟨Z693,(R Z4600 u102 102),Z693,Z693⟩,⟨Z1786,(R Z5160 u102 102),Z1786,Z1786⟩,⟨Z2687,Z5978,Z2687,Z2687⟩,⟨Z3649,Z7098,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4006 u72 72) u96 96),(R Z7288 u82 82),(R u65 Z70 65)⟩,⟨(R Z969 u87 87),(R (R Z4811 u72 72) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5509 u90 90),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3106,Z6527,Z3106,Z3106⟩⟩,⟨⟨Z300,Z4174,Z7646,Z300⟩,⟨(R Z1311 u58 58),(R Z4962 u87 87),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2331,Z5611,Z2331,Z2331⟩,⟨(R u127 Z3258 127),(R (R Z6817 u58 58) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4470 u96 96),Z7806,(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5093 u87 87) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z5759 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z6984,Z3496,Z3496⟩⟩,⟨⟨Z716,(R Z4640 u120 120),Z716,Z716⟩,⟨Z1818,(R (R Z5418 u87 87) u90 90),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6066,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,Z7135,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u72 72),(R (R Z7361 u58 58) u122 122),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z4836 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2145 42),(R Z5530 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3151 127),(R (R Z6670 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4340 u87 87),(R (R Z7684 u58 58) u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R Z4980 u96 96),Z1371,Z1371⟩,⟨Z2356,(R Z5662 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3291 127),Z6854,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z603,(R Z4516 u96 96),Z603,Z603⟩,⟨Z1553,(R Z5113 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2568 113),Z5788,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3553,Z7010,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z739 15),(R Z4700 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1856 104),(R (R Z5440 u87 87) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z6134,Z2806,Z2806⟩,⟨Z3794,(R Z7176 u82 82),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7227 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z4740 u72 72) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),(R (R Z5463 u87 87) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z6231 u58 58) u82 82) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4100,(R (R Z7485 u58 58) u122 122),(R u84 Z187 84)⟩,⟨Z1239,(R (R Z4875 u72 72) u102 102),Z1239,Z1239⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z5555 u90 90) u102 102),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3213,Z6729,Z3213,Z3213⟩⟩,⟨⟨Z471,(R (R Z4386 u90 90) u102 102),(R (R Z7729 u58 58) u122 122),Z471⟩,⟨(R Z1418 u20 20),Z5017,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5715 u96 96),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3373,Z6899,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),Z4576,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z5862,Z2645,Z2645⟩,⟨Z3617,(R Z7047 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u102 102),(R Z7254 u82 82),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4760 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),(R Z5495 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),Z6418,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u96 96),(R (R Z7622 u58 58) u122 122),(R u65 Z238 65)⟩,⟨Z1287,Z4917,Z1287,Z1287⟩,⟨(R u44 Z2262 44),(R Z5583 u90 90),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3241 63),(R (R (R Z6763 u58 58) u82 82) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4418 u90 90),(R (R Z7765 u58 58) u122 122),(R u15 Z519 15)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R Z5745 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z6961,Z3458,Z3458⟩⟩,⟨⟨Z697,(R Z4608 u102 102),Z697,Z697⟩,⟨Z1791,(R Z5164 u102 102),Z1791,Z1791⟩,⟨(R Z2694 u120 120),Z6006,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3665,Z7104,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4014 u72 72) u102 102),(R (R (R Z7292 u58 58) u82 82) u122 122),(R u1 Z90 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,(R Z5515 u90 90),Z2099,Z2099⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6566 u58 58) u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4182,(R (R Z7651 u58 58) u122 122),(R u15 Z309 15)⟩,⟨Z1349,(R Z4966 u90 90),Z1349,Z1349⟩,⟨Z2343,(R Z5617 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z6825,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z573,(R Z4480 u102 102),Z7815,Z573⟩,⟨Z1507,(R (R Z5099 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z5776 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z6991 u58 58) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z720,Z4674,Z720,Z720⟩,⟨(R u44 Z1826 44),(R (R (R Z5422 u87 87) u90 90) u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2750,Z6086,Z2750,Z2750⟩,⟨Z3758,Z7150,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4052,Z7393,Z141⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2154 42),(R (R Z5534 u90 90) u96 96),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3162 127),(R (R Z6698 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4353 u87 87),Z7688,(R u1 Z415 1)⟩,⟨Z1388,Z4989,Z1388,Z1388⟩,⟨(R u42 Z2360 42),Z5670,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4520 u96 96) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5118 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z5805 u102 102),Z2594,Z2594⟩,⟨Z3566,Z7025,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u108 108),(R Z5444 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),Z6162,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3811,(R Z7184 u82 82),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7192 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R (R Z5451 u87 87) u120 120),Z1892,Z1892⟩,⟨(R Z2880 u40 40),(R Z6182 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z162 u20 20),Z4072,Z7412,(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4862 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2229,(R (R Z5540 u90 90) u96 96),Z2229,Z2229⟩,⟨Z3175,(R (R Z6710 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R Z4361 u87 87),Z7695,(R u65 Z437 65)⟩,⟨Z1394,(R Z5002 u96 96),Z1394,Z1394⟩,⟨(R u42 Z2365 42),(R Z5676 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3325,(R (R Z6882 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z619 15),(R Z4534 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1628 u24 24),(R Z5129 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,Z7034,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7234 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z4746 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R Z5472 u87 87),Z1932,Z1932⟩,⟨Z3018,Z6302,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z201 1),(R Z4110 u120 120),Z7585,(R u1 Z201 1)⟩,⟨Z1259,(R Z4897 u72 72),Z1259,Z1259⟩,⟨(R u44 Z2251 44),(R (R Z5563 u90 90) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3225 u122 122),Z6742,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z496,(R Z4400 u90 90),Z7739,Z496⟩,⟨(R u84 Z1440 84),(R Z5023 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,(R Z6907 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z669,Z4585,Z669,Z669⟩,⟨Z1754,Z5152,Z1754,Z1754⟩,⟨(R Z2670 u20 20),(R Z5872 u120 120),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3633,Z7057,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u72 72),(R Z7263 u82 82),(R u1 Z44 1)⟩,⟨Z934,(R (R Z4801 u72 72) u87 87),Z934,Z934⟩,⟨(R u104 Z2010 104),(R Z5502 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3068,(R (R Z6446 u58 58) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z258,(R Z4155 u102 102),Z7633,Z258⟩,⟨Z1294,(R Z4954 u87 87),Z1294,Z1294⟩,⟨Z2318,(R Z5598 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3249 127),Z6790,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4434 u102 102),(R (R Z7775 u58 58) u122 122),(R u79 Z539 79)⟩,⟨Z1492,(R Z5055 u120 120),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6974,Z3465,Z3465⟩⟩,⟨⟨Z708,(R Z4614 u102 102),Z708,Z708⟩,⟨Z1808,Z5181,Z1808,Z1808⟩,⟨(R u49 Z2713 49),(R (R Z6027 u58 58) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3677,(R (R Z7117 u58 58) u122 122),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4028 u72 72),Z7333,(R u1 Z104 1)⟩,⟨(R u84 Z1016 84),(R (R Z4821 u72 72) u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2134 u106 106),(R Z5520 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3125 63),Z6590,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4318 u87 87),Z7663,(R (R Z349 u72 72) u87 87)⟩,⟨Z1357,(R Z4971 u90 90),Z1357,Z1357⟩,⟨(R u42 Z2349 42),(R Z5650 u120 120),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3268 63),Z6836,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4500,(R (R Z7841 u58 58) u122 122),(R u44 Z583 44)⟩,⟨Z1519,(R (R Z5104 u90 90) u96 96),Z1519,Z1519⟩,⟨Z2541,Z5781,Z2541,Z2541⟩,⟨Z3522,Z6998,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z728 15),(R Z4684 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1834,Z1834⟩,⟨Z2765,(R Z6102 u82 82),Z2765,Z2765⟩,⟨Z3764,(R (R Z7162 u58 58) u122 122),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R (R (R Z7201 u58 58) u82 82) u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4730,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6196 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z167 u20 20),Z4084,Z7431,(R Z167 u20 20)⟩,⟨(R Z1151 u24 24),(R Z4867 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),(R Z5546 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3198 u58 58),Z6719,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4370 u90 90),Z7706,(R u65 Z447 65)⟩,⟨Z1400,(R Z5007 u96 96),Z1400,Z1400⟩,⟨Z2377,Z5703,Z2377,Z2377⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4542 u96 96) u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z5815 u102 102) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,(R Z7038 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7238 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4750 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,(R (R Z5477 u87 87) u102 102),Z1942,Z1942⟩,⟨(R u63 Z3030 63),Z6326,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4118,Z7591,(R u65 Z221 65)⟩,⟨Z1274,(R Z4907 u90 90),Z1274,Z1274⟩,⟨(R u44 (R u42 Z2255 42) 44),(R (R Z5574 u90 90) u120 120),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3229 u122 122),(R Z6753 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4407 u90 90),Z7746,(R (R Z509 u90 90) u106 106)⟩,⟨Z1455,(R Z5027 u102 102),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5730 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3403,(R Z6914 u82 82),Z3403,Z3403⟩⟩,⟨⟨Z690,(R Z4590 u102 102),Z690,Z690⟩,⟨(R Z1762 u106 106),Z5156,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z5958,Z2681,Z2681⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3994 u72 72) u90 90),(R (R (R Z7271 u58 58) u82 82) u122 122),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R Z4808 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5506 u87 87) u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u44 Z3088 44),Z6482,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u86 Z281 86),Z4168,(R (R Z7642 u58 58) u122 122),(R u86 Z281 86)⟩,⟨Z1302,(R Z4958 u87 87),Z1302,Z1302⟩,⟨Z2328,(R Z5606 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3254 127),Z6810,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4458 u120 120),Z7794,(R u79 Z550 79)⟩,⟨Z1497,(R Z5090 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z5756 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R (R Z6981 u58 58) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z713,Z4628,Z713,Z713⟩,⟨Z1814,Z5189,Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6050,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,Z7131,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u72 72),Z7347,(R u65 Z118 65)⟩,⟨Z1038,(R (R Z4825 u72 72) u90 90),Z1038,Z1038⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5526 u90 90),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u63 Z3136 63),Z6618,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4330 u87 87),(R (R Z7677 u58 58) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R (R Z4976 u90 90) u120 120),Z1364,Z1364⟩,⟨(R u42 Z2353 42),(R Z5659 u96 96),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3272 63),Z6846,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z594,(R Z4513 u96 96),(R (R Z7851 u58 58) u122 122),Z594⟩,⟨Z1536,(R Z5109 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z5785,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,Z7006,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),Z4694,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R (R Z5434 u87 87) u102 102),Z1848,Z1848⟩,⟨(R u86 Z2788 86),Z6119,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3773,(R (R Z7171 u58 58) u122 122),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7218 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z4737 u72 72) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R (R Z5460 u87 87) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2927 49),(R Z6222 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4088 u102 102),Z7450,(R u84 Z181 84)⟩,⟨Z1235,(R (R Z4872 u72 72) u102 102),Z1235,Z1235⟩,⟨Z2241,(R (R Z5551 u90 90) u102 102),Z2241,Z2241⟩,⟨(R Z3202 u58 58),Z6723,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z459,(R (R Z4380 u90 90) u96 96),(R (R Z7722 u58 58) u122 122),Z459⟩,⟨Z1407,(R Z5011 u96 96),Z1407,Z1407⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5711 u96 96),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),(R Z4552 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5140 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z5858,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7043 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3895 u72 72),(R Z7248 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4757 u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),(R Z5482 u87 87),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3049 127),Z6407,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4138,(R (R Z7604 u58 58) u122 122),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),Z4911,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2259 44),(R Z5579 u90 90),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3235 63),(R Z6760 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4415 u90 90),(R (R Z7758 u58 58) u122 122),(R u15 Z513 15)⟩,⟨Z1467,(R Z5044 u120 120),Z1467,Z1467⟩,⟨(R u104 Z2495 104),(R Z5742 u96 96),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3452,Z6921,Z3452,Z3452⟩⟩,⟨⟨Z694,(R Z4602 u102 102),Z694,Z694⟩,⟨Z1787,(R Z5161 u102 102),Z1787,Z1787⟩,⟨(R u84 Z2688 84),Z5990,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3651,Z7099,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4008 u72 72) u96 96),(R (R (R Z7289 u58 58) u82 82) u122 122),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4812 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5510 u90 90) u96 96),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3115,(R (R Z6530 u58 58) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z302 15),Z4176,Z7648,(R u15 Z302 15)⟩,⟨(R Z1314 u58 58),(R (R Z4963 u87 87) u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2339,(R Z5614 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6819,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4472 u96 96),(R (R Z7807 u58 58) u122 122),(R u79 Z557 79)⟩,⟨Z1503,(R Z5094 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z5760 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨(R u44 Z1820 44),(R (R Z5419 u87 87) u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2743 113),Z6069,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,(R (R Z7136 u58 58) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u72 72),Z7368,(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5531 u90 90),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u127 Z3152 127),(R (R Z6671 u58 58) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4348 u87 87),Z7685,Z406⟩,⟨Z1381,Z4981,Z1381,Z1381⟩,⟨Z2357,(R Z5663 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3293 127),(R (R Z6855 u58 58) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z605,(R (R Z4517 u96 96) u102 102),Z605,Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5114 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z5793 u102 102) u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3555,Z7012,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z741 15),Z4702,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1857 104),(R Z5441 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),Z6138,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3799,(R Z7177 u82 82),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7228 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4741 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5464 u87 87) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6251,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4102,(R (R Z7487 u58 58) u122 122),(R Z189 u72 72)⟩,⟨Z1242,(R Z4878 u72 72),Z1242,Z1242⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3217,(R (R Z6730 u58 58) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4387 u90 90) u102 102),(R (R Z7731 u58 58) u122 122),(R u42 Z472 42)⟩,⟨(R Z1420 u20 20),(R Z5018 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5716 u96 96),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3375,(R (R Z6900 u58 58) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R Z4578 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5146 u96 96),Z1712,Z1712⟩,⟨Z2647,Z5865,Z2647,Z2647⟩,⟨Z3618,(R Z7049 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3943,(R Z7255 u82 82),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4764 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2004 104),(R (R Z5496 u87 87) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),Z6426,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4148 u96 96),Z7627,(R u65 Z239 65)⟩,⟨Z1289,(R Z4918 u120 120),Z1289,Z1289⟩,⟨Z2295,(R (R Z5584 u90 90) u120 120),Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R (R Z6778 u58 58) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4419 u90 90),Z7766,(R u15 Z524 15)⟩,⟨Z1479,(R Z5051 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2512 49),(R Z5746 u96 96),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3460,(R (R Z6970 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z702,(R (R Z4609 u102 102) u120 120),Z702,Z702⟩,⟨Z1796,Z5166,Z1796,Z1796⟩,⟨Z2700,Z6014,Z2700,Z2700⟩,⟨Z3668,Z7105,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4016 u72 72) u102 102),(R (R Z7306 u58 58) u122 122),(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),(R (R Z4816 u72 72) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2128,(R Z5516 u90 90),Z2128,Z2128⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6567 u58 58) u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4184,Z7656,(R u15 Z317 15)⟩,⟨Z1350,(R Z4967 u90 90),Z1350,Z1350⟩,⟨Z2344,(R Z5619 u102 102),Z2344,Z2344⟩,⟨Z3264,Z6827,Z3264,Z3264⟩⟩,⟨⟨(R u44 Z574 44),Z4482,(R (R Z7816 u58 58) u122 122),(R u44 Z574 44)⟩,⟨Z1510,(R Z5100 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z5777,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z6992,Z3506,Z3506⟩⟩,⟨⟨Z721,Z4676,Z721,Z721⟩,⟨(R u44 Z1827 44),(R (R Z5423 u87 87) u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2753,Z6090,Z2753,Z2753⟩,⟨Z3759,(R (R Z7151 u58 58) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z146,(R Z4062 u87 87),(R (R Z7394 u58 58) u122 122),Z146⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4855 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2189,(R (R Z5536 u90 90) u96 96),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z6699 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4354 u87 87),Z7689,(R u1 Z423 1)⟩,⟨Z1389,(R Z4991 u96 96),Z1389,Z1389⟩,⟨(R u42 Z2361 42),Z5671,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3318,(R (R Z6873 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z615 u108 108),(R Z4522 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5125,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R Z5806 u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R (R Z7026 u58 58) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),(R Z4710 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z5445 u87 87) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z6166 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3813,(R Z7186 u82 82),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7193 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4722 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5452 u87 87),Z1893,Z1893⟩,⟨(R Z2881 u24 24),(R Z6186 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z163,Z4074,(R (R Z7422 u58 58) u122 122),Z163⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4863 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2230,(R (R Z5541 u90 90) u96 96),Z2230,Z2230⟩,⟨Z3177,(R (R Z6711 u58 58) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R Z4362 u87 87),(R (R Z7696 u58 58) u122 122),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5003 u96 96) u102 102),Z1395,Z1395⟩,⟨(R u42 Z2366 42),(R (R Z5677 u102 102) u120 120),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3326,(R (R Z6883 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4536 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z5132,Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z5812 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R (R Z7035 u58 58) u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7235 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R Z4747 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1933,(R (R Z5473 u87 87) u102 102),Z1933,Z1933⟩,⟨(R u63 Z3019 63),Z6310,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4112 u120 120),Z7586,(R u1 Z211 1)⟩,⟨Z1260,(R Z4899 u72 72),Z1260,Z1260⟩,⟨(R u44 Z2252 44),(R Z5565 u90 90),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3226 u122 122),Z6744,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4402 u90 90),(R (R Z7740 u58 58) u122 122),(R Z506 u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5024 u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R Z6908 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4587,Z671,Z671⟩,⟨(R (R Z1759 u102 102) u106 106),Z5153,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2671 u20 20),Z5883,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3635,Z7060,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u72 72),(R (R (R Z7264 u58 58) u82 82) u122 122),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z4802 u72 72) u87 87) u96 96),Z935,Z935⟩,⟨(R u104 Z2013 104),(R (R Z5503 u87 87) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3071,(R (R Z6447 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4156 u102 102),Z7635,Z262⟩,⟨Z1296,(R (R Z4955 u87 87) u96 96),Z1296,Z1296⟩,⟨Z2319,(R (R Z5599 u96 96) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z6792 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4436 u102 102),Z7784,(R u79 Z543 79)⟩,⟨Z1494,Z5056,Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,Z6978,Z3467,Z3467⟩⟩,⟨⟨Z709,(R Z4616 u102 102),Z709,Z709⟩,⟨Z1809,Z5183,Z1809,Z1809⟩,⟨(R u49 Z2718 49),Z6030,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3680,Z7125,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4030 u72 72),Z7341,(R u65 Z115 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4822 u72 72) u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2135,(R (R Z5521 u90 90) u96 96),Z2135,Z2135⟩,⟨(R u63 Z3126 63),(R (R Z6598 u58 58) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z354,(R Z4322 u87 87),Z7665,Z354⟩,⟨Z1361,(R Z4973 u90 90),Z1361,Z1361⟩,⟨Z2350,Z5652,Z2350,Z2350⟩,⟨(R u63 Z3269 63),(R (R Z6838 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4502 u120 120),(R (R Z7842 u58 58) u122 122),(R u44 Z585 44)⟩,⟨(R Z1525 u22 22),(R Z5105 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2542 49),Z5782,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,Z6999,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),Z4686,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 Z1838 44),(R (R Z5429 u87 87) u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2767,Z6110,Z2767,Z2767⟩,⟨Z3765,Z7167,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3831,(R Z7215 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),Z4732,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z5456 u87 87) u96 96),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6198 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4085 u102 102),(R (R Z7433 u58 58) u122 122),(R u84 Z175 84)⟩,⟨(R Z1153 u24 24),(R (R Z4868 u72 72) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),(R Z5547 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u58 58),Z6720,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4374 u90 90),Z7710,(R u65 Z449 65)⟩,⟨Z1401,(R Z5008 u96 96),Z1401,Z1401⟩,⟨Z2378,Z5704,Z2378,Z2378⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4544 u96 96) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5137,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5816 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3596,(R Z7040 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7245 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4753 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1943,Z1943⟩,⟨(R u63 Z3031 63),Z6338,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4120,Z7595,(R u65 Z225 65)⟩,⟨Z1277,Z4908,Z1277,Z1277⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z5576 u90 90),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u63 Z3232 63),(R Z6754 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4410 u90 90) u120 120),(R (R Z7747 u58 58) u122 122),(R (R Z510 u90 90) u106 106)⟩,⟨Z1456,(R Z5028 u102 102),Z1456,Z1456⟩,⟨Z2454,(R Z5739 u96 96),Z2454,Z2454⟩,⟨Z3434,(R Z6915 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z691,(R Z4591 u102 102),Z691,Z691⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5157 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),(R Z5962 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3644,(R (R Z7081 u58 58) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3998 u72 72),(R (R (R Z7282 u58 58) u82 82) u122 122),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R Z4809 u72 72) u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z5507 u87 87) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u44 Z3091 44),Z6486,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u86 Z290 86),Z4170,Z7643,(R u86 Z290 86)⟩,⟨Z1305,(R Z4960 u87 87),Z1305,Z1305⟩,⟨Z2329,(R Z5607 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4462,(R (R Z7795 u58 58) u122 122),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5091 u87 87) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R Z5757 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,Z6982,Z3493,Z3493⟩⟩,⟨⟨Z714,Z4630,Z714,Z714⟩,⟨Z1815,(R Z5191 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6054,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,Z7133,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4038 u72 72) u120 120),(R (R Z7352 u58 58) u122 122),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R (R Z4827 u72 72) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5528 u90 90),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3137 63),Z6622,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4334 u87 87) u102 102),Z7682,(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R Z4977 u90 90),Z1366,Z1366⟩,⟨(R u42 Z2354 42),(R (R Z5660 u96 96) u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3273 63),(R (R Z6847 u58 58) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z599,(R Z4514 u96 96),(R (R Z7852 u58 58) u122 122),Z599⟩,⟨(R u86 Z1546 86),(R Z5111 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2548 49),(R Z5786 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7007,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z737 15),Z4696,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1850 104),(R Z5437 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u86 Z2797 86),Z6127,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3774,(R (R Z7172 u58 58) u122 122),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7221 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4738 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6226 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z182,Z4092,(R (R Z7452 u58 58) u122 122),Z182⟩,⟨Z1236,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1236,Z1236⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z5553 u90 90) u102 102),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R Z3203 u58 58),Z6727,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z465,(R Z4382 u90 90),Z7727,Z465⟩,⟨Z1410,(R Z5012 u102 102),Z1410,Z1410⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5713 u96 96),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4556 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5143 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z5859,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7044 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3931 u96 96),(R Z7249 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5486 u87 87),Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6410,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4142,(R (R Z7611 u58 58) u122 122),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z4912 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2260 44),(R (R Z5581 u90 90) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3237 63),(R Z6761 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4416 u90 90),Z7763,(R u15 Z517 15)⟩,⟨Z1470,Z5045,Z1470,Z1470⟩,⟨(R Z2503 u108 108),(R Z5743 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3455,(R (R Z6931 u58 58) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z695,(R Z4604 u102 102),Z695,Z695⟩,⟨Z1788,(R (R Z5162 u102 102) u120 120),Z1788,Z1788⟩,⟨(R u84 Z2689 84),Z5994,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3661,Z7101,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u72 72),(R Z7290 u82 82),Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4813 u72 72) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,(R Z5511 u90 90),Z2083,Z2083⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6531 u58 58) u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4178 u120 120),Z7649,(R u15 Z305 15)⟩,⟨Z1341,(R Z4964 u87 87),Z1341,Z1341⟩,⟨Z2340,Z5615,Z2340,Z2340⟩,⟨(R u127 Z3260 127),Z6820,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z562,Z4474,Z7813,Z562⟩,⟨Z1504,(R Z5097 u87 87),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z5774,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨Z1821,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6070,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3741,(R (R Z7144 u58 58) u122 122),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4046 u72 72),(R (R Z7369 u58 58) u122 122),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z4845 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z5532 u90 90) u96 96),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 Z3153 127),Z6690,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4350 u87 87),(R (R Z7686 u58 58) u122 122),(R u1 Z408 1)⟩,⟨Z1382,(R Z4982 u102 102),Z1382,Z1382⟩,⟨Z2358,Z5666,Z2358,Z2358⟩,⟨(R u127 Z3296 127),Z6861,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z612,(R (R Z4518 u96 96) u102 102),Z612,Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5116 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z5795 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3557,Z7014,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,(R Z5442 u87 87),Z1860,Z1860⟩,⟨(R u63 Z2815 63),Z6146,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3800,(R Z7178 u82 82),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7229 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R Z4742 u72 72) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R Z5468 u87 87),Z1929,Z1929⟩,⟨(R u113 Z2955 113),(R (R Z6290 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,Z4104,Z7567,Z194⟩,⟨Z1245,(R Z4890 u72 72),Z1245,Z1245⟩,⟨(R u44 Z2248 44),(R (R Z5557 u90 90) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3219,(R Z6731 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4388 u90 90) u102 102),(R (R Z7732 u58 58) u122 122),(R u42 Z475 42)⟩,⟨(R u84 Z1428 84),Z5019,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5717 u96 96) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z6901 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R Z4580 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u42 Z1723 42),(R Z5147 u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2652,Z5868,Z2652,Z2652⟩,⟨Z3619,(R Z7050 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R (R (R Z7256 u58 58) u82 82) u122 122),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R Z4767 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2006 104),(R Z5498 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),Z6438,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,Z4152,(R (R Z7629 u58 58) u122 122),Z244⟩,⟨Z1290,Z4919,Z1290,Z1290⟩,⟨Z2303,(R (R Z5585 u90 90) u120 120),Z2303,Z2303⟩,⟨(R u63 Z3244 63),Z6782,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4422,(R (R Z7767 u58 58) u122 122),(R u15 Z525 15)⟩,⟨Z1480,Z5052,Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R (R Z5747 u96 96) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z6971,Z3462,Z3462⟩⟩,⟨⟨Z703,(R (R Z4610 u102 102) u120 120),Z703,Z703⟩,⟨Z1797,Z5170,Z1797,Z1797⟩,⟨(R u49 Z2701 49),Z6018,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3670,(R (R Z7106 u58 58) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u72 72),Z7321,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5517 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3122 u108 108),Z6570,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4186,Z7657,(R u15 Z320 15)⟩,⟨Z1351,(R (R Z4968 u90 90) u96 96),Z1351,Z1351⟩,⟨Z2345,(R (R Z5622 u102 102) u120 120),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R (R Z6828 u58 58) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,Z4490,(R (R Z7817 u58 58) u122 122),Z579⟩,⟨Z1512,(R Z5101 u87 87),Z1512,Z1512⟩,⟨(R u113 Z2537 113),Z5778,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,Z6993,Z3517,Z3517⟩⟩,⟨⟨Z722,Z4678,Z722,Z722⟩,⟨Z1828,(R (R Z5425 u87 87) u90 90),Z1828,Z1828⟩,⟨Z2755,Z6094,Z2755,Z2755⟩,⟨Z3761,Z7159,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z152,(R Z4066 u90 90),(R (R Z7396 u58 58) u122 122),Z152⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u44 Z2191 44),(R (R Z5537 u90 90) u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3164 127),Z6702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4355 u87 87),Z7691,(R u1 Z426 1)⟩,⟨Z1390,(R Z4993 u102 102),Z1390,Z1390⟩,⟨Z2362,(R Z5672 u102 102),Z2362,Z2362⟩,⟨Z3319,Z6879,Z3319,Z3319⟩⟩,⟨⟨(R Z616 u108 108),(R Z4524 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5126,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5807 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z7031,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R Z5446 u87 87),Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R (R Z6167 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3816,(R (R (R Z7187 u58 58) u82 82) u122 122),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R Z7199 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4724 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z5453 u87 87),Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6191 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4078 u96 96),Z7423,(R Z164 u20 20)⟩,⟨Z1141,(R (R Z4865 u72 72) u120 120),Z1141,Z1141⟩,⟨Z2231,(R (R Z5542 u90 90) u102 102),Z2231,Z2231⟩,⟨Z3185,Z6713,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z441 65),(R Z4363 u87 87),Z7697,(R u65 Z441 65)⟩,⟨Z1397,(R Z5004 u96 96),Z1397,Z1397⟩,⟨(R u42 Z2367 42),(R Z5678 u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3328,(R Z6884 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z5134,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),(R Z5813 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3593,(R (R Z7036 u58 58) u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7236 u82 82),(R u65 Z29 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4748 u72 72) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1934,(R (R Z5475 u87 87) u102 102),Z1934,Z1934⟩,⟨(R u63 Z3024 63),Z6314,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4114,(R (R Z7587 u58 58) u122 122),(R u1 Z212 1)⟩,⟨Z1261,(R Z4900 u72 72),Z1261,Z1261⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z5572 u90 90),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3227,(R (R Z6747 u58 58) u122 122),Z3227,Z3227⟩⟩,⟨⟨(R Z507 u106 106),(R Z4405 u90 90),Z7742,(R Z507 u106 106)⟩,⟨Z1447,(R Z5025 u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5723 u96 96) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z6909 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z688,Z4588,Z688,Z688⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5154 u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2672 u20 20),Z5915,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3639,(R (R Z7067 u58 58) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3978 u72 72),(R Z7268 u82 82),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z4803 u72 72) u87 87),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,(R Z5504 u87 87),Z2029,Z2029⟩,⟨(R u44 Z3079 44),Z6450,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z270 u22 22),Z4158,Z7639,(R Z270 u22 22)⟩,⟨Z1299,(R Z4956 u87 87),Z1299,Z1299⟩,⟨Z2326,(R Z5604 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3252 127),Z6806,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4446,(R (R Z7786 u58 58) u122 122),(R u79 Z544 79)⟩,⟨Z1495,(R (R Z5088 u87 87) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R Z5752 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩,⟨⟨Z710,(R Z4618 u102 102),Z710,Z710⟩,⟨Z1812,Z5186,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z6034 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,(R (R Z7127 u58 58) u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u72 72),(R (R Z7342 u58 58) u122 122),(R u65 Z116 65)⟩,⟨Z1023,(R (R (R Z4823 u72 72) u90 90) u120 120),Z1023,Z1023⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5522 u90 90),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u63 Z3127 63),(R (R Z6599 u58 58) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R (R Z4326 u87 87) u96 96),(R (R Z7666 u58 58) u122 122),Z364⟩,⟨Z1362,(R Z4974 u90 90),Z1362,Z1362⟩,⟨Z2351,(R Z5653 u96 96),Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z6840,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z586,Z4506,Z7849,Z586⟩,⟨(R u86 Z1534 86),(R (R Z5106 u90 90) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2544 49),(R Z5783 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R (R Z7000 u58 58) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R (R Z5430 u87 87) u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2776 u22 22),Z6117,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3767,(R (R Z7169 u58 58) u122 122),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R Z7216 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4733 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R (R Z5458 u87 87) u96 96),Z1912,Z1912⟩,⟨Z2912,(R Z6202 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z176,(R Z4086 u102 102),(R (R Z7443 u58 58) u122 122),Z176⟩,⟨(R Z1154 u24 24),(R (R Z4870 u72 72) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),(R (R Z5548 u90 90) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3200 u58 58),Z6721,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4375 u90 90),(R (R Z7711 u58 58) u122 122),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5009 u96 96) u120 120),Z1404,Z1404⟩,⟨Z2384,Z5707,Z2384,Z2384⟩,⟨Z3352,Z6891,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4546 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z5856,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,(R Z7041 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7246 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4754 u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R (R Z5479 u87 87) u102 102),Z1944,Z1944⟩,⟨(R u63 Z3037 63),(R (R Z6346 u58 58) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u87 87),(R (R Z7596 u58 58) u122 122),(R u65 Z226 65)⟩,⟨Z1280,Z4909,Z1280,Z1280⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z5577 u90 90),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u63 Z3233 63),(R Z6755 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4413 u90 90),Z7755,(R (R Z511 u90 90) u106 106)⟩,⟨Z1464,Z5034,Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R (R Z5740 u96 96) u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3437,(R (R (R Z6916 u58 58) u82 82) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z692,(R Z4592 u102 102),Z692,Z692⟩,⟨Z1765,(R Z5159 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2683 84),Z5970,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3645,Z7096,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u72 72),(R Z7287 u82 82),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5508 u87 87),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3093 u58 58),(R (R Z6490 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4172,Z7644,(R (R Z295 u72 72) u102 102)⟩,⟨Z1309,(R Z4961 u87 87),Z1309,Z1309⟩,⟨Z2330,(R Z5608 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4466,(R (R Z7796 u58 58) u122 122),(R u79 Z555 79)⟩,⟨Z1500,(R Z5092 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,Z6983,Z3495,Z3495⟩⟩,⟨⟨Z715,(R Z4638 u120 120),Z715,Z715⟩,⟨Z1817,Z5192,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6062,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3733,Z7134,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4040 u72 72) u120 120),Z7360,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z4829 u72 72) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2143 42),(R (R Z5529 u90 90) u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3140 63),(R (R Z6627 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4336 u87 87) u102 102),Z7683,(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R Z4978 u90 90),Z1370,Z1370⟩,⟨(R u42 Z2355 42),(R Z5661 u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3274 63),Z6850,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z602,(R Z4515 u96 96),Z602,Z602⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5112 u90 90) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z5787 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,(R (R Z7008 u58 58) u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z738 15),(R Z4698 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z1851 104),(R Z5439 u87 87),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6130,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3793,(R Z7173 u82 82),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R (R (R Z7226 u58 58) u82 82) u122 122),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4739 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),(R (R Z5462 u87 87) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z6230 u58 58) u82 82) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4098,Z7458,(R u84 Z183 84)⟩,⟨Z1238,(R (R Z4874 u72 72) u102 102),Z1238,Z1238⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z5554 u90 90) u102 102),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3211,Z6728,Z3211,Z3211⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4385 u90 90) u102 102),Z7728,(R u42 Z466 42)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R Z2397 u106 106),(R (R Z5714 u96 96) u120 120),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),Z4568,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5860 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7045 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3935,(R Z7253 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4759 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5487 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),Z6414,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,Z7620,(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),Z4913,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2261 44),(R Z5582 u90 90),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3238 63),(R Z6762 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4417 u90 90),Z7764,(R u15 Z518 15)⟩,⟨Z1471,Z5046,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R (R Z5744 u96 96) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4606 u102 102),Z696,Z696⟩,⟨Z1789,(R Z5163 u102 102),Z1789,Z1789⟩,⟨(R u84 Z2693 84),Z5998,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3663,Z7103,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4012 u72 72),(R (R (R Z7291 u58 58) u82 82) u122 122),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4814 u72 72) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2084 42),(R (R Z5512 u90 90) u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3119 u122 122),Z6558,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4180 u120 120),Z7650,(R u15 Z308 15)⟩,⟨Z1343,(R Z4965 u87 87),Z1343,Z1343⟩,⟨Z2342,Z5616,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6821,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z565,(R Z4478 u102 102),(R (R Z7814 u58 58) u122 122),Z565⟩,⟨Z1506,(R Z5098 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z5775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z6990,Z3501,Z3501⟩⟩,⟨⟨Z719,Z4648,Z719,Z719⟩,⟨Z1822,(R (R Z5421 u87 87) u90 90),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6078,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,Z7146,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,(R Z4048 u72 72),(R (R Z7387 u58 58) u122 122),Z139⟩,⟨(R Z1075 u87 87),(R (R Z4849 u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 Z3154 127),Z6694,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4352 u87 87),(R (R Z7687 u58 58) u122 122),(R u1 Z414 1)⟩,⟨Z1387,(R Z4988 u120 120),Z1387,Z1387⟩,⟨(R u42 Z2359 42),(R Z5669 u120 120),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6862 u58 58) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4519 u96 96) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5117,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z5803 u102 102),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3563,(R (R Z7015 u58 58) u122 122),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z743 79),Z4706,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1863 104),(R (R Z5443 u87 87) u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2824 63),Z6158,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3810,(R Z7179 u82 82),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7230 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4743 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R Z5469 u87 87),Z1930,Z1930⟩,⟨(R u113 Z2956 113),(R (R Z6291 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4106,(R (R Z7577 u58 58) u122 122),(R u1 Z195 1)⟩,⟨Z1247,(R Z4892 u72 72),Z1247,Z1247⟩,⟨(R u44 Z2249 44),(R (R Z5558 u90 90) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3223,Z6737,Z3223,Z3223⟩⟩,⟨⟨(R u42 Z478 42),(R Z4390 u90 90),Z7733,(R u42 Z478 42)⟩,⟨(R u84 Z1429 84),Z5020,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5719 u96 96) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R Z6905 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),Z4582,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 Z1726 42),(R Z5148 u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2658,(R Z5869 u120 120),Z2658,Z2658⟩,⟨Z3620,(R Z7051 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3963 u120 120),(R Z7261 u82 82),(R u1 Z42 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2007 104),(R Z5499 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3062 127),Z6442,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4153 u102 102),(R (R Z7631 u58 58) u122 122),Z247⟩,⟨Z1291,Z4920,Z1291,Z1291⟩,⟨Z2304,(R Z5586 u90 90),Z2304,Z2304⟩,⟨(R u63 Z3247 63),Z6783,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4426 u96 96),(R (R Z7768 u58 58) u122 122),(R u15 Z529 15)⟩,⟨Z1490,Z5053,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z5748 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z6972,Z3463,Z3463⟩⟩,⟨⟨Z704,(R (R Z4611 u102 102) u120 120),Z704,Z704⟩,⟨Z1798,Z5179,Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z6022,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3672,Z7107,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4020 u72 72),(R (R Z7331 u58 58) u122 122),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4818 u72 72) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5518 u90 90) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6578,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,Z7658,(R u79 Z341 79)⟩,⟨Z1355,(R Z4969 u90 90),Z1355,Z1355⟩,⟨Z2347,Z5641,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z6829,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4492,(R (R Z7839 u58 58) u122 122),(R u44 Z580 44)⟩,⟨Z1513,(R Z5102 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2538 113),Z5779,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3519,Z6995,Z3519,Z3519⟩⟩,⟨⟨Z723,Z4680,Z723,Z723⟩,⟨(R u44 Z1832 44),(R (R Z5426 u87 87) u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2756,(R (R Z6098 u58 58) u122 122),Z2756,Z2756⟩,⟨Z3762,Z7160,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z154,(R Z4068 u90 90),(R (R Z7397 u58 58) u122 122),Z154⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u44 Z2197 44),(R (R Z5538 u90 90) u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3165 127),(R (R Z6706 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z429,(R Z4356 u87 87),Z7693,Z429⟩,⟨Z1392,Z4998,Z1392,Z1392⟩,⟨Z2363,(R Z5674 u102 102),Z2363,Z2363⟩,⟨Z3320,(R (R Z6880 u58 58) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R Z617 u108 108),(R Z4530 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1619,(R Z5127 u96 96),Z1619,Z1619⟩,⟨(R u49 Z2598 49),(R Z5809 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3581,Z7032,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z748 79),Z4714,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5449 u87 87),Z1885,Z1885⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6174 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3817,(R Z7190 u82 82),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35046 ok35046)
