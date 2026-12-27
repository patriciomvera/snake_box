import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s28273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 1008923970718318632) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698602707) (lf 134155384815652) (lf 14698602707) (lf 14698602707)) (node (lf 8121147507) (lf 882796790993436708) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033287691) (lf 131954482479144) (lf 5033287691) (lf 5033287691)) (node (lf 1098979476296319124) (lf 7896107289032050409536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 1004410481391730744) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 8117369124431514189862) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 188435) (lf 16644595832) (lf 188435) (lf 188435)) (node (lf 16980074653) (lf 9150548944137946316878) (lf 16980074653) (lf 16980074653)) (node (lf 7315693637) (lf 122609640079442) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 9002893914660080746552) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1004393986301149204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 101162317971468) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1974465) (lf 8855301942174068244526) (lf 1974465) (lf 1974465)) (node (lf 134155184259268) (lf 1004423674323501094) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528440393833) (lf 828760191729549348) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723143) (lf 1008905283517022260) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 9150548936441364922432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 891820491177246788) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 8560280133385698639910) (lf 2105591) (lf 2105591))) (node (node (lf 5972959253) (lf 1117015863829921888) (lf 5972959253) (lf 5972959253)) (node (lf 1564855) (lf 122606687084582) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 14966161496) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 8855337961075482624028) (lf 6509830161) (lf 6509830161)) (node (lf 127556839325892) (lf 945860935041040404) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911023) (lf 1044916484390027284) (lf 16040911023) (lf 16040911023)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 100066497421366) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 8265006135112823734324) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 122609103093802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 891820483057057828) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319057) (lf 864793393975787578) (lf 1319057) (lf 1319057)) (node (lf 3825639465) (lf 8043744296414825070664) (lf 3825639465) (lf 3825639465)) (node (lf 15101304993) (lf 107764958199876) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 909834881834975274) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 95667175669776) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 97862910623756) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 81366276538380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 134148204101720) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 819754091852234792) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 12818137124) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1098959680723828756) (lf 7986896947) (lf 7986896947)) (lf 3277145))) (node (node (node (lf 891803995751956615) (lf 819744752848519196) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64325255864341) (lf 7084387493895012302902) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 891817741525762098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 120953527566372) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 13423108168) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261812) (lf 119861129461846) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876131) (lf 1098987168514957382) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 8265123208911926280208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834057990151) (lf 14965997580) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425608) (lf 801731996492808204) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277113)) (node (node (lf 819750800901554310) (lf 1116998268757737512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190289) (lf 115461539381284) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681444) (lf 9002839851673342902292) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3441009) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1135026961187029032) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1004403883113906214) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 990883183660941348) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 13087653934) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 9298059838636526469184) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 945860937456959544) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 7231952430489609371686) (lf 17249050845) (lf 17249050845))) (node (node (lf 5838921751) (lf 1080977171206242382) (lf 5838921751) (lf 5838921751)) (node (lf 16980123805) (lf 8855446079352376918102) (lf 16980123805) (lf 16980123805)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 909828285704781880) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 102265050841116) (lf 1564815) (lf 1564815)) (node (lf 4899528773) (lf 1004400583371014164) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 990900775847247884) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 32439284441139) (lf 113261375242286) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184144532) (lf 122606687453222) (lf 134155184144532) (lf 134155184144532)) (node (lf 66528306077753) (lf 990889780730806308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 1135006073083625524) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 9150666030031676768320) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1004413780731969604) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 828760191729549354) (lf 2056439) (lf 2056439))) (node (node (lf 729121) (lf 1117024659922944112) (lf 729121) (lf 729121)) (node (lf 1441222253865320504) (lf 127558314950719) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638257863) (lf 1044956066809110620) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1098986069003272260) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 119857237147676) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 81370236518420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 6567788569145960087572) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 8265042163909842763828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 14965997610) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 107759387836452) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 1116994973108994106) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 8265123239698251857992) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 111056580591658) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 105562780467216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 107764957872140) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 882786895388639244) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 1008905279020367912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920488879339913230) (lf 122607492284452) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 801722103438393364) (lf 16846332147) (lf 16846332147)) (lf 3490139))) (node (node (node (lf 2751602693) (lf 13087506460) (lf 2751602693) (lf 2751602693)) (node (lf 11363716797751741530132) (lf 9150449851752004452406) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439131) (lf 105015306551346) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 134148204101668) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1080973872671359048) (lf 1220629) (lf 1220629)) (node (lf 67623924949019) (lf 138552827412566) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892515) (lf 111057050468426) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 990889780731117618) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 9150666003643397701648) (lf 778267) (lf 778267)) (node (lf 98531217821732469624815622) (lf 127550328922124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 1044926379994693644) (lf 8255283307) (lf 8255283307)) (lf 3473723)) (node (node (lf 8486322024707295297670) (lf 963880277192015912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159128375440) (lf 6376063012) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114419) (lf 9002902902068126203924) (lf 16712114419) (lf 16712114419)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 1117024657037197352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 1004411579695415334) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 97859890659364) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 837768497676632116) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 122607895248952) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 9002839861568947552294) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671697354908) (lf 9298239994716249522262) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134155989721284) (lf 120959097602136) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490073) (lf 1044936275599753272) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 8855301932278463594524) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 882810540257738772) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449731119) (lf 747678904554389524) (lf 7449731119) (lf 7449731119)) (lf 3293511))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 32439284424723) (lf 9150548926545760272430) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587159) (lf 122607894986794) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943288) (lf 882806686598234148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 12215148598) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 117661166649416) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 107764958036036) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 882806686598234154) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 85771570872336) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 122605478772748) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 1099000919389798492) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 1098986069003436100) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 138548935098396) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1044916484390510612) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 8560036929110215540756) (lf 16175194345) (lf 16175194345)) (lf 3342675))) (node (node (node (lf 581639) (lf 13087408144) (lf 581639) (lf 581639)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 127558314950698) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315186360) (lf 1044943972181000228) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 12886237248) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297269) (lf 9298167929425630068808) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 108858027212870) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 127550328864810) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 117657408552976) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940559313576148996) (lf 108858027065356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 97859890610188) (lf 136905372803303) (lf 136905372803303)) (lf 3277107)) (node (node (lf 56628003282983) (lf 1135007169977434152) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893197967) (lf 107758515421220) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 7231952420594004721684) (lf 16577880243) (lf 16577880243)) (lf 3293533))) (node (node (node (lf 598057) (lf 1116982328255512604) (lf 598057) (lf 598057)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 1044940128856637490) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 909818389160345638) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931262867980292) (lf 13826023502) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845856947) (lf 138553095848026) (lf 16845856947) (lf 16845856947)) (node (lf 1990819) (lf 1044946171204460618) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 9003056040948131495986) (lf 3383707) (lf 3383707))) (node (node (lf 1319067) (lf 900805692213231644) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 134153237331980) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 111055640805388) (lf 8255266891) (lf 8255266891)) (lf 3375425)) (node (node (lf 3825541159) (lf 1135017065582231592) (lf 3825541159) (lf 3825541159)) (node (lf 131956429357200) (lf 122610311200804) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980582645) (lf 81371108933652) (lf 16980582645) (lf 16980582645)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 8264952088618760306734) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 945847187588923430) (lf 16443482309) (lf 16443482309)) (node (lf 16577781975) (lf 111055640805412) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 13087703092) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 8855365002464456196160) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 122607895412792) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 882796793678037030) (lf 974959) (lf 974959))) (node (node (lf 5972877333) (lf 1135024766928781398) (lf 5972877333) (lf 5972877333)) (node (lf 516151) (lf 9298276037806919712880) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 127550328922200) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 9003002001051137835064) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 7600959364060951412764) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 891794096455729172) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 882786895388770324) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 100067638165556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 122608834625578) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 990893079265738788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973581) (lf 1080963977066709046) (lf 1140973581) (lf 1140973581)) (node (lf 8120639543) (lf 136352864600136) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095537184) (lf 1004423676336767044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 1044936275599491114) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 9297861653864642740240) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 105014500835340) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1099005865245966440) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 1044946171204403274) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 11677319208) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1098983322371915796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 828743699055067156) (lf 1990771) (lf 1990771)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 1004403883919212594) (lf 8120901705) (lf 8120901705)) (node (lf 8389615707) (lf 127550328864804) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1008911880586788928) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 123159127523406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 8560118010396182773810) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345243) (lf 136349106503696) (lf 14832345243) (lf 14832345243)) (node (lf 15369543813) (lf 115455096930316) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 120952453365772) (lf 136904835899593) (lf 136904835899593)) (lf 3359031)) (node (node (lf 88859811120682653817520134) (lf 12885426216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101190345) (lf 122608834625572) (lf 15101190345) (lf 15101190345)) (node (lf 9224480056519836713138) (lf 828743701202665492) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 1335336) (lf 1812045835) (lf 1812045835)) (node (lf 12416622741) (lf 9150449853951027707962) (lf 12416622741) (lf 12416622741)) (node (lf 8191345281055680184474) (lf 1098976173398679602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 6789203551122010554406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147990677) (lf 14631329882) (lf 12147990677) (lf 12147990677)) (node (lf 1581243) (lf 136355548954736) (lf 1581243) (lf 1581243)) (node (lf 7852597349) (lf 1098989367538212938) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 882806687940509752) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 1008892084880736284) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 81370236092436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 137454927306954) (lf 882806686598234124) (lf 137454927306954) (lf 137454927306954)) (lf 3506497)) (node (node (lf 57728185999397) (lf 15033172008) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668972421186) (lf 7248535588) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 1098959680724369428) (lf 16980549813) (lf 16980549813)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 1117010363385823272) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309215443) (lf 105014500868134) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 891803990382395428) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885902347) (lf 138549404860456) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 891817741928415288) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 8560090982201348735014) (lf 16980599029) (lf 16980599029))) (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (node (lf 1581237) (lf 9150593980134220103758) (lf 1581237) (lf 1581237)) (node (lf 7315693605) (lf 990907373118521426) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 891813887195267128) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 98966515908636) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 81370236141588) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868458) (lf 1098979471933243404) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1974417) (lf 9298023799943902789678) (lf 1974417) (lf 1974417)) (node (lf 120960373522580) (lf 1044940128051331110) (lf 120960373522580) (lf 120960373522580)) (node (lf 66528440295513) (lf 882803388063301668) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5301985295) (lf 1008913530995081268) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 8855446067257749012544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 891820484734795844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1044926380263669798) (lf 2105583) (lf 2105583))) (node (node (lf 466965) (lf 1117015865977405536) (lf 466965) (lf 466965)) (node (lf 1564847) (lf 122607492390962) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 134153237332056) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 891820484265033796) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 9298059818845317169180) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 945837291984273428) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 81371108507668) (lf 16040714415) (lf 16040714415)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 136350381572163) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 9150449850652492824628) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 115455096930346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 107758045659172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 1008908582051905594) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 8265105225299742343240) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248821409) (lf 107759388057668) (lf 17248821409) (lf 17248821409)) (node (lf 8658034801) (lf 1044942872669356074) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 98965710602256) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 122607492284428) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 747678904554258444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 1099005860212736104) (lf 3326251) (lf 3326251))) (node (node (lf 10773132748219717271556) (lf 864790088797028392) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 61028197556295) (lf 6375686180) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 6789203541226405904404) (lf 8255332403) (lf 8255332403)) (lf 3293529))) (node (node (node (lf 139271) (lf 864780749122306076) (lf 139271) (lf 139271)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 1004411580500721714) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 1098999263142838308) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1099000917913403462) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 891810588660383794) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 9298140877041540218896) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 120952655151116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465800) (lf 828753594659684364) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359035)) (node (node (lf 1035927981531652258) (lf 1135012667535654952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079625) (lf 115455096930340) (lf 16175079625) (lf 16175079625)) (node (lf 13724918087124272316468) (lf 882786896731209748) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 1080987063388209192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 882810541465698342) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113038991888536552793096246) (lf 1044926379994693668) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 111061010333835) (lf 927848737299611694) (lf 111061010333835) (lf 111061010333835)) (node (lf 93696104730989123407855638) (lf 113262583201856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 101160975851576) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980549853) (lf 828753596807315494) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159251) (lf 1117005968225271886) (lf 12282159251) (lf 12282159251)) (node (lf 1482909) (lf 9150593984532266614870) (lf 1482909) (lf 1482909)) (node (lf 16443580645) (lf 115455969452114) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 945857082723811384) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 7379562406379015110684) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 860288693830090772) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 127550328864780) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 63225610018867) (lf 117659421818926) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 1098983323579875366) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1044932977064558628) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222795) (lf 837769597188259894) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 9298239982621621616704) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 945863686705791044) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 909824986230177834) (lf 2056431) (lf 2056431))) (node (node (lf 729145) (lf 1135039060579942512) (lf 729145) (lf 729145)) (node (lf 11806492703664705568800) (lf 134155384815679) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 1044957723861254236) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8560280149878373056580) (lf 3260709) (lf 3260709))) (node (node (lf 15100813457) (lf 123155772080156) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 122605479329812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 6789149498030877360148) (lf 70926084186217) (lf 70926084186217)) (lf 3195219))) (node (node (node (lf 122887) (lf 864780748316999696) (lf 122887) (lf 122887)) (node (lf 8929061900174174208146) (lf 8855337974269622157364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288983) (lf 120952655151146) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302812360888) (lf 1098986069003108388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 1116999922454822970) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 9298140907827865796680) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 909835982755938374) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 1044946171204288554) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 109960827043856) (lf 1286173) (lf 1286173)) (node (lf 1459221259681833026) (lf 107758515421196) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 108807751488355205487820840) (lf 81369766199308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506479)) (node (node (lf 10773348927598900822020) (lf 864791188308672552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100949364644899552838074382) (lf 105015708942372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 8560090972305744085012) (lf 16443662547) (lf 16443662547)) (lf 3178845))) (node (node (node (lf 335889) (lf 927831143905607708) (lf 335889) (lf 335889)) (node (lf 11363716797751741415444) (lf 9298023804341949300790) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003542139083) (lf 122607492595762) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 801731996492840998) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329107) (lf 1117002669690388552) (lf 1946329107) (lf 1946329107)) (node (lf 11585104751532957909018) (lf 123159932829786) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 122609103208522) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1044932977064869938) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 9298275985030361579536) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 127558314950668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 91266713174028) (lf 7315742795) (lf 7315742795)) (lf 3506491)) (node (node (lf 31338833174565) (lf 981894675969933352) (lf 31338833174565) (lf 31338833174565)) (node (lf 131955221397648) (lf 14965997604) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980549875) (lf 9002920916466635718676) (lf 16980549875) (lf 16980549875)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 6715425586424339398702) (lf 11745419407) (lf 11745419407)) (node (lf 16443400389) (lf 909818390569893926) (lf 16443400389) (lf 16443400389)) (node (lf 16712130743) (lf 101158828195876) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094371930122) (lf 864790095440904244) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669491) (lf 131954281152576) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 1004423675531460664) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 7748515307749944885286) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1117010366271782998) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 120952655151192) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 101162318233656) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 9150449837458353291292) (lf 2214830097) (lf 2214830097)) (node (lf 5973286981) (lf 882786897200971796) (lf 5973286981) (lf 5973286981)) (node (lf 16175194347) (lf 81366679322644) (lf 16175194347) (lf 16175194347)) (lf 3342663))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 63225878470707) (lf 9150593962542034059310) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254343) (lf 107764957872170) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 891813885987192868) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892968591) (lf 13087719478) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 119860189937736) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 107758515585092) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 909828284765110314) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 8043483056850111528976) (lf 6107144219) (lf 6107144219)) (node (lf 1581217) (lf 12818087948) (lf 1581217) (lf 1581217)) (node (lf 16577781927) (lf 127556167499880) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 990900775847395398) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 8265105201110486532124) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 1044957719029415956) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 747678909252026388) (lf 1974511) (lf 1974511)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 927848735286345744) (lf 2617434119) (lf 2617434119)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 14966161450) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410180968632) (lf 108858899480612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570453523) (lf 13087801408) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 9298239987019668127816) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 122608834773062) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 7231952437086679138354) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875818004) (lf 119856431841296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459221259480481796) (lf 122608834625548) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 101158828146700) (lf 136904835915977) (lf 136904835915977)) (lf 3375413)) (node (node (lf 30239724199943) (lf 864793387331960872) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714439) (lf 122608700391460) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 7305739396888977145876) (lf 16846315731) (lf 16846315731)) (lf 3342685))) (node (node (node (lf 9740205152083120275460) (lf 1134996726765027356) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 12148170901) (lf 8265123229802647207990) (lf 12148170901) (lf 12148170901)) (node (lf 120410684874907) (lf 1044957721042681906) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 990883183660974118) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 14362632278) (lf 10537312403) (lf 10537312403)) (node (lf 16845856923) (lf 131956428636256) (lf 16845856923) (lf 16845856923)) (node (lf 8929278100447367282850) (lf 1044957722653294666) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1098976173398786098) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 10469310492) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 134148203995148) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 828760191729549324) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 57728185999399) (lf 13825065000) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 127556167467044) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 1098959680724205588) (lf 16712114405) (lf 16712114405)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 7084387489496965791790) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 1004418176765280294) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 5905924132) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 927840490224205876) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 9298086860234290741312) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 1098979471933300792) (lf 16980386013) (lf 16980386013)) (node (lf 909407) (lf 9002893904764476096550) (lf 909407) (lf 909407))) (node (node (lf 729111) (lf 1008926174237950042) (lf 729111) (lf 729111)) (node (lf 516143) (lf 12818571276) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 127558314950744) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1044936275868319800) (lf 3359007) (lf 3359007))) (node (node (lf 532513) (lf 7896107269240841109532) (lf 532513) (lf 532513)) (node (lf 128106595147973) (lf 1004411578487455764) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 891794094777729044) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319405306755432466) (lf 9150404814656219037748) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 111055640977450) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 1044936275599491108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214731789) (lf 1116992774085738550) (lf 2214731789) (lf 2214731789)) (node (lf 35737953542185) (lf 138551887888456) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695200) (lf 1044942878508122180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 101162317971498) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 783705503087001616) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 122606686879756) (lf 581699) (lf 581699)) (node (lf 62129454243881) (lf 1099005860212703327) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162411) (lf 1044956066809086040) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 927837185984806952) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1099000914557960212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986913395) (lf 909808493555695636) (lf 7986913395) (lf 7986913395)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 1116982327450206224) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 882810542271004722) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615675) (lf 7248478244) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 131955220676686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 9482761497348356702400) (lf 828760195219259442) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813397) (lf 138548129792016) (lf 10805813397) (lf 10805813397)) (node (lf 1026930679425286276) (lf 122609640030220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 127550328438796) (lf 136905372803273) (lf 136905372803273)) (lf 3408183)) (node (node (lf 88859811120685952352403462) (lf 963875879145439272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174932169) (lf 111063492804644) (lf 16174932169) (lf 16174932169)) (node (lf 2007157) (lf 8117396136133673811988) (lf 2007157) (lf 2007157)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 548904) (lf 2885787659) (lf 2885787659)) (node (lf 16443187381) (lf 9298023806540972556346) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675162) (lf 1099000916571226162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 7231925408891845099558) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925125) (lf 15033720928) (lf 12147925125) (lf 12147925125)) (node (lf 1532085) (lf 138554572243056) (lf 1532085) (lf 1532085)) (node (lf 7047258181) (lf 1099000918181838922) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8117450199120411656248) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 1116978477548240924) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 122605478903828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 101160975794188) (lf 68727060930667) (lf 68727060930667)) (lf 3522881)) (node (node (lf 7046766629) (lf 16107044904) (lf 7046766629) (lf 7046766629)) (node (lf 12470404365078690807826) (lf 14966161444) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 91262283989028) (lf 16443547829) (lf 16443547829)) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 1135024762163740712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 860285396503117862) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 945847186716147748) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 138546787147816) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 8855337980866691924032) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004411580903374904) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 801732000385220646) (lf 16980599005) (lf 16980599005))) (node (node (lf 450583) (lf 963883580894396494) (lf 450583) (lf 450583)) (node (lf 1581213) (lf 8265123247394833252438) (lf 1581213) (lf 1581213)) (node (lf 7852564549) (lf 1004423677276291154) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 7084369465202851627036) (lf 1564823) (lf 1564823)) (node (lf 48933166964805) (lf 122605478952980) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441399517284) (lf 107758045659148) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260741))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 131954281660560) (lf 109962840309806) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259220) (lf 1044957720237375526) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926621122665) (lf 891810587452260388) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956875) (lf 1080962877555081268) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 9150593972437638709312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1004411581708681284) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 9003056034351061729318) (lf 2105567) (lf 2105567))) (node (node (lf 729109) (lf 1135030262339436640) (lf 729109) (lf 729109)) (node (lf 1581121) (lf 107764958093380) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 134148203995224) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 113260167282716) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1004418175557320724) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 1098959680723779604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127))) (node (node (node (lf 13221666949) (lf 734172510832263184) (lf 13221666949) (lf 13221666949)) (node (lf 6863008549520194945170) (lf 7896107282434980642868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 122609640030250) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 990899676335603748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1543675923) (lf 1008913531397734458) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 9150548940839411433544) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564941984) (lf 1098986074036666436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 909835981346619434) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 100065222246416) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 105015708942348) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 801722100888010764) (lf 62129453998121) (lf 62129453998121)) (lf 3359023)) (node (node (lf 10773348927599102173218) (lf 900818886352863272) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 43435743043599) (lf 14965620772) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 7231925398996240449556) (lf 7718199347) (lf 7718199347)) (lf 3359067))) (node (node (node (lf 2751602695) (lf 900809546141335580) (lf 2751602695) (lf 2751602695)) (node (lf 11363446580124630417428) (lf 105565330604086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510733439179) (lf 1004413779524010034) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 127550597431332) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 963880282359513160) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 131955757547606) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 9002902918560800620594) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 9150593946049359642640) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 122610311200780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621449416) (lf 882796790993436684) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391803)) (node (node (lf 1035923583015338118) (lf 13422362664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101141137) (lf 122609640030244) (lf 15101141137) (lf 15101141137)) (node (lf 13724936101522781798452) (lf 8560172037099036901396) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3162467)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 61026049810471) (lf 1117015860944044072) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787653) (lf 882796792805621798) (lf 14832787653) (lf 14832787653)) (node (lf 16712130803) (lf 91266713174052) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 1008913530592428078) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 117660629778496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 105015709204536) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606975708) (lf 8560118003799113007142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 2072757) (lf 9298167937122211463254) (lf 2072757) (lf 2072757)) (node (lf 15638241477) (lf 122609640243282) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 8117513249515194957880) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286983) (lf 828743701672427540) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 1044956066809085964) (lf 7584210991) (lf 7584210991)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 123156980039726) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 1098969576328912934) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024345) (lf 97863783039012) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13892706443) (lf 864791194952532022) (lf 13892706443) (lf 13892706443)) (node (lf 3825655861) (lf 9298276011418640646208) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 945863680263340100) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1044932977064558634) (lf 2056415) (lf 2056415))) (node (node (lf 10330573028833030750228) (lf 1135043456478969976) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1441222253865320480) (lf 105013292728332) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 120953527591004) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1044942872938086468) (lf 3309861) (lf 3309861))) (node (node (lf 15101075617) (lf 131951865233436) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 990873288258060308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 7231871355800711905300) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227987))) (node (node (node (lf 188423) (lf 900809545336029200) (lf 188423) (lf 188423)) (node (lf 8929061901273685835922) (lf 9298059832039456702516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 122610311200810) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 108857557303332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422740499) (lf 1135009371618508858) (lf 3422740499) (lf 3422740499)) (node (lf 8120639529) (lf 8855446071655795523656) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 1004413780866187334) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 111057922768938) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 9150485859658302554128) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459205866317692932) (lf 122608700391436) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807456308923179341512744) (lf 1098959680723648524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522863)) (node (node (lf 1368103) (lf 12214255656) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 122607894986788) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 801722104780570644) (lf 16443662515) (lf 16443662515)) (lf 3244381))) (node (node (node (lf 598033) (lf 1008895937198424092) (lf 598033) (lf 598033)) (node (lf 12416622771) (lf 117659958689846) (lf 12416622771) (lf 12416622771)) (node (lf 121510733373595) (lf 990889780932476978) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 828753594659717158) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004465171) (lf 1135017068199903304) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 131956025983066) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925283) (lf 990902975072010314) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 97863783350322) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 819740897712603164) (lf 778263) (lf 778263)) (node (lf 118211393167559) (lf 12818677772) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 1098969576328445964) (lf 7315742763) (lf 7315742763)) (lf 3522875)) (node (node (lf 2751782949) (lf 1008916274136809512) (lf 2751782949) (lf 2751782949)) (node (lf 131956429406352) (lf 120959097602084) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662517) (lf 990873288056700948) (lf 16443662517) (lf 16443662517)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 7379508373079091216430) (lf 16040452263) (lf 16040452263)) (node (lf 14161584277) (lf 1004413778718703654) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 107756703268900) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 900818892459933748) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107859607) (lf 136352327729216) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 1044940129259290680) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 8117450189224807006246) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 1117010368419266646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 9150666047623862812768) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 122610311200856) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 1098979471933505592) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 9298023790048298139676) (lf 4362346525) (lf 4362346525)) (node (lf 7047028805) (lf 1004410478975811604) (lf 7047028805) (lf 7047028805)) (node (lf 16175194343) (lf 801722100888141844) (lf 16175194343) (lf 16175194343)) (lf 3162443))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (node (lf 63225610002451) (lf 6863008549512073887796) (lf 63225610002451) (lf 63225610002451)) (node (lf 103367511432038939215151126) (lf 107758515421226) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 945857082320945188) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7600842263877932630150) (lf 1008906383028650038) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 123158724870216) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 122608700555332) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 101160975794218) (lf 2023615) (lf 2023615))) (node (node (lf 6107127827) (lf 8264843985735028801552) (lf 6107127827) (lf 6107127827)) (node (lf 2105537) (lf 6375637004) (lf 2105537) (lf 2105537)) (node (lf 15503777959) (lf 127550597431391) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1044943972181147718) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 9150666010240467468316) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 81371108990996) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 9002758786880050085908) (lf 17248952553) (lf 17248952553)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 963859940119330832) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288969) (lf 134155384815658) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 1098987168514752548) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 963875884313002048) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 117661569302606) (lf 136902151184565) (lf 136902151184565)) (node (lf 942147) (lf 990900776048754758) (lf 942147) (lf 942147)) (node (lf 17249018081) (lf 828760193877082162) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875817996) (lf 123154966773776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369576645) (lf 111057050353676) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 107756703219724) (lf 136905372803301) (lf 136905372803301)) (lf 3391797)) (node (node (lf 56628003266567) (lf 12482723880) (lf 56628003266567) (lf 56628003266567)) (node (lf 13893165199) (lf 108864469516324) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 7453313349478921994260) (lf 16846315699) (lf 16846315699)) (lf 3318163))) (node (node (node (lf 1138699) (lf 105557613084712) (lf 1138699) (lf 1138699)) (node (lf 16443154611) (lf 105565599039546) (lf 16443154611) (lf 16443154611)) (node (lf 138003407790235) (lf 122607492759602) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 1044926379994726438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147925139) (lf 14362894422) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109979) (lf 136354475212896) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 111057922941002) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7305793459875714990136) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 963856087935942684) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 134155384815628) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 97863783038988) (lf 16040943819) (lf 16040943819)) (lf 3440961)) (node (node (lf 7046766631) (lf 14362001448) (lf 7046766631) (lf 7046766631)) (node (lf 50033618214931) (lf 127558314950692) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 8560280123490093989908) (lf 16712114357) (lf 16712114357)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3277175) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 7379562416274619760686) (lf 1974447) (lf 1974447)) (node (lf 16443482261) (lf 105014501244966) (lf 16443482261) (lf 16443482261)) (node (lf 16577650871) (lf 127550328487972) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 963869287243235380) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1098983324787834936) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 1044926379995103270) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270357) (lf 1080987066810892384) (lf 270357) (lf 270357)) (node (lf 1581247) (lf 122605479125012) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 12818677848) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 9003056044246666379320) (lf 3408159) (lf 3408159))) (node (node (lf 794657) (lf 8043681221830785957916) (lf 794657) (lf 794657)) (node (lf 15638012103) (lf 909808494965243924) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 81369766330388) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406267060242) (lf 7379562419573154644020) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116066455) (lf 111063492804650) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 101162317971492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971784716) (lf 1116999922186387510) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543157) (lf 8043708267617806041160) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450662432) (lf 1044942872669577284) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 1098979471933243434) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 9664004112) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 12818137100) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 134148204101727) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 127550597431384) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 963865983540641832) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 105014500835364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 990873288056324116) (lf 7852679251) (lf 7852679251)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 8265069185507607035956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 882803389875388466) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 134148203937828) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 1116998271643877440) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 136353267253326) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 108858899685446) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 8265105194513416765456) (lf 14832378013) (lf 14832378013)) (node (lf 1630279) (lf 12818513932) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 7248052236) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567)) (node (node (lf 100617059360903) (lf 1008911876090232872) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181585) (lf 111057050353700) (lf 13893181585) (lf 13893181585)) (node (lf 68727597867123) (lf 8560117993903508357140) (lf 68727597867123) (lf 68727597867123)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 1597480) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025301) (lf 123157785346106) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029609626) (lf 882810542673657912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 7748434242956652068902) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1532061) (lf 138555109113976) (lf 1532061) (lf 1532061)) (node (lf 7047258149) (lf 115461539430482) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8560172056890246201400) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 1134992876326158364) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 860278798225293332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930661) (lf 990893079265738764) (lf 68727060930661) (lf 68727060930661)) (lf 3547567)) (node (node (lf 7046897705) (lf 16643981352) (lf 7046897705) (lf 7046897705)) (node (lf 12470512451469747699730) (lf 134153237332004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 801731996492808228) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 10994736881380117200906) (lf 1008926169741606952) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 860288695038050342) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 91265370996772) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9150485886046581620800) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 1004413779926663224) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 9002812839971183280166) (lf 17249050869) (lf 17249050869))) (node (node (lf 712727) (lf 1008919577168183374) (lf 712727) (lf 712727)) (node (lf 2072769) (lf 9150566962934502342742) (lf 2072769) (lf 2072769)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 891813888537444408) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 100066027552796) (lf 1826967) (lf 1826967)) (node (lf 57729259987013) (lf 801722103908155412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868452) (lf 1044942872669356044) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293509))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 8265042160611307880494) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 105014501408806) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077785) (lf 97862440861732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956871) (lf 1080971125033140276) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 909834883244310596) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 1098969576329019430) (lf 2105535) (lf 2105535))) (node (node (lf 5973155861) (lf 1135030264486920288) (lf 5973155861) (lf 5973155861)) (node (lf 1441187619047669792) (lf 12818571352) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577798375) (lf 134155384815704) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1044942872669519940) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 117658213859356) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 105013293285396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 747678904822841364) (lf 1974385) (lf 1974385)) (lf 3539279))) (node (node (node (lf 13154549893) (lf 810737552788455440) (lf 13154549893) (lf 13154549893)) (node (lf 8929061901273753084066) (lf 8043681235024925491252) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 12818513962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 1044942872669356068) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 1080971125435793466) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 9298122893429356281928) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 1098986069003329604) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 945866977925742634) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 102264245534736) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 122607894986764) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 828743699054886924) (lf 66527500509225) (lf 66527500509225)) (lf 3440943)) (node (node (lf 10773348921001831055364) (lf 12080021544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 105015306240036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 7305712375291212873748) (lf 16577896691) (lf 16577896691)) (lf 3391835))) (node (node (node (lf 139269) (lf 10940022812) (lf 139269) (lf 139269)) (node (lf 11363716797751741530148) (lf 8855301946572114755638) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138003542139091) (lf 1004418177570586674) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 1099005860212703268) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 1008916278633300040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 136353804124246) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 9002920932959310135346) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 9298167898639304491024) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 127556167467020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 990883183660941324) (lf 1925227) (lf 1925227)) (lf 3440955)) (node (node (lf 1035927981061849222) (lf 927851479636181032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429406408) (lf 12818513956) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104933028083) (lf 9002893894868871446548) (lf 139104933028083) (lf 139104933028083)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 1135030259721961512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 1004410480183771174) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 1098969576328445988) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 819754099167117364) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 119859653066816) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 101161445818424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 828753598149492774) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 2072733) (lf 9150666042126304673878) (lf 2072733) (lf 2072733)) (node (lf 16443547845) (lf 1099000918718709842) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 990893079266000952) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1004403881905946644) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 134148204101644) (lf 7449927727) (lf 7449927727)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 8265105211006091182126) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 1099000915765919782) (lf 65426915254355) (lf 65426915254355)) (node (lf 66527500640313) (lf 1098976173398310948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222791) (lf 900819991971561526) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 113263120072776) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 1098976173398310954) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 7084252365015470014480) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 81370235961356) (lf 1581241) (lf 1581241)) (node (lf 16040911015) (lf 122610311331932) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 9003056050843736145988) (lf 3326245) (lf 3326245))) (node (node (lf 1008911880453062800) (lf 136349911810076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 1004423673115541524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 7748380189865518874644) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277139))) (node (node (node (lf 319495) (lf 10939924496) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 127556167467050) (lf 5973401673) (lf 5973401673)) (node (lf 1121531563521933496) (lf 990900775847247908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422773267) (lf 900825489529700416) (lf 3422773267) (lf 3422773267)) (node (lf 94300641436780481776877608) (lf 9150593976835685220424) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942183) (lf 945864779774967878) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1098989367538040874) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143888187405) (lf 113259361976336) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 108864469516300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 91262015537164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162419)) (node (node (lf 30239724216359) (lf 1116992771199516712) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714443) (lf 107764957872164) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 9002812830075578630164) (lf 16577880275) (lf 16577880275)) (lf 3277149))) (node (node (node (lf 4899282961) (lf 1080971123422527516) (lf 4899282961) (lf 4899282961)) (node (lf 101716973740181) (lf 119858981978166) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139035) (lf 1004423675128807474) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 882796790993469478) (lf 16846119099) (lf 16846119099))) (node (node (lf 3557007381) (lf 13825761358) (lf 3557007381) (lf 3557007381)) (node (lf 12550824091) (lf 136354072559706) (lf 12550824091) (lf 12550824091)) (node (lf 1990851) (lf 1004423676739420234) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1098976173398622258) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 864776894657396764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 7248535564) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 101158828195852) (lf 7449960523) (lf 7449960523)) (lf 3350935)) (node (node (lf 57727112241189) (lf 1117002666804314152) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069697294480) (lf 120952655151140) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104933028069) (lf 1044916484390453268) (lf 139104933028069) (lf 139104933028069)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 98967723868206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400341) (lf 945860936248999974) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 108856349114404) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930116) (lf 12080930868) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 1044957721445335096) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 8560172046994641551398) (lf 1007711) (lf 1007711))) (node (node (lf 188437) (lf 1135024764781297750) (lf 188437) (lf 188437)) (node (lf 516155) (lf 9298240000213807661152) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 127556167467096) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 109961632350236) (lf 6509830173) (lf 6509830173)) (node (lf 7047159881) (lf 891817739512496148) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 828743699055018004) (lf 16175194319) (lf 16175194319)) (lf 3195211))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 63225878437907) (lf 7084369478396991160372) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 122608700391466) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 101160975794212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 1008913531129298998) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 131954818023496) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 990899676537126980) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 990893079265738794) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 9150287701274697891856) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 14965571596) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266164902) (lf 127558314983528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 1098987168514900038) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 864786790262095912) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 122605479493652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 801722100888190996) (lf 1974505) (lf 1974505)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 860288695843356722) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 120952453791780) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 981890282822516800) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 119860592590926) (lf 105565532897460) (lf 105565532897460)) (node (lf 106994141370981130044981282) (lf 1004423676470984774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 8117396152626348228658) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361557) (lf 131951059927056) (lf 10537361557) (lf 10537361557)) (node (lf 13490495621) (lf 115461539381260) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 5905874956) (lf 132506789388489) (lf 132506789388489)) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 900825483422728232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 108858027065380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 7748461254658811691028) (lf 16309182643) (lf 16309182643)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 327715) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 8855301948771138011194) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 1098976173398417458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 1098969576328478758) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312389) (lf 14631067738) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 138553498501216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 122609103372362) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7748515317645549535288) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 981870486713860124) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 105013292859412) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1098976173398310924) (lf 16846250187) (lf 16846250187)) (lf 3473729)) (node (node (lf 3825541157) (lf 14630469672) (lf 3825541157) (lf 3825541157)) (node (lf 63228026183699) (lf 12818677796) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 9003056024455457079316) (lf 16980549861) (lf 16980549861)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1581201) (lf 105564793733166) (lf 1581201) (lf 1581201)) (node (lf 16443285653) (lf 122606687289382) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 134148203560996) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 963877534721294388) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1099000916973879352) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 1098969576328855590) (lf 2105595) (lf 2105595))) (node (node (lf 3825475605) (lf 1080987068958376032) (lf 3825475605) (lf 3825475605)) (node (lf 1564859) (lf 12818571300) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 7248535640) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 1098979471933669432) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 8265042150715703230492) (lf 4362346513) (lf 4362346513)) (node (lf 15638012101) (lf 1004413777510744084) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 990873288056274964) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 102816619602099) (lf 105565196386356) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951430) (lf 111057050353706) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 1098979471933243428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187983) (lf 1135007172595253302) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 8265069196502723313736) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821469) (lf 1044957722250641476) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 891820483057057834) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 1134986279256391696) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 105015306240012) (lf 680003) (lf 680003)) (node (lf 62129454227497) (lf 134155384815724) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260715) (lf 1099005860212703320) (lf 3260715) (lf 3260715))) (node (node (lf 29139809902597) (lf 1008901980485435432) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478159274122) (lf 122606686879780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1044916484390076436) (lf 7852679219) (lf 7852679219)) (lf 3227993))) (node (node (node (lf 13356032135) (lf 85766403588124) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 8265105214304626065460) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 1004410480989077554) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1044956066809085988) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 138552290541646) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876163) (lf 122608834936902) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 882803389405626418) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 9150548910053085855760) (lf 14832345237) (lf 14832345237)) (node (lf 47834058006599) (lf 6376062988) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 134148203511820) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522871)) (node (node (lf 127005875364007) (lf 1080969471201902632) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 122609103093796) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867061) (lf 828743702544842772) (lf 68727597867061) (lf 68727597867061)) (lf 3490145))) (node (node (node (lf 2885804043) (lf 123158389325864) (lf 2885804043) (lf 2885804043)) (node (lf 16443154581) (lf 109964048269376) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956382669815962) (lf 882806688410271800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 801731999043043366) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 2072763) (lf 8043744299713359953998) (lf 2072763) (lf 2072763)) (node (lf 7852630117) (lf 115455096979538) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 882806689282687032) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 7084333436405832597532) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 747678908379611156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 1044936275599491084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178821)) (node (node (lf 10920940896786378440740) (lf 16912449576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12470512453668770955282) (lf 134148203995172) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 828753594659684388) (lf 2023543) (lf 2023543)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p28273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce23dcc7e10f711d76411875ca05f178c1a888178f0e205a816c5330a56192a815c05f074140a602f8535070102be05780ab00590d4619c8350a04f139c01081e4a04b129c36684b8a047126c2625021832a407e0988152a03b065c3f181530e331df438c44bd894e12f280dc5950b2613ca80cc7db1043208c4105017859a0b2c15c89caa02b14ac2ae50139fa61dfa808c6a10d521a32807c4b30c320dc4222494d80d62532806c3a1079a0e02534c56d00f6135c10287ed0e871dbc3a149cf94d20b1c15989ce94d3278415a8a68a01714cc29786b6847306e411c50098fee1bde3ea86f6a00f0b1c4694f79837614ac0f147459ef21d12802c09b04211bbe29085c10512135c0ec86ef0fd9400e5218f34a00313ec2a74fff8b4216742794f35836e01ec1034f2787420f4c1c04f239e6a3c9c1c78f229e6b0e541c48f349ffb11645614ffb88a2112c2278ace9a97352c09581251a8d352e6bd81231a953fe61ca84fb06a1290e3cb86fa94773d4c5218a37059628ea521c2b30572290a7fbc6a90d3e19427facaed15f6120c5794ff38d7a19fa7f8c03d06a53fbe0db8085040d0d4e28083529f3714042b68339036e01ec01e8f9a8f0f1f543c3470d8faa1c327f6c5b50b621ada3d7c50703661ebc3d4880510521cac40981c91fd70b342f14fe989c613943384f558a6a3d527f3c6af0d561aa40ef82a50306085a7f2c58d0636026c1074fe38d820caa7f0c4a70d9212ea7efc5030ada06dc03d8fa9040a1e5c3924fdd9f7e1b3c35b4fdb868612d425983809fb304ac0928dd09faf18fc32386b69fab02141024fd390521d3a7e8cfd103ee07c47004fd19d1207b47184fcf9f9e141c2818f309f9f392427f8e4a9f9b0394205428b86320a2a36fc6df0f013d1618a8f449f970a3c7aa4fc9827e04ec1dc4fc78ee23f1641c87449f871f647e0c8310e293efe331866109e53ef62ba85a483cb06ec0f24f5583763d52012c57707760edc012866709e53eee28586450ab93ee609984629f6f16342d74fb58b1a073c1084fb38cce101c23d4fab894e068c7a284bb1f331de43efc7e10fbd3e5e32f813705d53e2618f866d0b261ada7c2c4af093a1312647c4b1063e19bc35b47fd808a0d6a3c5c5d701ca0922385c2c7056a299237ac4fd03911bc6291805506d11bae0f686e7838e1b9603987270dbf20ac37a404b80963c44286850b1e263be47cb8d7a809738dc0fd878b0de23c2427a8f130ad6071c39486e50ffa161471b81fb0f1613d47d58f13038e1cac373870b0e4a1b7c3d486dd0de23c243758f151af601f42b581b3067a322c647867b1e1e103420d8f0b1bb216f40658f891f0a098c025813307fd194e3bf83508c9f194c350864e8f1700d471b46f18de2137c26d878b06763c0c1e683ba8f171bc427a84df09b638dc0fd83bb038e1c9436f878b1f320f341c78f029f633e7c39446f19e261bc477c8d7b0dd63e5a378cd7b00623ad40db801b0dd63c5427a84df09b238dc78981fb0ada071c39287290dbe1b943f287fd1f5e3c3c2068f0b067e16f426b85191e060e643784faf8cf616127d6cf750efd3eae37585390a210d2e19c834a838b06cc0e24fa9836600ec0e54fa78ad616027d2c33906a53e8e2b68580869f0d3c2c28fa18f063e7e40d87fc8dd71bac71b850f1df2010c27a8f9383f6071a39dcf930e753e761ca8ef89f330f041e68f030a3201441b346eb8e5a1bac3c38e370a1e3be4021833909ea0d4a7cbce3700763c540d984f509c2137419c83490a223e647cb8f8f03963b546ec824f01b2092c1718eb500f615b47cdc2070e761b7c3bf83529f330ce427a872d0dd61e1c1a94f97837213d42858e371e2a09640e54f958c3a044c15047958f2a3e4e414877e8e27169c1f546f1879a0df2081c79510521c92025c0f1001e064408181550e261bc438d804b02dd3e4606580f09f1f141c13181ca9f1b187408984429f17065c0b784b90e3620e43eb4f89836610642068f151e16098c06581cb01e21cac402870a9f0f05bc3e388310e393e16281803b03660cf47c28f1504c6072c39287290dbe1b943ca87e50dfa1ff41d583ad012a02442c285810782121c05b85a71e1e10341f5839f07323c2c7888f030b7a146426b4f85867a104c20c8f0b1e1e117c0a883ad012a3e0e3ca88290df53e0631d86410d6d3dfe38887e11049161e18c81050c0a0a3431b87591072207a2c1c52b052a016c0f344c98b0e13242c14f7d9ee203f27bdc56b0b093dc606b80d503191cc62a78f710e613d4625a85a307ad1cde0de82771ea11bbe37787368f231f543c84f799072201a7bbc8290f293dd636f878a9ee71e2c7b8c8290fdd1e5e414873a8f1b1e343cb4f6f865e0b827b6c6e70f5d1fc628c83668dc31b843f847518dce1d423c6c6e10f193dae3ce87409ebb00dc01a8031005e3d746aa8f631ab53da62c28f678f2a20a43fd4f658d7a16ba399c82b0e653d8e1a0839f06b53d862db855e8f3b1bac3ce4f5f8d8618ca7aecd550a1a356a7adc8290e611c1640687049eb30434088802c9eaf043c085802c9eab017c0f3432d862a0cb27a9c2c5057a0ab45344f5181b217341244f4f95ea112c5734f4d827604fc1de4f4b851e0b6a0e3c1b3038d3d260dd84e5048607a21a6c33906993d1e0198031006a35027a2c1a30655) (q (ReplayFast.packedGroup 6 0x205e40b85e08213042485d42ed85da1d963b287728acb068c82945638ac613642b247058e0a02f286bc4010885435602781d8a1a703bc0c88152a0ff065c83f50d18d320a2a85ad0b502a5433e57a8489135d43363d187dca197073411382a4827304e40798160a193041c0b750c784523e5a862c22905d542fe08490bea187036412250c18226111285fc4ab062e1824114828b0ebe1fb2802c6bf200942f61a3834508f142ee304828aa173007407e47a78e361e9a85bc71702a542d638b876a8e2b122438a50b38dc21f9a843c3c9078e146484383aca16310047c650af812242b63818788a1571ba43a050a98dc21e027fccff90971429e3878775065510c63b781330cb205bc218846082ab0cb40aa90a58e2e1de2851c5a70449428683b8350a13f04e409d802ca13b0a64124471f831a0a6410b47058e0a1c7a84dc1cd0545426636c84c4a12f161484ac7031005424e30a86b6a12316441e345d18ba21ada847c591041d42362a7908b8dc21c9a7a6cf4d07ad42263bc87df0979421e3ce8720a10b00f404a5083835a20a63688828a10304c40aa507f89121afc25d507d8fba202c3eb8fc50b1a3edc0fa881c8c1704c432d82ec89af182c26b507b8d820cb43409079900a1dca7f1c1a31fc541de3978788a0eb028c1e4506b832a41aa839c66f08fd41c6200847ea0a3162c8285055865a415405e506fa09616b238cc719106941b609b865f05d941ae2448fe2a00b401425d50698a560792833c6c10659419629a837ea0c704cc243865908c54186281905f9f5241767d88584a0b7051c337847ca0b3065482bc6cb065941563838778a0a71b341964fe38d9a3f8a828c09d078d413e40585ae9e8b1b347a2504d8cca11f2825c77b102141260d584c4a08f06ac4145045a07612f2821c1a909891c4638887789e8b0b1c7a250418a8a40fe2c585aea07b12ec81dc7df101d40e62c88210a0473db43c2500d8cb21182802c6811ff320143ec4fe3865a1de47eac7df09753ee63a187229f5f041c0964fab8fd21f5a7c7c6e90e413e2e0b787ea94d3141481749cf822618747c68403054a0394125483f891212e241ec76d0fc520ee07285d70495194e282865290730d148064837836e29a2418c4a71f150d3e19c834e8ddf06d437747af84be1eba375c0350dd5161e15c8586905f13fc7d7482b862a3eaa414c4af2045208e01b8ff8903b0c6c802481ba02e273a406c3151fc50d4e19c83528fe315cc7ea47e189523ee23eac33b0fe11f2601f8f8e8deb06cc37a4025868a00920e1c1b30385083e18d820e840f06dc1034205836e08121d7c33d075d12ee25384ba86c70cec1b1436986760da2146c319051907660da81d883af06d40eb41db836a076a108c31b04210eae19e83aa839306cc0e441cb8366072a11ec1b9047908ee0dc823a86570c541954329862a0ca2193c315064d1df6020834c87fb0cfc1fe436586760d921b3c33b06cd0dae19d836a87f30cfc1fc43fb867e0fea231c4a908c50f1e25683c68e371df438d477b8efa1dea3b6c77d0ed91d7e3be875e8e9b1df43a6416f8fc205ba38bc7e10e2d1e963f087a48edf1f843e447078fc21c1a388c7e10e21003e3b7800e8e5f1dbc39747038ede1c0a37cc76f0df11ba63ea86e88fa31f543e847c38faa1f0a380c7d50e01202e406880a8f4720343d14749901a1d223abc8230ead1ed641187b4900b20c441747c790621f1a3b2c8310ec91d5641887548fd320e43f446ed90721bb23e2c8390f891ece41c87b28f4320e43d0476390721d8a3acc8390eb1182e402860a902b201440a47cf900a1f3a3e0c8050f811d8640287608f9b206c3e6479990361e6237ec81b0df91ef641587bc8fcb20a43f246dd90521b723d4c8290f511a7641d869c8fdb20fc34e47eb907a1a723f4c8370d39182e40e860a89af1fa426b47e78fce135a3f2c7e509ad1c8e3f684d68e431fac26b416f8e4205ba38fc71f02dd1c6e391816e8ddb1c6c0b7400f8dda003a374c6e9001d1b8e371800e8dbb1b740074715832e129c25d87d910621c540988153105e196c33f87d710721d8c12d82eb862e0baa176c31705d911862548460886b12ac21a4437895610da1e5c4ad07950f2625683c887530cf41d443ad867a0eb21d3c33d074d0ffe19f83fe8973129c25c5025834640927e5c5351f9540de3668f449fdf15cc7f74fc9868a3f227e6c5d71f993ea62818fa89f0b06a47c24f97862e3e5a378c33b0de11ff61a087fc9f6712c47d942178646085a1ebc4b507ad0d6e1a0835a88ef12c423b43bf868a0efa1dcc34507710ede1a283b6853f0c8414f42a386420a8a152c32105490bde18f82f683cf06ec0f341e38376078a0f4c1bb03d109160de8244849306f4124440b868e102a0f0c1bb03c10dfe1a1837e888f12cc223444589661112221c4b308850a8619082a0849b06f41264247837a091a125c1bd04950e061a1838086fb0d0c1be437986860de21bdc34306f50eee1a283ba877b0d141de443f896610fa220c4b30881131625784c488ff12c423f447b896211ea23cc4b108f111f6258847c9e9b0d147a65029868640a27c6c4b31f191e2e0de878a9f2b0c847ca45838376160a81ac12d0fb61c3e411870e8e3b1c740b750338a161574818c4e50bf91d3e11c874f1052204c2f147399046) (ReplayFast.packedGroup 6 0x34ce7cf8b7c99b30eb404a84871ef52df67bd856b16f932ee28c854c8f1b1e341d54be18e821c04898422b86420c7416f4203840630141154bc78192032c5e3913f17c1328603d8c328dbf00dc1a886df00e51f567ba87d498e315cc7dc8fee97171cec1a8422b971608ac3dbc7b709fa13ec5e747b7997614245f9422b971608ac10147a38f461eda630c31f064203641264c17820e43747bf812c97b7169c2a64b1fa232270211bc61f14760b6c63e423589d617f2115c22b046a093c69c8237163e2fcc12c8c70963f093c69c85db06420c7458f8bc704aa44545e54b1f849e34e460b82592176318211bcbcf04b2316a11acc1706460c7411a8ca119762f3c28c8051071e07ec01a81c90e5a1c9c37b86e100e6428c2a642358456305c8508cd9046a2f540fd90da846b336411a90bb17ed08d666c83870a3216fc0dc833906420c8c11b8051006e07840f1801b09c62f042b682350e422f6c3c88b1f077508de0fd823699b3305c66c8bf31a660e245b391511f5142868a990a118e1454e8a990a1863e0c84191915703c108de021838721420722115c31f06420c8c115823722a645548abc01d049a13940f1515586420c8c0f05153982e316c6308bc72177010c0fd90ba9a730c7c1908323048e0914272801d03d1313e18f8321198a44cc62d4237863e0c8465d8bf31a7234cc638833900861734123824f03961cb43c38ff116cd08ae60b8321064606e411b8cbb19b22fcc699833907122d9c1a5877f0f121cbc7d4822b03c6144c3f2856d189d2c7e1e0836694c701ec04847d58efe0d42115c31f064208bc1158a62846f305c1908323163e07ec0f081e3179e2f545fb80490036138c2898037072a2f0411a8bdb07760f043ea8f750efe0d2a11ac56d067206e418f8321010a0d443bf87e50dba08dc11a8a62963f305c58f8ca117aa436e1ca9104963f436c5e78bf7006e2c7c28c838f00a20cec0dc8313178215b48a987f70e4215342a785c50b86170436185a90fd61ee41a8877f1eea43ac1b45153806e0e3c3c38350a2a31cb43c3834aa1b714641c78051006a436c0e387250e4e3dd437083690a9e114465850db806a42ee19d910310452e2e1018b8b06460c8426c81e2a16742cc2a74c898ada1f92611cc231907436c5714c57849e0b5a611c42b08a23d3a601c4e307752e2e1018c17063e1a9c19086b506460c74611835b07060e7c0f081e31856012400e84e50a261944126881b18ae320c6468b8b191242ec2e28c02971710540928b8a98070da43c78f6d024a2e2c20a8c031911453e1fe914d9eda1e3a846c4fd211a1bd288fc44b162542ee641842d19112576228845712b9257e4af844b12c930ae35383210d6a0c746154c9d895a028c0b74c2b85be0b5c2fa8648984f1cb40e34c2386420c8c00881e08e270f0405b8712983b1ba43964c1786420c8c29a805f03d1302e6058c171a4618a468b4c178c5e18ac69c4c0b991a32543138c9c980b0c841918f78977b156c3244b7d80fa42ec04a4203a29a302c88f8b7d0406308c59cc50d073e1ff2101cbbd09fa2ce43958815229a302c88f8b7d0406093c20f8c2b183a301460b4b39977a2ce4101824f1f52309a8a6cbbd00861424101824f22373e9488d8788a2970e141a851498b6e0f9a8a3c07d0e5a1c0404a51458a320d8a8a1c0850ae60eb28a0c07d0129305e31385e2980b16fc60b8c04a27f0c7c190913d81ca175c1264c17863e0c842dc85bd049a039460b513ba25a024289cc323063a444a89bc8070b5d44d63a687ec9fd716fc06482b504723f4c4098feaa2671734123513180f60252897c56d1e6944b637e8728a25716fc51a512987260d42893c61f05b544961c78519224301441b451118d4e1ad4328510d8086439a885c52906fd301e2e28c0381a60ff251aca350391080e190831d180e080c602910b146e2704163910c946b178c509c8150e55080e5de8321063a44441908c070646284c18f8a35177a448459c8c27180600ec7d4820304021cb439487011f3e0c7c18e8585012a448e339814b0621445688a82d8a24344846158507177944865de8509223e302c20f8b7ca23f049460e4c0786420c7416b8c06a23b141c2df88198bc6206488dc72f0395428e05b90a2a22716dc1124c07a2260c746039119856a0acc4e1511786420c7416b51158d4e1ad43245113977a442c6028321063a4446128910ca21f17c4188510d85ae301a885c31f0642091c86185cd16fa30ac1318bbca1d711448755109862e196c3f451078eb21dc282ac6cb033e4152882c0430696440e83b81c68ba317542e846818cb61a02880c6a1088943fe2d7853907413f567ea87eaa123028c84850fd8722400287dc19d025a1c3c3ed84bca1f3051c337847aa1ef1b3c2f8864c814f1b5432640a5814a029c01650f5893a43ce36a9042a1e304c432d82eaa1df186c15250ed8d7e120c25d41a1834212f2875c1070c0610d2874c75d0ecd439e2848350a1cb120c57750e38b1616b27fec2b9020a18141464ffb9ff63c6c3158f429ff7189c3178f1e96173fec7fe8b0aa1bf115486f503f8a8640fa870c113088d437e2258457158943763018632a1b7115c7a740df81c6037c0c650d9880210fa536c105020e29b285dc487075942760cd86c1057a0caa829c31f027a06327a4cf492139))) (q (q (ReplayFast.packedGroup 6 0xce4580862d0c46108462084e50ade0d741d0917c8adf2cac7ad8099094a2c0c67181b50fca15cc2b785710fda1d347ed804903ea15340398fe503ad30a627d84cf0a361464581803d096612d47d28785102a178433d8bf5985240a466f4b03896612d4617902919c52c0601e84fb067212cc2588bf519f63e943bf8f77184a10841a38fcd18f606e43f2856b1a7d0e9625784b3096a0e94581844b1601310625984b122f5309625984b109a616e47bf917b1a1d2fd601e84fb1f4a1e1440a8bf50841305606c824a97eb13ec25984b1068e3f3406d840b0b7217842f1867b17f6096463a4b7d869a026425984b119de34c403e84f900622df465c8bf51a0a0d1c7e68c6f1a2a16fc1c88627205e09645f84bf599de0d3403e803116fa0fcc2104bb3816e169c1f64b7d813234c427c86a50d66105468286491a2a189c1cb87e1067a12bc25984b1096a2ca42168cd7205230840da804f03ea153c3f786dd07ea447a594c4b315cd1f8625984b50a3614643cecc212052335a1a6c17903020d345d78b9f02c22edc03e809909ee15ac3ce8ba508262e5401e8fa50efe1e243c18f770e0633623cec56b067a117c7bf879f0f363ddc3a18f6d0efe1fec1ff8ff117122e542878b850b9a026427b86a50d6644bc7bd82e30ce609d412385fd06220b4c328434d8132107c20b8b29069a15b43f08b6b05c63cd47cd8741195e32a465c879d1efd1f862b684f700f606dc20b841f0fc22ecc6738ca918ca171401e8fa50efe1e243d48b7c97672ecc657845f1efe1e6c7b683ff18bd2ece01e8fa50efe1e243c18f770e0634ca3f0cd1519720e443f08bf096fb105c673833f19d612cc25a80d307fa003c2168ccd2052013c60a4b6b8b9a036413b824a965330dc6208c4d09f600f47d2877f0f121e0c7bb87031f3e2df462947e189ee07ec882434d895e12cc2588cf71a5e3484686845f15c2112c5754099813246ac65f8b6b007a46a45fa8509069a2ecc20b8d091a363e941c991050efe1e243d4872f07fe446c63982c10e6e325c1478c24869b049468d4121a0460ffa04cd1ab197e2dac01e91a9234a0d343c4872f235e34ac20e8bb3013203bc8a88bf4813346ac65f8b6b007a469404c834d0f121c0c8a0409999e602648ce8d0882331e24381809481332dac628807b036e46ac65f803d067246a459484a5235e34ac20e8bb31a36048408c80cb1a6e0d4c3bf87890dba1c0c03d803d1f36025404881370cbe1f8404c8f86a35f2dac628807b234a46ac65f803d069a1e243818d370a0215b404a8487069d46968d591a5197d46b689890ad06a546ae8d48d1b083e04945d951a380aa148c1b34c25a3463092641c4af0966320a80cd0190c6d46a68d484af0966469c68d51a98d4a12bc25986b31a3619247a751a788a2115c5715035820e067422586bf206a12e28d2c3931a35468e0f68bf4a34329544c1848514a5467e8cc8420a33b12cc25884b507720edc01184eb0815466e2e6824aa33312cc2589176a32f010c8818fa4a11f028c8475195896612c4570848315d1464e1518246a323065c8c7d1870975463606585bd1f1d462e365858b033e4626827832aa30f40ec2d751858d960ca2827d04f0eed460e4069079a0f219fa8c0c395071e32d4669837b06f245fe00884d906b545f630f84af0966115c585517b81b6102a8bcc28f05ad297e2288a5ea2ef0d1c7e65175843e0b828b9c32f05b52d4e5a990291675127e368849f208545c621b838f0c6d2c6e2b58501163545be12d8f96a0cb017c832495fa15215324aec95d12bd45b602a81d6a2d714ac8ac4f7f80fa3dfa8b4c2e3225d459e294837ca2cb45341fc51638c4e116a8b0d08b038d1c4e2b5915d22be1c4c2c0515f80fa0242068c33f01a201e436e515d80fa15ac1d5515b8a320e3c0288366a2b30a3c0f351578a3643528aac519071e153a8a9c28f0491438630e90e0a1bb136c26c83cd06fa3da600d83ba96db01f42b58f6907552cf659f9153167a105c5ab4b3d8a12010c86e8251168a2db42e2850900860ce410181b5167a3e943c187871f3e15b42c081c70e42169c0f785131f762d9a8a9c41716ae034c2e28b5d0a12010c0e587250e5a1ea43c383fd089e0d428a8c5092237010c0e5511996662d240408b3f165a095c88ac5090086446a86ec72d0f0e3e9286dc5070b7e072485dc2391fa61c92851d0670dda1dc20aac19502a90ffe06985c507fd209e3bd8826a14320543ff4fb98d8e3e4631988270ef60caa658c6c706551c2636e870881032ccc11380810a12141c6278cc504e209dc63e8b91024e32c2630c4e509ba158258dcfa51f421602386c35120460ff2040cfb9165a02040938b5c81032d247dc8c610101118e25583fc81032cb41018043227e06d458d8b57168a118c5b8826301021f22231c31f064217341388246810316f4065833f040606d418987250e5a1cac3d4870d102a0ff41ff8f910bc617942288603020e1964243813303221aec31b8825009e1dbc0b786dd0102118a7dcc31f064209cc8614c6184060c7c19081ef1692010c7dc873718c2430c2dc824f04de1bd4395881516e22d1431485e29f732cb45a48fb90086080c0f786f50e5a1e1c7f7c33910453ee618f8321049e098c12385cd16e133667cf8cd89f6315b44174f7f88be0eb269ccfb10b01) (ReplayFast.packedGroup 6 0x2f220fcc571067605e40c084b1096a14e40fc8413158a2d8468080a1007203a420c81611a2a0544316845f19d60ee46248075036e02544d489a506c21bea22fc45f13512b1629c81f9083e0494594470d896612c459d462d8966269a0fcc5390c5a02845b081f90a7218b4594841701422b1427d857116362d0c5ad8b370b8a034c21680430e191d362168c0683f314e43168b290ae22c6c0508ac50e9a1cdc1478b6109f6131c59b8b47008607e4317834d21f92e7e1388248970b095c5f54b3b890a2b82598c5cb08152c1e25784b507d918b62b8835d0a720e8456281250c592b1665a81250a7202845a648238b9a17f23f0c27b1edd1d3660f853916760494050465d865e45e2311c4b3096a188a2b8c539166204942b8456f806a1d32263c4c703f61972263cb07024a131a268c28f049200748ac44c78a32146c26385391652197401a87e11606309c26887871046107c2b747e18a72197401a8ac516522c1c26384cf09a2189c5c288230ade071c39588150fce1f825c2c4c722052df60fd81c89663028459847e188361f825a9c4b3096a32148148c08966312cc25a8b528cbb12cc25a865c96571be43c94a5f88ae297a594c0a116612c765d2917717112c6e1c5838719691c860db84f719110466853812c814302845bd8721014202645e2811917e22c6c5e9841517ca2fac58e841f18012c7627b86270b7a3ec485087e696372fac3d38c01007a15b403d84f707220d3c1a88f9b0efe1e2417187a90e062dac04a8bc9090e0ffc20b8be482332f142b6807b09ee106c5e9803d17d60e441a7867302312c1e28d85190ae12c0685490008fcf19ec2f047a786723ec47d08ff08e4302845fd45e38b7a178a050c0a101321c843d38bb7158a1f9c8ce8d0c958b12cc25a851b0a322fd23f3cac509fa06cc25884b50fce159c1db4ac580761c943a64a35804603f23f3c33f0f2e1f9479a85c50b7a0b8c63a8b6b1a7d1bae02786ea8f4f1c8401d809909fa1d342b684af096a1cb439487011f3e298c5d985808e4302845c28099007613f40d984b1096a46741dc83b7188a006c2b384e3067e3f6c61c85190e421c9439687e50f0e16f47d28c55083e30da390c03b0e990e9606c80fc869b42a41a84119895e12c4251814b02323e92050c34d0142104404c87e7146a106c39083a50ad61e9c04c84f7082206cc3a6833d0e4a1cb43c38fa5195e33242b785bd0fc928d61a6841d01411f9e3d383a517be10742088ce7013213dc3f386a50d6609e4197864905c11f9e67d85bd0132321c0fc862904be28d20ebc51b009e07d40eb47a7807600f420d8bd28e9b13f47c943a581321a9425784b30d66107469f8649074a3482390c4b3096a2f4c6008be517be2f1419c84fb007a16f47d281b70ae61dfc3f2865d8a361464311cbbf20522f621fbc1a30d9a0cac7cc9024875742b41a840a1869a02845d583ab172a02641c3835d07ee187c3138bbb081e2e942168c8287ef2e5401e809909f60d443c086e10f4e12bc25a85490b4e0e841f343ab81321a94359841917762eac3248627081a2ca42168ba4874b189c7a740a1973e0d3404c8b9b0c4602845ca8bb7096a12cc8148b81009e07d4018840d174a06d403e833d0f4e13dc2b583a50e4a071c5bd43a58dba0fdc3f240a1973e0e945db834d173e188c25a84b3173640a45c081b501321e9c01e84fb1f4a1e1c19e87210cba0e5425a84b3173640a45c081b50f4e00f427d8fa50f0e0cf4390877f1eee01f41d58b1b096a12cc5cd902917021e9c58e84a50b5216ac05081ef16f502863c086e10efe3d6c2a786010fd61e941e480a10146075a311c0990d4a12bc25986b309622eac3a68b9508322eec32486270c451d3604c8bab00fa13ec01e839106a21dfc7bb83ad074b15ac5db434d82f206041a683a5175e05843a647a7896612d428d8519170240a45cd474d9776026435284af0d662eac32486270fce18964d7848515e90e961a68b7d074a1d3431284150d4a1acc32487a7095e12cc7a747e789622bba3d3c4b11a02117c577462596fa0d341d2874d082a026425984b10f4e1f9c31386251a02117c562819d15c212f40ce82a70fb61c3c7d74ac5895e12c457547e7895e12c46938d0f08be2bac25984b108922b823d3c7a70c52189c64847a79a4e18bc64f474d813233ec3d3874d0c4e33aa3d3c6a50d6619223a6c09919d61054673874d072e12bc2598acf08962b123a6c4b30732333437ac42d15cd0fd63d383c686c30fd41b086dc8adf12cc25a851b0a32303c8148ca4874b2df41a680990d4a12cc35984b50c9215bc6548cc9196a189c3a68c0f0dea117c1d28caf07060e2c6208ca509ca0de237ac6f519690e9628d81b50c4e13e419e845f195e31041d285b90fce1b842a781ef17a51d366648cb50c4e13e419e84b3096212d48148ca50a321bd422f8caf068e3f346208c5f074a16e40dc87e51026178c12c8bd28deb12bc25984b10c47447c583456f869a2df404c84fb007a3e943c4872f0ade188c313874d17d607bc37a8259233e31aa3a6c099096612d460f9029074218b62b8862d03f62faa316c051070e13ec25784b507d202dc36f462398522c022b8c4b3096a307c8148cd28adf02642b7851b0a322c0a2b7c0991a4e0e4401e84fb1f4a1dfc7bb8cfb184a1e0437087890df2)) (q (ReplayFast.packedGroup 6 0x48dc0fe81f103ee382a91bd2351bfe07d471d523583f607b474652338a0213ec732523189fa140c2848f2ca45f14bc0f2508d8a3607bc846522d806e29a2915cd1b1ced48660f692188bcb16fc2f252299c8e07d470052278b7a1792912c545209d488e71b81ed1d15463e364918ea443115c55c521f93de115c4f6521d88aa1164506521b8a8e151457c4e759cea07d40fd8dfa9ceb38740f68e74a433013c37252179b3a048c71b46e5806a1b940e44de39bc6048c77c5215808229a284bc56d00f6425c04852138a023f3a4c7c19b131d461e3649186a09f1b2c8279058a19b4334848521183360b2c8f2498f833a263a907d1030a82461a906c5410b5d482e2849104a4131b2c2d6520783461b3425e8f990ac9481682590569f231b1c30282b31f21480e1a18341074148060728426907b41fc41e860a8fdb435c251476d8aea0f3c1db475f862e181415782290fda1d7c3b6816598ea059417551ff892e1a328fdc5df23f642728fec4591e4547ee4138634a3f320ec87051f780aa076241fc6bb08ae20fa08cc451023147d63018f8aa3e705cc2624aa78d8e2a9a497c19b032224ba8f8c1a30979024e36286030892024a249c4930d190dae02a836aa3df1afc6394f3787123cda8f6c83b1f1946d635891b517e928c62258a30945f115c2288a2e81b7036c21051eb90762dac21151e98ada0d3a223c6ab0d62111a553c6bb154d467e01d919ea3cf3c0c78883871df11a062448680a3cb1b2c19551e3813e1b728f0c45708b2239a8efc8eb08aa2482276c4e909da1692587c485151d2c26587845708a22c22716cda304b638b28eec5cd0491476e36286c71545373612c8dcc8dcf00d437351d9806a1b940e151d7880a110a523ca4d1492120c5234eeb9dd639628eac52d06f1437e26c91d49617437c5854639a36218e24c7c191131d046608381189e4f3c9c29683a0a3ab136c2d251d3890e2baa8e8c5010dbd473e2ba83ba82d7180c1af816b086d235e0de88d71ffa23028b8c2cb22e14736099816e94a7120c5294d2f9a5e18d28d9c49923652ef635186b11779472e3d28778a39314942af51c789ca13ac2d25171820e180c22c819b0d8e20343ba87b5104245c2804c19106561dd43bc870f0e2e40228e2c2bd14b132760988c9ca38744243b851c185420a7c08781e4a37f0a940bd82f6a37b06ec0de829ea377064425c87db0fb21c3c7e09009a01204b28dcc5250ab942d68788131216946de01a86e50add46d61b6840297eb167c5fa51b3880e319208cc19b01de04628d8c347068610fa8d7c1bd068e175c27951ab84b6389a8d4c05d0549469632f813708c1467e28181c6a2fb04946c846399eb2111231ac6390d2218d2201c403087d45b62018f8c9ff32ad422c8af4888f11fc0bd84468e331964099867f0e32054a340cff90d013dfe1658f7ea2b31d7414540b58046007405a512d82260a9280ec6a30d6219226cdd01d097530de61b8d9b225a399a8abc44b140544b612d82631c5544a60b8847aa23f069461243f789120fda88dc49b0851441e0828c74a2071b2425e4d9b986e368261ccc391b3505ae0b583c8a1fb010c7d250db8c0a0ae431b50c186aa17ec28850ad8cea1fa21b5c52306d542a606583fca14f00d42b7838f00a21b9284cc11305454226291916c8b0f11642c350679b5209646da4eeb9bde095c7754feb81c23faa817c195101940963e38772a03300ec531912d038d040e08183aca01305940a94d7584b235d238ac6bf0e292c3e58a844b161d395602d81e69c4b096c6c94d9b9caa366c12d8e24a00320ec15240978d8a025a7fec14705ed3fc602f81e49c9b016c7264faf8d8e066c7d74f358d561a8c79a4feb85de092a319c6bb0bbe18ca7edc605020a3e2a7e6c6c5033a115c25e4fc79b223ed612d8dfc8e6b1cd43c886f09c9b0a540f34e419c9a0e341c98e409e9f068c7a74e4d9c860e247264faf9ffa441c1954f7f83363dfa7c9c35f086d3e1e00090ad06953dfe22b8f4e9ef703641244f4f8d9a3d2684490369e8340240394f3589361a326e3c6291e8134de24e83ec9a67037c205409788a6024e80c84bc8003025c00080929a5f20844044d2b81ba0922690c519106d257e4af83509a37032422f4d0d903e18ca684c4dd09b20a3c8ac801d0499194e19c865298e30cf46384d0184c23faa60bc451182d0d3e280834e903b067c40e4b3d81022cf23f3c4ff0fcd33ee01e914a99ef096486d4cf380b63d225bec4fd16f933ae01d81c699cf00f47d24cdf84fa445a66cc5011ef5327618d8c9c999b0c6c7da4cbf83ea455a654c19520cd325e19c8ff08fe306dc3f847c983661f22644c07b0ada0812643c5052251321630e90c09907149429386b698eb18141454c73897643341e44c65827e11ea629c05d06f531460bd817302c13126296837c988b01640c643cb814616441e5481d864e3f1c40e4c4185a2078a61ccc3904b2095c6f44c399b8e098c7724c37986e3bc41318dca986f096412b8df69853080c0f781eb19292cf659e8b48984f17441254c25896a02a40c64c09833604b2603c913089624825fdc22904d12fd62cd84f290571b344154bdf813a162c1e44bc5835a42625dbc5a707dd2ece044846d07792cee35186ab0d192c6e3678648958b17d4327445f8b7e08e21b0c26304b6) (ReplayFast.packedGroup 6 0x2f3c1018321222e31f40f58285138108de5e7831f06420c7462d8c4f0102430c123803b172216e4131823710312fc6061831f064244f412282731956032c5c84baf8b823e2a5b2c56d0b091d4e28d828503e6153c3f78f5b1fa6076400382388cfb42548984633836e01ec36e4515836a3e3a157c2af17e10fbe25984b507360512157cb65007619f469885070a2a0abc67783ef038e1cb43c3863319721d4c1a846338076071c39281b3096212d41db919d0772159c26d8d0500260cfc1ad87e5073e131c04c43ef807618cc1f78cb90a1a12c425a83b900263d8a1f7cc4d00f6141c01d875307de1e76857834a87df12d401d8633095e1e72157c67d1a62141c5b2803b095e12d403e82af0c6607b4610852b07de32e43a9834b0f121c0c048879d816e1d7e2db83ec87df14341cf8f60855f01f419e875f007606cc25784b5038e1e74392872d19721b7437b82af175e02842868c6f016e0fba637c07307061ff233ec75f0cf91e76284875322091d7e25984b5009e01443ce4759885a449233ecb65189a01ec3ac8cb90826341419f875f055e19f23afc03b036612bc25a86e90dc61cb437e856f012202dc04c83ef8b6e0e7c1f74759807614243a991050c6607b40fb8c21192614ac2db8fba8ea70e0c25984b5072a0e2404c814519ad19f620f8bae855f032c06482ae8c6702640f781f91a62145431982631032189c68a463381422d9228ac5bf0b7a0abe63791991a09099e2848393220905a627e81fb0ade422c8aa4165855e08a4302865b0d76177c0b28753103e20b45fd82670c6618c433e84f70eb21d9c17581690ebe16a428a81fb007e071c39386e108b215323acc2290eba441a0b2c7590ec605927ccc1a11f324792966c611087d4b2e2f985e909e54b2619185a10d6d4b1e1978e36828b14a41bc4143828a050a962c47309194b0e4cf80ef14914b0633384f3076211f295fc5c90b96319241ac8350ef60cb2413c8270c61050e0a1802ca57b429419552bb82fa11fa839c14720e5199e333866b09e54ae62008aeaa29b45341b252a58a0a4a9295bc5270c2a13ca95ac21b1fe14a6e94d92a2a567100456b52b1807a0ea43ca8350a55f12b425480850ae60eba956c6d324ed4aae36a9276a5533dd48a28cd0a5431cb43e8848ca2c74a8439247c38e5a1f0c65984ab094e458a1d4c4ad09520ea2953c41116b1408e8118350a54b0d4481192a38b7a12a425583f8891712a4253848aa54316f425484ab0f520fe294fc4a9095616f494f8352891719ec245529fa0460fe294ecf6d25294a6e3d487baa5331f043c743a7895a12a42b583a6a28b12b42559144875301f41d4529782a2123294ac4a90956032c1fd529387523ddc3e552919eea4492947c05106c94a362e28238a51715ac1d65289806201ca919c0a324654a1e19086130d6d10ee21d8c24a503017c94345518aaa15442794dc5a502098c12c8dc4a50f14d41be52858c321112941c38d18714a066cc825b1c45206628388188b9f174c2e786b6a4ff14ac0f3494b929601ac4f245c78b92171c35b503981e603dc0574c91814640e2646cc91191a06327a4c6cb03463d2293ec60f0c1a13ca93dc60308a218da93cc6130226426422182a505a220ea93bc6110c9149d68228fb68e231c448f252738aa649ca0d0c6c9034149ce2ac8fbea4e31994666c6cf0d191d167db8745199949be34c85ae9c4b350412d8d509c233894708526d84062f9c0f78d16a4d73b5478a82591c6d42fe308844485530aa485f526986f2475479bc5310d6d113679b8f2882d711340b552678daa1312697c5411a5e4832598c4291662108a02cc05906f549960cf832ca41b1b0c90652338b2242449198210a26b12b418d8591226a08420b5c58b0d8615042d78809101e1ed43d2816aa0f31b0483c909ca4c715dc1db52618d3e1aa432651eda3da3e52907c6c3241d40060898c851f1a3fc4800525f8c3e0b7292ec5f11635496e2aa85511f7d48e6847909124671e943a541f983f20262837c6cb20de0ca260ec1b303da013c60e81c2a3231b248c852038d921afc5554cfb8a0233ea679c0dd19e5476e2849232954f1b14553492f833224ba8d9c6c323b5441e15c91068807185420150758b2241d2643c037190d2df601a8b7ca30f199c8d950998c3a42627f8c5351fe110c6254843087eb12b41fa471f86461c7a793d2031e4d31268c39102980f0f4c6244aefa4720b341638a948c4b1894577490f980e115c228890e8a4b1494286855ea43f28342288a00a43b0db46424f2b82f611ea239c7cd0f05076e04484730291015602a81da9d2b3a5472281ef1e553a8690e921e9c1338240fd81ed1d41496629781e2953f112c54f525788962a3281ec2b514cd16b6364903d0b5920c60518830a4ab275c16589eea2af115c8ab5209a4124792929c56b0ada3aca928c9d7105627b2927c4fd071e0144372524d84e20a92925c9d905662732924d24b249238f2925d24903da3a3a924c1f703e238328a8c9d9105627e2751d1511d4607b4732515183f64542923d20920ad49160d1819712dd48268259208a487356c0f68d68a48307dc0f68e90a47f07c47074f8f80aa3e3a91ecd5b03ea353a704ce5f03ea382291dc44b13e948e64fe82cb13b1454670681f51cc941de8a89077221948de27e8f429c17)))) (q (q (q (ReplayFast.packedGroup 6 0xf7410d888a9cc70fb46e4888888c3148c8fb442f885e1182495d23d03f6490a391c4ef09be0d041a384230e461082469c21911a5231e015834100320d1c21184210bea03f2453c92b114e231c38a891e9c53398c71482551c711c8e07c85fc88a7114c90740278c2246c2010c02b0042009c00c87229b93168c1a1834501660f5a6e3c13f217937160598f509a63184c14f902d2381156e2ad92ac9a2f345c4fc4d2388b2115c5244d1d857e3d3a68bc97307ee27fa68ac489032e4012267cdc5099d272e15e82ad139534466f98d9d04b23722682c69f0bb12a8e30990f6846b136c11a4a9f953e2a8a67ec10d180533be30891d699bf1ac4351865099af48c48ed8e4909ee391a662ce590c523972660cdc71e79217e36b885e99731a84221497b92f2115c4bd4caba2ae487a650c9f908ae27f2649c6110c3a0b7263ecc97007a42ba1dfc4e3077d31be30982a498d311942514c5b894611942134c4f84f203f2626ca9108922a324afc03d09f6146c4af4c479c76189c71f4c3382260e02610c2091fe130766ad81511b41300e308844297e33eb488647c58096157478841678f8a059c2304be7a59649da5f0c5450d92115493a4bafa0763eda3d1c60308a2041c2c5809d078e1e8c21a47538b7e09543a94ba78c3a44b2580c39516023fba267c4cf1c952e465f0912e821308a486390e90211074e0e9902896bb45948924b27865e0892383c2170449152e1e68c5287d30fa411183e688bf0f349404313810e0f441dc42e788d6498a142c5b70ac507562958f60838b43741e6835b0022004c601837c83870f341be418980a20e34216914d07f502f604e8195062a12b48f2918b0ef247343bb880b0ef21e9438386cb033e438c2c5809d09ee0f1c05e856b011a16147b3928a812b47e47ca405383f6429a004cb5d03863474623807b17ce002401d80950e5a1c0404780b70e4e1b842818053040606140c4817702fe0c84191831d044a169c2db8d170a36152c30f82d9147632320e1cc4700f62f9c004803b012a1cb4380808f016e0c8c18e911324d902565f38d1d00a6080c0c2818902ee05fc190831d0386467c69181eb24da323432282d8801334745ae8be70a061abc0048053063a0c7c0a583110d4e1a340e28d110ce606140c4817702fe0c840a8905f174e430c04a8c688387070c7d441c58ada311a004c14b16ba014c18e831f06221a2c6918d1d09fe19cc004800d17ce00ec0e181cb0e562054206922719f9070e029831f06422e42029c05318d244fc0e1827504e610920e1c05318d206140c486a702ee05fc19086b5063a070c13681d48387002420c800c80a72f9c101817702fe06140c4805304f232340f5828504fe348c2838009001a093c0e287251fa6117c069841519f9014e5ae8ba717ce00fc1278b2704060c4c190830d061607b40e187250f2e3474623807b1fbe44bc106805283ab3234326881a8013347418f8321175e348c0048c690b9a2f9c123824f222902561288cdf19190026623856d0a020ce41018b5d007a01ec5f38009029644c437d87010f2e1cb48978c8903aa072a004cc4716ba2f9c03d803d0ada2ebc691850106722c9c1018185063e0624189817702fe0c745f88797225e322417282e7041a07547d4905f0e5a19cc380878706220254048835104f601bc6468285001107560da822f045a1f940ea86dc97e30c7c18e87250ff6072c5b2824f0ce60c425e7c7891f492ebe5f3831f064244541278b9184c609645d390c318d12d262599092967b17441264b258426079221ec43d0701270636187750eee2084405926f0c6d05563608133090e05524c2c09d20a90bb682c813105d91a5634a82ea92db07c40fa8636910b013c27d83950dbd217e169881f8c2619423b0c4e309d6092c8e0472391a6234401646ef8c06442440f927a8dd30b2c8e2457f8d821b1c57e452181a64a3226acb3d1665133e6e28ee104ae379a167c50909fa3bf2144c50109f614147a14287858e2aa211cc4e309b6157211bc4e909c215720e9cf8d1ea9047e6428ff12131033630982a080a700ec0e1872d0e4a1e5c0da8c8905ca0b9c105805304620a2414381d30dd2217c281803b03861ca47cf872d0e02221404881931f4605bc35e87ea80a725b44e880098076070c39287971912082c2b685030e523e7c7e98f5b0e5e06d480c8fa303261af406681d90012014c5d78722819b133c29082390fd603340b7400d863a0c841898203164a06d45e78237049e0c2c1868c3316923304650803b0ada3ea47ef87250e5a08343cb8fd3040e047c66282cf001a31f413c8b910192117c14481d3039e1ba442f8875110a053c1938677238500362b68fa90e4a1e5c10387291f3e1cac3b0872d0e023f4c7ef820b041a140c01d81eb00190b3e5e78b49046e093c01d8ca104060c7c1908c5b227a2fc4655833f183900362b682e505ce16fc1428239001a001c06686ef059e0644047819f1309047e6198cc10ada2d246508bcf046e093c7d487250f2e081c3948f9f0e561d847e982031fbe082c106850300760c340da8b2506260c8418e827504fe09ec62d8b9118fa0b9417380c903d60a1411c84d50b821b74029811f059f05bc3bc87eb059e29ac82b857e859f1b0435d82ce846f08dc5e789c104ae09641288b91198a337c63e49c1846e) (ReplayFast.packedGroup 6 0xf8c1bf84e1002e16dc1ad88e111e6113c79150a7909e01bc47050a5923a24440d58223016e12bc0dd905f208e0cbc3d9820905c2184c36a83e11d46401c45e84ed250e13143248685083a221c1888f4721470b8c5d7d12f0e821c04531491d837606f482f8ba7208e0cbc3d9891d11b2428c11188db0d92246447184bd03ea2eba851d047065e247484ec06b1095247648e905f037606f45d3806b10ae2154845c44b240d2476823832f054e1ecc1118919064e1ddc405908b240e24740fa842ea1270bf407e508ba0be06ec0de8ba720f723ec22588f29243481c48e8921230a41e62a189c0a0bf3f6c823c8ff208d41560358848a08f1ecc0e788b0a07706ec705502d844608dc70548ff837a06ec70584e1171623fa813c2b50582223a803c1bb1ce93f6e19782d6887710ec8b34faf974e0b7a11ec5c5047907ce1018bf303e62f2a673c17f19cd31be0de81bb18dd1a060cb8680885f16342174be1833a2f827ccc66523fd068e0d18f9882331b1c08c45318d9a47c221ec53108793e4e3669202838b0e640e240af803208243d980ae9b37065c6cd46818d7e1a0238cc4870e31194e021865282330b2c08c4f8f83f646da638c1b718e13d160fb92349b8f07ec927483f832220fa6dbc2b31f5d364e15381bd03760ad416688ad171623722c7c58f103931d6460813110c52fee2c69246924f096488e492390c6122446c48d78caa196432d88d6908b1b049328ca9108924660cd819d11b1244611184e109d2244248ac4ab219124461f2855e921f0f7c1f08224921b065483d49038f4a41d242cc1bb10b24b1c480c1f11c0d21660dd81f710b123fe27488fd8b6e157247cc5430b5d23d60dd832f1c1523c60de81bb174e23c4168890e91e306f40dd8ba71716243a476c5f10c9d238e46c844b11a9234e0cd82c70971232e0cf91e4918f17d416b48c58592150c25c48bd837624aa45bcd6303da354a459c183042d226687a82e0910f13c427088988f67221c10d884f00d621e23d0c4871ea11a5634a828a89df051c277476b8b3a085a184c19121e212243b590b50fbe049c184435f86be1e843d983c90d323e4a451c0190be21aa49398b1a913f162c25c40f9889603e2444cad1133e121c56448838a3613f40f7854e90d329244158a3c8eb71224415475583ea381228ac5230a291c8e441885d00de23b2388c037069d13be0de866f05ed137e0cd832689731b2c8c4443783361c4460443478a0a0d421a2c6c921f50d0e367904686830c5409990a2864b184c15143098d7e12e2180c38f086d0ae66c98db704b2370207cc107181100ae3a8823c804f0b041668a588043150c93d4019864a00ac1a08019068e0d14210842301d221a41a3834506820084211802701f21c8c010802706860d1c87083450682108418085db05720c2451d42b986860d1c0108441236203fc2ff802721c20ae445e8a59119608a4277828a8573115c1a18347004211040b9834523621a8426280ff004e438401583410032248c45b82b90842108c2ed80e909be249c2fc80fd11460c04462822918ea13be3ad875517f5137e1a28347068200840138421084613bc26f867304fe17f2437d1590ecd11fe15d882a80430d14010847f122221bc24f90f30e4521be1a2802b068200641a38421084621a613f80fc88ff0d1423f88c708a2240223fc34510d211fc24f872290d343d447e402188960d141a383410842176c22b8915118e17c42fa8dc71232227c48684831e8a0082428c3e707e21c7605483d688ff1144491442f8d9616ba1a2c42f0e3a0d12217c345085e0f8c23f442f885e11fe22788e2885f12041f283d9020e127424d8491120621a447f8851032223e447886bd0cb204cc437809d085e0c5418d88d311110d1647a8027068a3e3c8034345868646c41a28347088205ec354847f0296409c25188b303220d0c8d886b1068a0d1c220818307ae05ec354847f0632009c48088f911e2240c22c84a902661aec32c88e307c60f9447f885110de02747ed50278936009c803c8fd08ae2402802d0d3214a42723e3d07309451c7622588fc88630c542188779195110be254816f0e3a1fac3e3842e9f1f127443448b386860d1c87088b29ecf184c3264f63832a04cc0a94f518cb21b0433f4f45921a246432c90789dab064c85a4021860a00826e4c613014d1d963b290f09a731b040cd918299cf060435b4b8b8c260a7a48fcf770efe339a453c509232d226687a85fc90fb3b5412c8f1489cf00d42818d39038d0c9619284df0682139c1a1887d1ec23c8a446ce9d03da3962445c1fb03ea381a440cb8b191121fe213868b084521f619288e28dbf141436f486f8b1a162c4448dc911e1214e28085811f420d2a192c87d064a0084469902710a62166197922290a70c0c43e82c111310c96437885907ca0f641a18341074214e41928853231623c2429c6cb10a6162c0cd9188864b0c94803887c90df0d0c1a083a10b6e23fa42cc34306820e842db885910fe0084182830706060be4453886e90ff0d0c1a083a10b6e216448f88810d9a47c43f1877b1e8921661a18341074214e44458859043e086c010887f111a3d0e3658fb710221dec731c19b058e479242cc88b10b201ac43f488b8d92222c0ce84bc91171b241a18341074214e42db87dd101616bc2c6858b1cc6)) (q (ReplayFast.packedGroup 6 0x401c3d9831b036206ec03d91ad172244c46068e93045a0b9437d833f23c605ba26bc01f037639cc8d68e9485db06f40dd82ed1c1e095c74342ed837a06ec1318fb485b301a419788d100d23f6c0dd81bd174e0a9c00f87b303360c9c3b88fc519220b64482806b00e221541ee88e485b31ecc00f8069054e066c19387711f8a32447ed8c6f065e082416c82ed01de135c87a890f10d5135e0778069054e066c19387710ec6422c43682fd061e314424c88c3124a120448d865b22de34e2176c1bd0376419c6c842d98f66007c03482a703360c9c3b88fc519221dd43878fdb18de03fc014801701d203f460480f900d643d4227890710ae0f7447342b78f66007c034832f11260a9c0cd83270ee23f14648889b0376191415b888b1d390ade227844b112a0f6445042b1803e01a40108897013f187c0de81bb049e238413c827b0b1e0b0c17682b11bf90086034832f003e027c01082e10fc2093c13c82c2813f007c034832f05c21f8412782790b1d008603482a700420cbc46e82b70ee21d8c3bc81bb037a22ec5d3891309561ecc18d809f00760b84127830d06160bec083819b1f5224b443888c90e5a04c4305870102de026c531409f80d20a9c010832f11ba0adc00f81bb013e381a15bd185064e24a40cf822310b5027e034832f054e007c3d982090eea1dc439c8fc503fe32441cb890b11d60f7404f82248563364470780c90b7e13fc3a7402180d20cbc153801f0376008445682d90d8e0ca4127827904f61dd42c782c30e720bb40ff8e0f0c4e222a010c069065e007c3d982090376008411285a70562093c13c827b0b1e0b0c15b88f109ae381a161c1bd0376353c6b08d43058635b22c7c1bd037638347428db31d4e0b0e06482c30f91135e0de81bb0a063ea439287291fa63e7c7d18e6b2456369a161c5bf21750ade034832f0f66082411283e3214d0ac67b78068813f0f6c04f41d184ae369a04fc7b3109e234447785911039008611181bb037a2e9c034832f054e007c3d982e1061a0c2c17d85bb09ae1b1c19487750ee220847e28c9107c22424010890480d306ec034902d00d2007c0dd809f1bfe0b34377409f80d2007c0de81bb0586027c1588e791cda358c747872303a2007c0dd80690586027c1588e8f0a0639b42b68d63037a39e43d982091f521c9439487971f3e44bc11982b70b1e089411b83031d1a150c452458f837608c473642b78f6606c452c885b10860c0c3f2858f11b90ac615582b70562296418188dc858701a40dd902c813f23fc034801f09e206f427081bb1176027c1108303060e22e411b888f0bfa150c741825905863c7204fc7b3109201a445d801f037a06ec45682c9033e0c9c3638e791ac63a3c40e877505da1a64410825903f618c2034c1bd03762e2c034809f0dc60b1c45646e38606409a176c5030076223c7d4830d06160c0c17d872d0e5222fc43088ad11561c047cf8ca90ee21d8c30582ed016e298a176c7b304120894118c5a71f45027e00f81bb037a2e2c034809f016e41520e8c25704b236ac748841f192e3a2204fc1bb1ac639b403d8dff00763a3c0de8e7910821ecc0d888490446087c11888b9115a1bec38086fd0b1a46143cb872d0ee244bc7d48fc5045a084404f86e280d3007c0de81bb00d207446ff8e791cda358c747803b14c61bec38087970e5a0bb2118c1bb1bfe00ec5318e6c83a301a415582b103a2087c449830d0616237c0dd8e0b043e218c3d9822311b6163429c89111246464446c41d1908e0c0c425406983a20aac3a2883f0376007c6fd807b1c1a06f46fe80b70f6608240d88e0b123a16dc0328069073a0e7c11288591c063f4418182f9067633ec448877f04621b7241fc1f703a11d1600f81bb03ee353a391c77f0f121e5c39782eda25e08a47d441d1803e06ec7478e6d0ada358c6ff803b0f66026c70581fb00de24741cf8e89069e214c35e8744803f007c17d81d104461ecc0e7801f05da1c8c3d9831b037a06ec186830b060622fc466887310ba24bc46f8ba70262026c1938917122a1de2391c1d1058e08846c942ed83a2088400f87b3039e0bb447088b085db0744111909d03a2088c17686ef80d6216a176c01f03a2088c18588450eea20840de81bb05da2e9c36088f308a2180c4b642ed8f66073c82a41d18e46007c3d98209061a0c2c18182fb044a21343d981d1039e0bb415382df07ca135a2ddc7b311b6237c46088dd11aa1634361854309561bba26bc1bb037a2e9c3d9831b11e2248446d88df10c6237446a88d90b1a1b0c46b84ab0c063eac41f42ed854e1ecc0d8861f07ca238445a8841115a22fc43088ab1172129c2b286cd09120fdc32d858d08961dc44868d3905da44242b6857d0b76135a426c7b30412007c181822506160c340e784e109d240ec2ae891111c222d445688bf20d62182391c723123a007c1858303109a01c4467484d8f66401c10681bb1c16073c42682d10f66401c106807111d223ac4328543209d21364578861244a22e2391c91d003e1ecc0e781bb1c1623d4803820d04160c3418582fb04461ecc18d81bd037641545d382d10e46235446f88dd18ea235c2558107125e1aec8fa47238e4601ac42a884d22e2216a48ec4e109d23d82470c1bd03760b445c5401f803e13a40dd81bd20be2e9c48e9047065e42943d98209044a) (ReplayFast.packedGroup 6 0x2ca20cfc19f044e0494425419f844e188c0cf8b8f165221241b0419f826e0abc20e87d5033e30040af8411049e2f945f58b3708362f4c282803d113a223c3a68bd8913b004485c485d826e106c157419f826e0abc20e822704b221740cf474d870a408c3a6485d826e0abc20e841b199214240af84af0962128c3398d3f192e1e0c7cf8b6518a91f560508137055e1074113819f10b9188e16088a9114a04dc15788ab18021f54311841117ca0a9c35284b30d662274326842d0c56280a455c8a9114a04dc15787d504be2c0c44e841b19920e1490548a9914222a40958baa91530974448c12517d51f56153824f026e0abc0c386b3039a0a8c44888a5081e22a412e825116522eac5d28b890b9a092420c801d172a223c284804317360e143ea86f0915322445f5812716f522964528c0104c22dea452c25d04be2eea448c2a70d662284352889d0c9a0a9c3598187039a0a8c4508891049e22944548bc921860be47a948a984be04dc157841b1992482c1c18385028a338a452c8a101d20284452825f16e92296074885c914304dc20e82ae913b349c12f8bea913740ac0f348979616323244acfd30a41224e01b80331729223e25984b5111d224612a82511801223e2948380910f12bc2598b0a90f30b0415e89d690e70e341c48cb490e30bdc188486d8a56157a435c2a915a121963228284828b12cc25a814490c70e5c65a485d81422cda42ac48312ed21360f7920a909319143f046f1885a1bc2356c4b109660d848bb88471749179628382590bc9197e2de85bf17ca46645e4462d8046102a224c9391266120c49a42a988961154563419f96ea09645a14137826e12c40cf8305061e216c8ca82a908963d3a154c863033e0c3c42684b1026e0c1415e885a833f067c24086ad0d4a219442a419f826e12bc25882a910aa0c1c4308625026e218c424819f0c590aa609b886309620c14187885b232a213442e819f8892347209bc4af026e29f417f82fd10a904de257886314aa067c09b8954833f12bc2588aeb0cbe12d456c84b315c6061c35982230436087c5798a2d152227e42c580a30d960aec154918514e21dc47e287630422432c7cb4137895e12d456c809d09622bac09b831710c629542598ae3094a21ac1108a9113f2067c15d832721921de2435c0b7160d21962f8868c90c70c34185885490c32c3c4c646e98dd22a541628a3e90bb439457e485b951e120c54b485993fe120c4fb4857820e43ea42ac4af0962214e4298af715d6121c4d54853909e26c424189a8909f12142448af0909b12bc25887518ea2296a425cb8518d5212625784b12341211e687826317c90d861b08bbb16f609645c4436186c231ec12b8c00908b013c02885709087334c1cc8cb48e1b16f42df8caf2332317a316c70d0c59210616291fa83e730a40f9483f9c5a098c6e6481d9fe2321230ac615021a11023f3c50b0c8a208a3a8ca5314a91d3e6a98d8304b235ca3a2c2631b851cfe308864c8e6b15bc39287270dfb3d6c3708cbf05061bf2099c48702651c8e20084408dfb449c2a7460b820a041c30546ef803e21e2371c58d09711a5602e8c448cf315642a9809e816302c4016413382664034812902e8c2b10fc642861504910186274852b0a520184016466785e60c42318c491098a05cc86b460b8e6a1182296c52d1e6d006600c8be68ba7006496545c580324b022ddc0190ccd163e00c92b6828700640a14551803240e2279c019213d13c600c925a89df006493e44d78032154219fc01923690bb600c8bf4814b006405242e580323ffa16cc01920350b0e00c8fdc856f00647df42b180323d5a0d8c0191eb100b600c802c813f006427940698eea1dc43ae87630d2900ae52f8a58805338946af40218ba6119c205401f80d20084141801f04f63f6a00fc021050601a419782df00420a0c034801f06163f6a00fc069003e06f401481bb002e00ac04f81b1189e36a20d8c61f005206ec00b81b1189e364211ecfb121421f9a0d8c0290376005c493803b189e350a04fc069003e00a40dd8017189e36d2015c01f03760bb401581251d3d00ae30f801f037a06ec0158d611d0a37f473580390ada445483088191cf619ec2de8e81081a39f2015c01f037600ac0928e06805700fc4934021804200ac00f81bb1ad6383401d81bd1d0a01a430f89271d4e1914751402b837606f4034801f0042027c01480170056353c6b081b11a8603f4187815f1ace08f46b6867b04b222a211ec0690c8a22f20d8c01f037606f46b08d4f004201a404f8fdb174e03a412b82c3056e2272015c02100d2007c04f8fdb18de06ec0de8ba7065e0ac416c81b1047a00ec015814b061e3144443841905ca095c83d8e7e85cb06ec6d391ad1b5900ae0dd81bd174e13c401485f106220b8c277840b05ca36a46d38daf225e034c2e2802b0e7d0b9601d81bd0376095c7358b911f36054473d84191d0108f60de81bb1bfa364406482e5221e06ec0de8dfd1bf613c401482e309de44bc205873f1c0a1d4411e42e58376364401c8dfb0296314420c91ad1c0106c603482d90c8a176c7ed8c6f01fe06ec0de8ba7065e007c014801701d203f420e84170be2107c44c814b036206fc01e8e00836301a41978919054e135c0d8832711be238c46c867921f506c603482a7003e1dd43bc875704d2))) (q (q (ReplayFast.packedGroup 6 0x45da425cd1104c6095c77748478912120c4ce48458c9a18341244843a19a41fa40cc4551e9d0d7e1af91368cd70ec433592bb07ad1f9e28490fc8fab02bc10b45d780b6015c0c640e581ca175c8a9475f84b6346a3a6c1b101ee314238fc26320ed1c361dd83b90aee11ea37ac6110ca11a5690b812b024a365a04cc0990d2914b604c852c8dcb026459e46b781324b22359c099184d173e04c85ce8b8f02642e346ad813249a2352c099250d197e04c8c828cbb02647f645d181321742329c09920a5037e04c80de8ae3026438f44c78132402a25ac0991fad0b0e04c82c2896702647c044af81323e22252c0991ef90ff604c8f7086fb026435b418d813206321b0c195257a4082157c0990b9e34ca0fcc4ef0c99067e04c869506f9062e01d80391b2d03c6063814d01e1060627d835082f3189c37a41459f5200ec89d413787060a12050c4e509ba157a04cc0a102560262050c137013305e40a28beb095e12d40c0818b01421d7c04c40a18a12028425784b5098e07ec5be87270dc22f6c1f6418b814212bc25a8cb510860e7c04c83ed03f62df427e85a7030f1c9c3708cba830305e45f580a1016e060465a8843073e371c04c4181828a061c5f54179828a2fac25784b50316028425784b5098e21140fd8b7d09fa1b9439380b70dc22edc2a64145896612d41c18145230202620a2c38303f104de1b08179028a067c1fe84a5014204dc15781250ae209f40c04571814204dc1578b7b1776106432944a5814212bc259802a8303106c2b88c00828b05e41b083fd014212bc259802b02f20d8413c84a5095e0ff425985db084e05140c08caa894b129409b82af082212cc257840d1126067c0508125172a469c5344653a0ee2e52311c32f05bd12c626e855c894b16fc2de84a5024a12cc2588b1c894b04dc157841104de319a1fec61f033e02841fe8645094a00d41cf8623030e1c3440c4623814215c683b8cc8894b067c0508c010cbe12945bd922d10ba2f4a252c65f033e028490a839f17a50ff635286b30c9204943a64361833e1a9435981f9110e19242fa836087df112c5404361814212bc2598a45089629220fcc4af096a45220cfc4af096a0e0c1cb818ba29202620bcc7d502f1061e0509076830307ec1cf809882f32e3c09b82af179a028420e841b02f232041c1907682f3062c0c386a5095e12cc0bc81810d66193444b4129a0d2087480a40a18fce02840a280a10252212c0fc819f06c20fbc213436183f22e6c1318ce2833f028409487e7109607e435284af09661acc3248b291616098c213839919c505160928b7a814304a41278137055e03a40af889d014221cc5ec40a18fce04a41278137055e106c0a2815f113a188c0cf80a1111e318c652916b10c63042050c7e70252093c09b82af083605140af889d01d207e431186a50d66026432480a10ae20cbc16d8283197e3d6c5a68653112104a63f3884b03f2188c0cf824f026e0abc426812918ce1ab4423815f113a106c1c68caf16b602848b58863183504a63f3838d0fce213432e884b02520ff42168137055e12cc1b0815f094a0e7c55843fd8eb202621b0c65d0fce1bc4425884d0252188c0cf824f026e0abc1b0889d0836317c8b58c0e86c319743f386f110962134094842d03f20d841fe84a583f233241318b9487fb0e7c28686230966266c1ad80ef002245ac5c0412983f20d2421383850de2093c09b82af02be22744508385085a010c873877f0f5216f41fe800706d2131c04c83f90f0a1f0440a86f10a12188c0cf824f095e12cc09488a522d62c8c252861f0bbe115c1708307161912961b4851f0a3a04dc25288a8914b0e141b4851f0a3a04dc2528b21114a22a622d85e10cb21afc7ea48a5895e12cc8d348a183f2188c0cf8c7b185e1d648b580988cbb21343f38f750efe197445280430a12452a32ec7e7109a07e41b0865d024a2eea32ec623049e098c28388a10cba2e02450c0350f261cbc45048a58f261cbc0fc8623033e093c09b82af01d2057c44e841b1992317c2838035169a02848b58c0f114307b40e3484d8fce212c0fc8137055e300432f8be5085a21345e988a10f1e3db41fe80cb08362dea450c7e7071a212c5f2819f1792188c12786f10cba2efa426c7e7071a212c5f2842d033e2f240fc8c010cbe188c1278137055e321c3bf8f750f521bc43ac90a9177e02645bd916b02be22720a2c383109a02640a28393194921ce4398b369123338c5ba8873911e02823f3c19f18d61f9c5d58137055e057c5f58623049e227420d8b61196a0284447916b19a6307c439886383da482a3f3c1f91a4e098c5f541f98fce07e4448484d8722218a0fcc8a5013222840fc839510c507e645287e7013207e442681251969229642486228fcf04dc157868b083a188c0cf824f16521f9c5c448a1826e1064157484b826e0abc1f9840f08221ab2311c6231932188c4258c9f179a098c5c78137055e093c359819f18b2061c45082a321860b8c20d8c8118623e6c5a348a18c4630c409b82af1096327c5e68263171e057c450824f0a562294104821d168e326464487410f0e07345a9818b030e1a940bc81810d661934646901519f6143464048a5913a0792450c6231096327c5e6826301422d1a425c62311422e3c3eac1810316061c0bc812519191d3609b82af083a) (ReplayFast.packedGroup 6 0x353e7748ded04ae395a68bc6430b8e345a632d0f918c92a1e5438543150933ee62882a486ff33ec1bf4ac795862b1c2418ac09a93396c6f882571dd934fe057876a8a6f2cec29b4d339b1e35d46ae4d27951a114454a4d1d820e0d0268dcadd08a22b5268bc67111b134464aa844b12a1343e14882ef031933ee7f4852c82b305740ac818c88d310a4234842699df193c20992cc92171ac44854ce389b240c2669c24b238e1aca5c7c0dd171d332678e82591db1207e36a881e99830b8416b86d5196b184c3244ca5827e3292657c0ef1b3530be7088e1e93bf30bc4ef4ca58932241262fcc5f23cd327e6ee8e3b04ae3b624e5c2c113952bc61608af0993315dc1db4bcf8e062f3a4e1c9c31e9e2722646ca491e9e28f2578c2c7147d038607080dd15e2091a618cc31243627ec2a089fc88d311a42054c8382a22d82640c577077931ee572845115f13196632831098eb471c2e345778aea15da637c88309fa45824e2c9c510f20b1c51e4c6b91e60b5a515ca2b089628b24e8c9d1156917be2f782c298cf03649004c63a47627e262fcc5f1dfa0e147824c5f87160e4477a403f808600fa617c547185e2aa24efcc2f13bd31660ba83d694231b541f648f191e229aa41ec83d13a50a1e1438a1113bd0a1e166828698ab279422c89fc98a7138c26d855e970327445c04041807a010201fc03b007e3522627c6a90d3e1922626c56d0a2912c627284b0988b249425a470b8e16492a618c9e51572150c55b4a11859628424ebc9d724a930be2a2854113c11a06555868114ed0fde4d68a9315e60fdc57d4c29935a150c4d74c279fd2131a60fc95908a2254260dc429084e12442054c118a862562607cead04ae36fa604c7f11ed6450a42bc44b10ad0d060ca834081e300e40784c018a062d925fac6cb20812d8601e91ac8bab17545b046c58d861b12335c59b0cd52e7e2e68b9e887b0434677405d80ba10f2263c1cd098d10c624384308f3b00dc3ce434189520d025f5c6c3207d187630e900092371bbc48d4be7a27a109a5f2cc4d15292f6e21384290932102a08cc9d913fa27d44b98119138d0ab615689cc97b32f6452082c113b92f6615e82c713912ef654b848913190ac615091bd05612eee5de8bba97a70bdc1884bcd81de262a5e4c3b70772138c5dfc01b03c92ef616382cd15492eee4ee82cb1419271643c89c4976f128c234842690ff0bfc41d887e97570e3477a4ba58b9e110a5cdd1e123bd2e5671b920b1df12e464fc8f4f13b12e3e070818c93e327c49284b89a2be42547d34b8595ea3d3c54a4a9d889e2a724d9c44f13652e062278ae296f716ec2ec4b759e76395c0298f3292370b6448d4b318846037c5984925924a10a24e8c45513a123a6474837c89e313c425a4b6185e2091a5adc08907712d4e2eb81e4969b316c2144b4985e209b4359488d9fe2382a445c88b11192d1e7e28c908d8f1b1c1944b43840607c410181ed17952cf671b81fb1e212cde0e681e3098f080c26349a398a6268a594cff10a5246a41bf4b2398a203dc5904acb974e3fc487049a39fe243bc1bc481d903a2e9a2c9c5950b2522260fa8e88908f222442389a3090a2b2a4f8c9f113da12244b84b2182f6022c15844d589aa446258ec6bb0c06028c89a4a6b93c60ad45354b0f9e2e07ec71c4b0d9f8a073a1a6c4fb069a1522583d2571521073e0e78c90808301046a04b039a2e2762578c31f03192a3e2f88ccc94d30ff406f842694bf138c1c04a5384ea208a4c9c2cd058e264a4f4d0130a41275e16682c7150d27462258ab08a2b0cec28a497793da112c4f4496d93f2481c4ec493983fa396249ac1e322fe0782499cab51576265c244892d956a3f8c53f492993f227f47bf89d8924b008421349238c220452490c84b0726133a48ec8df0549246e2bc809e880f101c25146698cda19a433c4919945e28ca468c52b0bae234248bc6c30c6d1b1636286bb162d24562828509242639a2489c6b10d461932488c529250903d607a802c92171aa4485490f84f20b6a486ceff07123c1a485c57911bd0bde3378ffc828305040c680dd05ed164e2c985d31779242604c837e920f175c0f04905834a0582344c6850d1123fe4b980ef138d096e71f8e2104b6365a38cc71913ed23d64eb8f4f13d923ce36786a491e30acc4e848ef852e0df2475c1af05be0a540c646158f161852073c0e7005923a65a48619013d239624489829097344442591ab1cb9238e4ac89491b6e2512470cffb19811a26344837c91bf186c30b809e91bb08243d985a10b3a174c80e45778aee0df246dc4190c9d236631e864306f9235e72c83951c85235672586271c8d0fbe1f78a828ea7362c1ca8d848c5318a427c87528a6f14dc15b48d183ce13cc158818c919f1aa434f864a919b0f5c1f641e9898e07a2464c0d90059230e8018a62827b069409e8160918305f40c180e6917f1b3c45ec2b70d1922ee20984409173022c01648b58b7611da458c25d04c23972457c6450ac20b8416f8527249922b64568dd7081a376a456c41b082a3c32455c7d1100122a628185071bf122960d88440914300ec8af4897a532116a449c7c108b522462e981f8820715ac081488f94c618cc37d48878ba20922439c44f1619218e2d891c890bb191413d917288fb16ec23e414580fa0512426c83b20b6)) (q (ReplayFast.packedGroup 6 0x2a22587c0890775296e62f8b0e88eb11d41de498b933e481c4c548ef842a23ba144c28914b63cbc27f8f2c94b713dc27c8f3091cb296c4728a54959f0e4c00444bf897e0cc22a3c9ed0a8e2b3a783c46d16b53a764d58af315223cdc5164e47872e391a509c259142538b625180da94bf006c52f41db83b61082622d065042e35a48ea4b158a0222e2363c6c701252a1e716842694bb19146224a198a0e1b9a2f0c4f90bc128365068e6509fe399a506c4fd09f213dc7344a0b943248cc52e49e195ea2fac56c48f5844602dc0498f070d8e39647688f3f1e7a3cec01d85030cf6425a363cb151e9e2a1a049c8f5012628344ee8a0b0d8e277e2a089c0812749147a789db13c2277c0494a8793be2a1a58ac5471d3a2c522a3c5470a862b327a9c1950971178631385e09e6f16348274e9d8a8a2b3a2d4c5a92159281e2438489140d1afe35f8964816b0abc05a840a8c2b321430a462d8c5a0ef2443ce9d110d3cce0ab80fc9e430ce419d8f209cdb39b41884b1d9e0209647694a8d952e2a345458a75152a287c32d8b1c95fb433c57e4f178912256a0d8c1b1217d3c36182830b05c1039e27980e69e0f362c0fd8d5696f728fc4158a54880f128c2038b7a912313bc32885531121230610b88c10fa90c9650183249ddb38e49058efa909f213c7764b498d3e2d22774c6191dd1169625b85a48deb1b5437a40ab8156085a464c1bd11911cd60fa873491a306ec468435f8b160d7a591c183164522be28588ae887710ec885487f861a21fa218c19508612d263558b4891c30a9c4704f05873a11120d8c17b030606c2521c07b2262290c1024a35802628d277ac0f701e600b26c6ca030541185e272861723812c5658a8f4f1551356e3508d5a911b22341d049c9873a0f5a4e1c6e91392270a6c4c6a123e535666c48d8d02d23562776d1d315ed3ba61b8843e9dc7084c1524a379b8a089209dc13b01151f1e3e38310936726cc51b844b1335233646683f095033d546e28a809dbf3fac0b04df5824a37d276dc399190923361cc88cc9db30bbc1884bed97da05445bb4ebf93ee27d44e689d50212271a52cca5908a22942752c7971eb61fc475f90891cdd3a7e14982f106f93a7618f8244974f11547fc4a2f86220c7c517433186621b6a518cedf07123b8a517c18d0cce0df24d1cba71345036e21080db0815246648c8a2f1461036e06d842882cb29f40b28af6923b07ec9054235846a247416d4e958b1a162c5144e8f85220a4c7478ce703193a4e0f68ea49b5f0f646d749b388aa26ca540cff103c2496402b83d692d7215c540478b8e6e1e2c21146bf891225aa2d2c6c50d7e1b2458c40b18b4a0df2056c0ad0161284e01a85070396284c2f24bb39252308c44549bb8b1a162c4dd43d197660f42748c58d20dd205e1a38505102d169626385a48363022c0d848b980f61e721eac36f07aa0f3445c4e8f831a0bd467e4e8d93824612613cc2703c93a2e6b4822491d31a844744e858b1a4822740c3dd134909be13791789cfb392c0f68e9a91d31aa435888e883b7038c0ed4dbf9cce07d47074d5b8d521ac435a88e881c3038412441fd83fa356a54eca9d0b01317e0fb81fd1cbd0dfe1bf801b003a36fa590c5cd17152a8645983249237138c7b447538ea60e4c1cb8d8687a30f440c6460f8c1e246a54ecfa106a1280e0c18b2093af05d42a8816090ab122442a43ef87de115454e495f9cfa257c2db821d04423fc47408c5f14063c8c4eb4a0398be16dc4af821d1d023fc46b382211cfa275c8fe844f15420b1c5014e839dfa07ec7184c5f8b6e257c10e8ff118be39f4111894a9d031b4c66f8ff70d4a2cda73ec95f0b6e0e8462ac21d1fe12c7e7408f9d1e2117ae2f585f7013d257e4af8c550da616dc66f8ff70d4a193c1108b1e92bf31542db85a712be382c2db8e811cfa0f8c4f24e7d8da616dc328861118c531561108aef1cfa16dc1f185a71c1631544af4e8187260e5c77e4e7f93f227644b989f7090a20aa73ec5b70442382c4944ba59716272a2c7c911013e163c5d24e239c4609547254e7b9da638c412c8f009ce7271c4ea897313fe1c544fc4bab87262eaa736c2f709452c7e2fa89ca946f26cc4cf49cb946e272c58f4e579c2607b47364149803a052221cc40108723262535c419178923c653582c711e138b660d91c7055d38961ca920a92371aa4306891a9c3f14a44844d7f9afe07ec6a94e118c661c92706ce3720ee3be2703c90124453816286901491bf237c1514d698b4635a24afcf111df20e547458f111af63be40fa895e967b2cf449cc1f7127135a605982169ac7358c0fe81f11ad1380e9108ab49c0301ac4aa497792ee11542278a008293006c0a485d69bfb237c14f4dfba3823de26f8c50b0ab937366428d849ac735fc0fa8d629b7f052404c48938f0a189c4494db79e3607ec71e46df80a21b7a07ac0fb01e936be81483a09393296422b89c89b533c7c71e826304b2377c7bd8eda946f0b0416382b5146d24060fb89009b37490471f4d938bae41a26c7d069003a1d826c2cf551caa42fa4b0c48712c135d67c68f55087e11042998e549ad71b4c3524d67823e07847f881e302224a126b0c50d1abb14a42af4cfd971e092a5c0c2490f1633f24e8cb8113a130be0498a8c97030e0c5c042b9857230bc12b82631d5d) (ReplayFast.packedGroup 6 0x76414182dd049e4762067c2230a563eec767821b1ef20a0c1478eab1c32070c3928fd30ebe033c6dd41c9883e3b3c3158e1904be048c0e485071b761cac20a88150bc63b1a0e9c12b1d910726283803504be07dc0e441c38a0e00d40e587c904b236ec755832f04dd033e70c8d71007609e419780cf1ce209bc1708eab0c3e070c7658849124e3b3a0e1c32f04f2033c73882e10c3e0b5c14a82971c3207ec0b48ec51fe2084c764839724163b0420a81d308860e645d940cf9c3235c401d8ecd0a0609e419781ed038e1c943968f5b0f0e033c765851b01361cd2067cc3d1c32033c75580d9169207b413c832f10920b5c1708ecf0506184c32386a51d92118432e8c871d8a3b041cd8524819f09e4197803503da033c765884905c23b3c30f850704b244aa067c279065e026c28d84fd0e69026e1cb8ec8800f093c5be87270dc21c947e98f5b03f600d427e82a7187e30ec00381c31ce2146c86a908d03ae153408281990c0a1b0c2c6809b1fca1d1c3a587490eba05bc34e828b019e170c174823a8387001c1278b7d0e4e1b8439687870e4a3f4c7ba81fb09fa082c141828f05a23aac290820d1d8a3b240e18399221a3b020e1c9ef024a189c0e1420da2aa32ec8ad87a32249082e1278b7d0e4e1b843928f7503f613f47aa8ec522aa44942288ec8800f093c5be872d0dee07ec27e8dc724323b147388f5505060a3c7558ec9006a01cc003812519ee070e6dd827d1d9d020e294839b0abd01860308e871c5e07b47178ef30a06020c05b8d7720323aba041ce2f03863b8490580831dca0e14777408381061c947bb8d771c5e070c77080430e5a1c043948f9f1de6140c90583830e263b9c1e68eaf04620faa102c3c107d5070e6bb8eaf18ee31e471780830e4a3ddc102803b0e5a1c043948f9f1de6140c3898ee7038a3b940e18ef11672373c7ad80611d0e422419d804f0f2e44bc89890190c66082c10684350262064c06283f4886b01847438f7523460e3477742059c5e31e463b8399073e3b9477881c3886a061a041ce2f1aee467c779407f80be070a030cd7700fe0184778407f9c5e15a4757820918f231dc2b787251de61e5c2b68e8d0fe208147738005010601fc3dc8f8f03321c1408d8eee8f730e541c78ee1038a3b922b4cf611df63bc47178c7918ee35dc79484358ade1c947ba81fb006a13f40d9833b0a320144029816922b6449405d80b90d86162c3018451020e034440787eb21c615a43f286571e7503463dc816f01a210d27b0cefb1de238bc0c38f299fe23b920c3c4fd03f615bc1c781869df701846bb4edd85a20332030cefb00c23b740958eee9df738bc77980351d1a3abc3a0879700f61c043c387250122467c2db806f221a3b8474ec39f17490186030832f222501862c18e2f1de6140c0dd821b20d23fc47728eef071a018403d8eae80c3007400d8011016e1e740308ee09d1b08247464e8f8a523d82746cc891d5d345668a8393072a3cfa68acf2f072e3ca2679c65b1a29025684c8ff10129311e1e683a0985f3a0c7c38d7e91a3084c4684beb80da24f25d9cc451b892e96286886c95c312ac2548ae088e711cc7d24b5b8076451c6754a8da26242545b24a8796b60582317cc470c5e18ac7334a6985c232d416b4a4d828e0bdc679818c948f09e40b040e19d1e0382268c4dd09b21342507c4550a6117be0e68203037617ba491c6a512452826163832a940f066c228860305963ee2502c2cb1d190296364904517d50186052822300c21434500c39f0abd27061ce916692fb46f414f85cd013d25e618e8321103525d657889d9057a271a103c56d040d23d677d90771c7121565d286e8907b244c8dc43ab807a0eac8424041807e01023b2c76519511b1e902842e8acb10bc82585648d0306740cd8a908c631a044c845d79df2229c71b44e989d225e45078a010802281a274c4e9091212145028401141113a64ba897d080221520e1c529073a070a25fc491080218c426286a9225111ae1ba844487ef0a5c0f143e783ea45f20f4c96f107a278a0b5cf55120e05ec85f414586ae011a049c30b04da188c10d881d01260f9410d8303061a0a9c4c782231252308c1fb8b850a863a747a78c2e8127086c311826d103a051410d8303061a093c11180bf0182024c1f08429097e291a0a2c21b0c460c0c18682fb04da093c153814507ca0f7476d816b0446308c5c283f7176646cc2a189c1039a0ca4546416b99562e420a2c0c102d62074049c22307ce1b6c15380b716161b1c47a8093028a128c445846d079e11ac2eb81e882d70f8440e816b044601c4274416b844605aa523c49114d22a1a4d1cff1134529165248a4d148e40d45224f718802214a682c6a11a0929060ce819b14813dae87d8a829a5f163469741e986fa0a5c0f44f6992160a9204bc699012d3d66286835a828b3cf40a28d8a9eaf184458d4a9f84462a7a29bc68d202214da7a0cf410a9d3d4e7f18a3e9e77140c82e919e828b051472c4f39986e07ec0fa8fc71b7d05160a28f3899cf214c704416b82d62792618c24f062111d61e78089811211d467344e9957228946188a7f156e265c2c682c91ea505ae4fe89fb13ea05ac4f9435f81460d7a270c4e909c2157a41fc83f1de639a412b8df8922b24547e74f37a1be4722798ca85240e2b3262fcad1240e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc89c82db120a08ec111850d0102080c0c2855f122226cc4bb81ed17d90b6e20a800c84770034286808109aa1ff459641b5801a14340408203030a1ad411d8419081a0d6c00484430022442c1918b2d16e22d5c5a782db03690c8e040800d0a1a0d6c00886b5030a1034221910b0012106411d8203064613ec5bb8bfd17aa2f1c0dac5bd0a460e340da44fba272003411d8081081a1434004835b00221ad40c2844322160c8c101804f016e07b426a8b97071a1bc4595928889ab04940044323824a2e82190c009098a110c4bb42db8192032c59f913f16ad08ee20d800c836b10b442c40818d6a00341cc8185088a00241cf820306460c740da911112f232540fa8cab07ca02020dac00d073e30aa040c3e30449003e461822d111d0036006803710ba080c190831d001e020426a8b3322322d9c5b88b3f072a0964314908d168a187c487400f836a02dc006885d0f6e13ec007823a836b003442e87b709f61e04007c20303ea0e5428d804f006e0ce40da8321063a1b7c5fb8bc123a201ec7f78b0107561e2430f800f01d60b6c13c8b7689f7080c5f981ed114d08ee10181f3001a0c8418e839509f6405c11d46df8dbe080a3c0c323063a1e0227dc04f006e13ec28d83951e8122a62848043038e1cb43c38c96910b0c8413c8fda90bb003442e8acf241607b4101485d801a2ccc442803d178221745318505179d21761908bfd10ba2f2c0958008910b02dc89c4883980a364a42cd14f224121162958dfa8457093c13182591a8e3dec6b9411d80e2252a08bc11d022e3e2a049c2230ac6024a046c22b0125003e0468063001d208e4ab8c1112791fe614a890686e30dc41d047f18d9204c465747eb8d8623e20a7c0ef04d505367cd8b611daa298a062d011163502e628c838b0a9d013603d8501067215b40a7814d00620d3c398834b0f3a1af43bf80b90f2e32242c685af101e05bc062804d0c651ee6028838d06cd1e8e13a919a8f03257c11245b38b660fc2081c50302051d7e2808fa6863f066c5044141863e0502249c6d109251d2e02b8b2488d71864235404186920102357c6af16910cf619e8f20846b208c11a4749849e36a23a3cd8f1ef11cd68de8d8c8e63140454e443b813210ea38dc7d71f8a1f8c18d871b042203fc84d472b83561c9e2489266892719942494709955612244c84705938a27c2078c5f30ab2193a063c0c70e1203c237ec6fd0d961b0457d46fd95261af454b46f984c63cba379c67b151916d67fb8cdf0af1139e37984e71bce369490586f90b6a37da37cc6f31b4a139c48e8de68de737cc27383931bcd16d60f681f71b6a16d46f046c5872a2472273c6c5073e139a373cfb30b89139e3738da50d8a1434273886d1b6a07b44f246e78d8a143427386e71aba37a2373c38d1be5040e03e919f020615ac5ad84871e751b163628df88dcb0e3c37046c59bee35343628de1025637ca362cda509ee00c42b787250e5a1ca47bb87011f3e1b943628de88dcb13dc1c786e689cf37046fc856d0dca36946fc85a709cd1b9637281fb1b491b962db8df68b6b1b9410e85b48dcb37e42db8dc11a9a01ec6d28503065e3fc46f486f3044a143405b8de707121e722dacbb9042a370437282e30b6a37e41048da51a9a22a47ef8c890e823a743c389210696379a372c6e51bf11bce6d288a9006a41a400e8ff10a56078c5dc855d0abe37341698225073e297405b906900361bcc3c483dd0e0635348e7915f1bd51b966e08d4d225e1d042db87871be63a746f3850107260d2a2dac28f22d6342400e86e50c8e16d480a46f7845a003a379c38306a2379a375c24f05c11b9e15386e183f6014401a81c70dce05a40c381990e4a1b0c60b92908dbf07d471246c5873207143898dea8d3b0944030465d86ea4b32302cc1d1cbd178e0be817502c101668328d6900b231122e1c67b180115a624489608a9b1dfc37e87808a43405411c8dfc89fb1b4c32644358a120e4c37543f783ea1cc465f43f5954e0884362439b9ea62952174c85913f10b7639b8844859f482c71986df1c7d0a2e1458e3b1c6222146ff428b859e482c3758e888477080c5e587b70dd5035e06b8f32846307b473740e18ba20382106c0d904e6424c861420b832232720ecc2c7059a29e20e9cac51395072610481e483871aa435084c707ed033e36b82d31ecd02960528a8a813710843fe842480e723a421f405f9406242c15140079c32088c0038e7100be3b040398383174a026c7654073800e39c403992b51d8901ce03981c3000e39c40fd81d280e707241278051006a070c05b80730df21fe40678ecb09fa455430f9174819f070c00380cf1ce107260e180071ce202dc6e381d283873acc0e18dbb024e3b220e1ceb300be3b040e48ec880bf017c7628389000e39c40e181f703f63acc0e9c0cf1d95070e02f8ec500a2142405b86e680bf070c02f839d123a3b2a02fc1c3000e39c402f81d31d9607ec4f241d3800e39c410d906883870e4c7644007800e074c7594007838607b402782231d9e001c76581d907063b241c9838d1d8235847624007813607b401a804f016e001a0e1c1ed006a013c05b81c31d96026c003c073000e1bcc37c8f5b0ff232fc441828324bd070e11186450ac60e0c0e141d9816e28620e1c035009e02dc0f680730de63d6c1118fbb0a26) (ReplayFast.packedGroup 6 0x96412f8c7f065e286461a8b65225e1d9489848938f8632dc24587cf0ffe3ec461a47c38952129c2328b2d15d62acc1f087bf92a601bc4fb479b80fe0d1c27f84ad0956129c8ae879f0f361c0c39787c10f7e32cc5e888a11f52467c3e18b6c8feb12a425584a725722b8a3dfc4ad22ba1e6c7b692a30f821e7c397870309fe12ac25387bf08362cc43e488a11f52467c5b68ba90f87177c037845a8f7f12b48ae879b0f9e122c7b692a31a062fbc256915d0f3e1cbc3e4841517590dae25684ab06d51eee03e84ad09521eea1a3c3471a3d1eee9498b008c5712ac253838b112d0d1e1a38cc30c56337403f84ad0956129c1c6805106ca1e3c3e0845b0c4e049469a8b39176918ae1a38cc3038a33d41a38cc306c61eec1cb8d350a1a18aa3ddc07d00fe12b425484ab094e18ac27a850d1a6a2fe431381fb08b61eec3e08f770fea0ebc266854e8c5704943fe8bb4868f0d8c03f8505007a347c449891f1a6a33d41a38cdd06f2342c1c992a4868f01fc1c2834686f312b42548529079a0de41c9840115790d8e1b1862b198600f45958cdd070601fc1a3c7c3068d18ae03f8399073e337469a8d1f0c4e05a45fc4363870601fc25584a706c60e641cf8b25169e2d14313845b0f761efc7ba87cd228a122c3154b45882a2d125a7c4ad09562d3c3c78b53251e336a5a9c4ab094e189c8a2845b2536333a5a7c4ab094e3db43e092a308b6189c6834b2599a234648a287930e5e15bc5f4462b881a33521b1c07f09fe0e0c25684ab06c60e745928cb3194601441b287930f1e1cbc7b687c1006212ac253845b254618ac6568c7f17a2072c67581ed049e096460680e518b92c961b1839d00fe13fc1c184a9094e00f45928a4d25621e143e78b4f19962cb424583d919aa11945754b4f870600f452687c38efe3dd4531436380fe13fc1c184ad095212ac25387c3197a00f45928b2b149a4ac466d877f0f0633c47ba8f9f06c613344178d2908ca2cb41ec8aea8f870e0c03f87c3007a2cac526889325521dfa3e1c07f0f862d262b78bd08f870e0c3e14b459a322d0e0928bb0967f0e641ce8cbc96672fbc598c40d17c52b3e5678a4c965b12b425484ab25662b52595cb25070601fc28292b1007a12b4254839d068e2cb43c28d3519e21f3c24583cd165634a2596c07f0a0a4ac401e84ad09520d1c44987851a3e33a43e7848b079a344c595c46515ad2c961c1807f007a4a946858a4d0efe3dd45318ccf073a341c4498cfe912f189c44b9144912712ac2538892960312a42539296923f247c1d44af19ab64362567cfad2289224e1c88893068d2a7639787d295131b5439f407f80fe34f253cc03d149901fe03f8bfe949b14041a8407f949a331c03f8ce107122fc4531407f96e62934663850314f2482c95881ed03f633e4616807f1a7529e65268cc707263492531c4ad095601441c48364949b2dcc25684ab149a34ec1cf850d14c633840288a790e4a3dd41b2838d1a4929e68cf81ed03aa30b2531ca4d1a7629762db8082949b12b42b787251eea3ddc8ad915d19c2071467c4a19895a2a2c2538a9107b229fc50c806d129128662568a8b094e0f845484a09860a08924bcc21f12f1001e03d807d000d27c619d8d2093df0bf4453497986162bc24b0c2c71511255e11182c7207924867a582150969179633d85e4923b232c8e58bde92233c8c1c9838d072e3c921bdc09906f513f6050860d09f9243e04c916692130df433287b68e8b140c82e81c684b7096c3a284e704af095c030474584b21d123fdc7fb10061e5c3978c891d7215bc70942eb82620baa115cd830456354a3fcc28f0ba9002600487f88127002404949078012447a039c00900e5234600488d0920b002452640e18012038247cc0091a1d05ae004816a91df002447748eb80123a7a474c00916a523660048a5c816b002405a40b1801202c21e8c00907a1163e004858e86ff00241bf4439801210e2457c0091a2d229e0048cfc911f002470f414980120522442c009190121760048b8e82b300240ac48598012334a2bbc0090aed1ede0048c988f03002463a44f1801213c236fc00916611a2600486888d6b002448446b3801223aa356c00911b10abe00482ae833f00240cf409980120262296c0090a5910ee004843a8d4f002435945cf8012173a2e3c0090b8d197e00486ac8c5f002461246298012197a2e8c0090ba1037e00480de896b002425a42c380120b0a259c0090965129600484a487fb00241fe437d80120df20c6c009031913ee86b84011e55065e244819720fe3f0c84044d58012471c2e7425184a209746e5445384be139a1fbcfe3153d0e9603589d886470cdc1704321833a06444d5409788a6150404b416595ea0594538431da3ca40dc579416582ca295216dc4c1085109065de8a908477005412082b084072e9c70141f3951e17c4332866101b506d670089f8810714340414185842a41a20bfc045074905de3178cc51c6d020628d83f6801b0e7c292400982fe06d41018081001a08ec20c89790012302c5e581851929020611d817f036a07cc04086a702ee00242628ea0847706d40bf9110836b05fc6154185806a07b41cb8c6e82ff06d4040823b030a05fc18e8203039a22bc442842484772d0c0da817f0102061435381770d6a0c820bfc6a702ee06d400684c50012)) (q (ReplayFast.packedGroup 6 0x1cbc381919f00de2282005c00301a6002c0908271040e09dc1a383598952129c24c8aea868f034c1388121068e0db413b80030016081c62887f508810d1e13b827d895a129c56c42778006002c069812104e2081c25684a907b2092456b4207972612b4254820707b2269456b8151092232da103c4ad094e2b6425484a706da328c5758401040d09c60908189095a12ac1ec8ad4824312ac0908ab08493125409f812783520582090c00b01a62e4c0018121024e32dc0a88996824f049c117c4a909222aca093c1210016034c5c98073095212ac253899f159210046598cad252a1eac3de845b01de049c691827b18fd048625484a70242127424c8ac88243129c55a800b095206a40b0813f1565034e0058073095a12a425584a70a1e034c0908481049209c41178ac9157e2b0c47392bf027e1714176816106ea3162117c48118a201cc1cc822e84e3034c62884ad095212ac0d48161027e09c41cc83d92086440457f427180e612a42558ac1082632e47c2424981a612046288073095212ac0e28249035205847e4813f07b222ec560424981a607142408c5100e608be45d81898956129c5714121801601cc20c80d30296000c5d68039024233b40e28cd5074e1e4c3819131189504861d48f832281034e039800302420e641cf81890832104c0698207024a3342103c3a7024a1e3c94e8cfe81a701cc28784a90956129c5d48b9917622eb45d183a716ba034c3c785b9170e1f043e7812b08b6123c5c6861f0ce609c42fe418980060484039841900060e6403984ad095212ac2538413040e2e8c5d48b9901a606245c380c304ea1e8c30a90f9160a0f6457f412180e6143c25484ab08320d6c2098015002e04841038ba31752034c5c382750b9a1e8c12490f91f1a2b02069c4ad0952034c1ff81890f5a2e643cc81c507522e72103c151024a344a090c0730832143c25684a90956129c4cc899f1336267430c8375038a22d2005c073083a01cc001800b083e2f440908207197a142c7474207800601cc005841f196e04846618207194e07ec0814207895a0f3422f89e703de3032090c0730006002c20f8cb304ee0484039841f16922cfa090c073083e2f44039841f0e4a3ddc0908ca7079a09f43d48797186a081c117912f198508be03982e316d63174117822d08c6103c656420780e6107c3928f770242329c61a807b167e07ec1e6872d0e021e5c01884ad094e330c2b6820715b21d1489882e3178a448a13ec4ad149d09de039827d025631fa005c0730016107c651400b801609dc1d387930e5e330c00580730b6e2f442818ceb03ee07b463f8c0d0a563eea13bc00b197a45143c9872f169104869578c348017107c039400380e60d645978003083e2d2a001c359165e01cc254836316b20d940018277166a2d04090910c8007000c5a8834706ca0d8c5ac834906b22cbc03984ad095212ac59a910d0efe3ddc3d483ff07f20fec5a084d300162dac3c583af21f23e345aa83cd15fd000e5318f750efe1e3c7b68b5f070a0d645978073095212ac20b8b5907f20fec265800306a10d961c98b5e86c70d64597841700e50d1e1ac8b2f03031074039407f87220602039c07306c601cc5b7834700fe0d945ac85bd08364a8c5af8b630f5219ec40985e116722da21d3c4ad09564a3a1b2c415068f01cc5a5834700e60d940218b3486cb01fc282807316de2d8c239848a868f01cc5a5834706c72cbc1acc12516bd0d4e1d3879506a50d1e03992a700e601fc9518f6d0f0a321c5af407380fe0d8c1a384ff00e600f494f8fa5123e1e143e7848b06b2339468184a719fe0d94248839315690d9625684a915662b5c1c283cd199d0d66039807f068e13fc48f836306b20d9424984111739124e2548465165a2acc1e6841117320e145d44365807a13fc7d287850f9e122c3c4872f0efe1e5c5f78fa9049e0964636883b05c644bc625435980fe0d1c039803d09fe3e943c287cf09161e2439787c917de01fc1a3836300e600f427f8fa50f121cbc3e4891f0f862f72039c0730e860d1c03f840d082a0d645d6848b0f9e1ffc7d88b8286b301fc1a3879b0e8601cc206841506b20fcc2498b330f921c947ba8d13038a335425684ab00a20e341b24493868e01fc24587d30f9e1cbc3ff87c91f622f0a1accbdd19da2e742458a9d0f9101ce3a1879b068e01fc0398ce525461ec43d6872f0f9a122c676841b173a1f245ee40738e860d1c1b1807f0956129c0e287650b0e124c1f483b315c60fa433592cd0c56110421f8a7302f61aa423d841b17522e6c0398359114918ae667836b183206ec3158d070a1a2bc2315c62b19fd124e0e284930c33436435084be8927124c1b1834700fe12b42558ad509560f84558895109562ba433d849100de340c5f79163233d161e57081c50b0e186462188971f6222ac24546198b7a4a8c220843f02e61a8430c84c5083629cc5bc8b9900761ebc1b58b8d1c9a2dfa539d2a30f621cbc25684a90f92032c5f4818917ad225e681841b11272e8c0928cfe8ecb1e4c3c7872f1eda1f3c951848b1666340c3e4841b1745161e87084a9094e2b2453992cd162611640388cd10b0e1e4c3c7872f1eda467c9518be28b0f1a4c255836b224a161a3a1c79b194e0d1c1b1807f17a200ec27f8893195a4a8c3d887ad0e861c0c3978f9f1f52) (ReplayFast.packedGroup 6 0x269c4cb8c851f1a42c490e8aa306ba0fcc4d489a51362214c32c858b21da47bc0b387d686f3088c084c1091261033e4d580cf044624c41f1806d132d033e4d789ab135a25cc1c380cf131a1b2c18f877710160f944cb8bf507c22692180c44f020e0acc30491850eea1ed418040cf835a033c41489b0855726bc16685a718521a642c58917134a115c1ec89aa821301ac4b940cf92e61af418182f9130626245e2865b09020de47f985db019e261c24882ab045226a408490c7134e1d9c3b492ab0eba202c29c810521a216ba1bcc9730d7a20cc4058391132e15141bc439192e60f941c3c06b12610e1610f893086f33edc1bac21913010dae1aa88bc82672aec5598133132d0d961ce856280ab148c02a41b183620f841b2427d816e001c04841b1843e088c35586a30b121ac429c836509c20a14292827d079e0f4c326836b13a232140d882d704f2011a1b5c2230d0225b41b58a9111a62bca1b5cc49240e2a4a1b2c22304363cda1b1c4210b9e036a1acc64b119e184c59b42ed8726391a175c32f04da3eba16ccd671c1509c61e683b50c71097655386368197048c0658f131d6a38448cf4247889215a44b1848512cd06f64988f1712a9046612e845281bb09d42f880dd22ea0bb206ec2eb0be217dc2e682750d0e1a0c0de82470826088c10f82d91f1a0c3c17f821b0496007406e827111be08e4705811886a70e8406080bf07ba0264619818c85db091c175c2ff16d621fa145ce0b05150b9606080bf10b90b6613a82ff2265091e17585cd04ea0bfc12382e502c60a6c16c83071d150bae2e6827505fe091c12582e502c6143c0118feb0d1620ec0de82ea85cb1a2c28785cd04ea0bfc12582d9037a0bb42f882e5048e007406e83ed178a0b84358922f05450d1e0928dda85b3173413a82ff0496091c41d850f1fd61a2c0de82d902c600541ad8023037a0f6c175c70d121509f628582778c52157a138c4c703c9092610487b305c908be30882c28007000c38d41178006045a026c0030099034600180d0834f000c2d44181800644220b7c00302dd05b600186ec82cb000c3f441638d0e1a0c1be413791920ac2090c51b0a99034e78c8e3904b23b5a03fc8ef05bd01ce42d8a908017142c2e3809e8007000c005813700e6034c5d492951eda1e1464b8d1e80e701cc03f840f026e224a069c07f02c612440b6807f826e01fc0058003176a325c3bf8f7501a6298c5cc40d381a60f34090407f82c604841ef83e100fd048609b800b06922cb4211407f82ca058c06983eb079a06040b2807f02c62f1450c813709562b8457282490242269a0c0c4a9040e1efc559416581a6058c25684ab07b22cb41388ad480ff0594001800b007a12a42538d2d1a3e34d40d392c500fd0596069800b0952129c6968d1f034e12343e587cf0f521e1494a877d1a160e141bc8cdc81a7000c0b2818107523ddc3bf813700161f9c0698b788303059409b800b000612a42538ced173a054424687cf0f0a1f9c5ee416582c612440b2816d82c6002c25684a915ae0f641c9822e82cb000c005803d19d20d4c68f416382da09dc0398163081e12ac2538ae3095a2b641b690e10cd623ec039849708064b3457887230bf634ac17b816482c712b42538ad909562b8c47d818104ee120403985db0d2e1a4c13e816307a60dd420790731f1a29f4538849715ee19fc416876305d608a452a85fb0bda027c2dd857882c709dc039840f04fa12b42538ad909562b8c223871d07ae0fc40c190bf02c509f62538ab5095a2b642558ae304ee1a6c3498465079a438453892cd15ea058c5798541241a20247fc882121b5058e2538af509562b8c8708a7100e6176c0b18ff91f22088450c41818302129c4d542778fea04dc005834908450486001869b02a23354090904e834f04dc0018bb502a234b20c4c56d1485060613e813700160d2434d84a902c61a4c25584a706b231445758ae3027e241c0b08955034e28641968777101601b455a83db06da43fc5794137831204dc0c080730956129c20e841708ee11e4354817b21ae2b8a0c4c13702db12a42538aea826f03a400580730952107420b8bc503120f7c1ec83e1143204dc5708aed15663e340b682b314dd04de2558207026d0626039841d095a12ac0c4820715a9062625684a915ad06060c080730952129c20b818904e209dc1e6843f08821aa40bd847b15d509de0c08073082e0624138827c82db1a6c0b1816d086e0e4425c4271895a12a40f583cd15ae081e25f86a1040d07ae21f8d890881062625684ab03122b541ec83e1026f2ac403689508243000c005803d070e2b3a069cbef0f762f72005c0d300e60484005841f000604dc1cb8b42826f01cc20c841f1752344c68c87bb071e33a40e28cd081a701cc090800b070612ac25380d308263d6420c8013002e04dc2fa86410c7617c4442857721f2174c1dd865d15c601cc53590f3062104de09b800a81a70484039850f00160e0c20f80030952129c0f584190b6e21b40698b9d19da2f74609815103da4a848cf40d381a62de43dd8bee83d701cc20f81eb083234b20f5cbb50f7633d2090c00b0006048465e8cc30b6e01cc28583830abe16dc039850b10da30342b1852919460dac3c9872f00e6191463f8bd103d6467a103c69f09f5048600583971965034e256915d0f3e))) (q (q (ReplayFast.packedGroup 6 0x41a410d821d045e24540f38299053a044c14180d5040e160c0dd886d0a42027c053838307da0ed41d8802d081600bc18bc3171c6238d471089e906a10c5e0e590770e4a3b4c44a8ef6840f160c02d9069040e09de6a98e130412087471e8c890e821e1c64b8e9d1c61081e295805b03ce0a6414e90690b06060c0b981bb042a081c285821b043a04a42af86410212272413b841d24ce0fb213bc1450e69081e2c1852b00b6079c14c825b040e08bc0dd817b02e641a4089829d042a093c73d81c124d6086410d821d072609dc18b824f24d614e4344887124c2158c1a483d9183e31ec1d2918b1a350d26035895c862f0adc4148aa318450ade43883110d3e0bdc1b142779cf644343c18f9f02963bd40af807501a60eac6998d830b8635ba117c52b00b641a4286821d1401081e02d9069042a14ac0f38299053a160c0bd81bb040e2c7420d850d082a034c09482c324c2029c23d82e8840f14ac02d81e70532160c133926a83d7055c0ad818c82ab20a40b9900f040e05541f185f103d608bc6f883a0845f081c24d81eb0846101441486ef02ea05c436883d906e610e40458145005907ae4148173201e081c0aa849b073207aa103c207105205cc80786ef09361b442fc88bd20223c148604207905205cc80786ef093e04cc1ec8a35113a0ee410385f7082e17ac15b84430d6215e2103c82902e6403c377849b0da20f6445e901106aa11144e0851082ab1bbc24d86d106d6446a08bc621022d04ce24882068107252c08e8bea801b16dc099839f0a1a055404186d5001a29ac9308276801b04cc1cf850d02aa020c36a835b002e0034629886d09de029c20c9267209205d4383408382aa0e7c286835b002e004c1f883e90362020c629871d09de0ef41178317043e25b2190c6cf1f310c5e286839f02660554041886d06b6005c62984ef00260fa41f881b10e3a0ef4703822fa1b227420aac39f0ac504ce1cf8133050903262df80c9189904ce52e86470c7e1914117839f0a1a0d6c3fe85390b6e21b40068c530abe12d432a8513002a004419786af02aa04cc17d82d11fd2436408a83171d160faa18bc0c1017e1cac0c683e908ea2142099c32f054e004c18882f7077a04cc18b821b1306064418fca57147e1b1c50b4317946e0faa099cc3910964a0c41f833b026505567c282fd07e232947f4413385720c4417b8abb062e29fc55b8ab3026634e42de80cf0afa06540aa86c7106d08be1cf850d06b6005c008831f0a52301c885822f0ac10c7e1cf8865073e14341ad801700260c8414286cf096a0c7c7cc866307790c861cf81b11e6a16ca18fc4f110a20d0c4148c5907d50196131811900c9048e09181251e1d0c661be82f10d4d0c5e5598997090e2aea159cff11c110aae1398f7a849b31ac170423384be1a72116c6290a5a0e820f5c41303d508166318b0283170c6418a831714c105360be89d68207119c237843f01322702061c67d1f45019678a8043824a00ee6ef8d970186351c6ee84f70206010c6e8803b0ade0534392872d0e5210647bb87011f3e019427340c38206010c6e88481073e143420c85b71a8e21b46cb818b115a139c6ec80c31b56141c67587250e5a1ca47ba8f770e023e7c6ef87131baa07146e9838d0de1010e10283490085040e11681030087010c6cb422d82063744102cd970d8a3772081cd47045a365c6ed8ddf0556040c6ea81c51ba608142d385b7030e3772102cddf1b2e351c6ed822d0556040c6ea81c51ba6467c3928f7504663774029915b016e0812119cddf1b2e351c6ed822d0556040c6ea81c51ba60cec8cf87251eb63dd428181b30a1a21b47ac8dab002a42242918461046648e43dc8dd884670a0c3cb856d225e1f9417182330b7209346e142ab855616dc06142ab83f63772061c50d018508b66ef83831b2e140c116814d87060e7c1cc8ddd1ba637640a686e0845b365c6e8920b03f6010c6ee41a18f0e1f9a061c86d03da36aa05cc78d22b501963898dd501723762021cddf00ca374488a80431b7101964af850b1ba2142401b83391a8e36e46ef807b115207b46d5886d0706293483b879d0efe01943cb8633225e030c171822d0f46370a05cc5390bb6193c31384f9038a374c1c58ab9034210346ed82ab01721fcc7cf8fb11b710aae0fd86948343374c29c85db0c9e189c27c8dd702f2068477484411db607d408881e71b55053631381688087139c6cb8dd10086096c11387e70f121e0c3818f9f180219ec0a68d4683431d647b980b882cf058c67141098c7615dc00540cf819e265c0388972819f04240678223135a187c0b383e513563f343ed882112e60aac3f54167819e203c3ef8fcd07ca26aa067c0cf06f226b4364810912e6059c408877b063e0c820b3c2b3135e033c25b837902ce0dd422589a708aa265c08481a110ce184415389ad0d9216bc29c925d070a20ac190c21f13190ace08480cf06ea11544cb8379135a162c74041a18ab217cc1aa851082cf0dd40d0898d06f226b40678167130e0acc8c287790fbe283c4cb84b706421b244d788670896269c30880f121ee12ec1c2c48110a613ec2008ee90b750dd60d083871319068610f810882cf059c1c8838512e6033c1bc89ad0d92068483e8374872326340b38387819e3d3c163897282cf033c25b832106f226b44d7844b08aa) (ReplayFast.packedGroup 6 0x741258061044a0f94015804a825316dc18685630252086c1f885630936110a114c307061a136c29585b704520a14094821b042a110422186cf0d0a130435283d107d5110e80880a688830c3418385b704520a14094821b07e108a626e84db037619e4374412989ba1b3c8348f791a62007417f824a820b1ba409440d580160a82034c131057a0654082822900d20cac347869110de035221cc27b02c60c42154c86b055221ca203ca1d1e9e289a19bc337035d10164ee8e91137d0f465408e5507a10ffe2a286e287f741fc06743f9a0d6033a1f3c4a319cd0f7e0be8f4c875f1b5c1d743cf8dae07e21e2c59d122616842e9438f871e0f0e32789fc876f140c91b43b583d622720fec1f703f9096e32d8d3884a70a3c2ea892080c3096c030825f04a50ece7498dbe875f13bc32842c98592150c462832b0d32209a162c2c513f90eb622c8a04875332a48129062874f206c16f804a872f0c4492490a31cad0e561f6921d07e10e460fd8d9c818739d449580c31d450e3e7fd88e100950e36119887c811319b42bc400982f60022020c577011100e60208038819706a406543218be20c821c5c3e503610e2606e8a528477008c11d438789ca101a05ac5cf016908de11b8520870b248c1be437983f60f9a0d3c5ab034d0dd61198b1c86e70a9c42a436b8aee11d2078c0f111210bb617688d686cf221c14d831884a709541308d9480c3139c030825304b50d260b98183114d06663a782330332357a1a3c305019d0c5e2ed86bd0a720c5c0d341b3854e06ca19dc30b019d0c5e2ff8648855b16340cd918509721de41c58902845f08bc1f18223010508be110822f00a624a2117c221001a014c577804b1846087416c40d380da2792029c00d158a0034029881f0c9e107c20c90f3178a033c4e5804b00760d1c0a88d4a80a7014c10f800d0c9e107c56282ac80a700340918399158a014c7fb86ef045e1b4c069821d04422cdc4ba8e0b056f318c025422f87da1bbc006812307322b1432784130832107c287822f055b25d414ec043009508be562805311da1b5c1828891019e19ac4278a5b18c623fc6f6422d855a271a091c00d0c9e143c20f84130bea0d6c2f884190026005c11681230dae194430889d1167a0c1417c8e728247193c2f88ff7045e1a844ba804b0076274460184fb0e9a214c091422f99be3fdc32886a50c22272c4e8804a845b193c287835b002a10642f885f51fee43d440f8a6b24ce47740b88870840f08248344203881e1f1a0e9c26104be368a0b7c07900ee05ba0e2cfe9045906ce5778dc90e15066612a8d50830f1b4c5084037806e00d40188d54807f40742cd859f0ba500e601f8d55007236620c2c5990b2a165c5df91ce81a7164c6b540c7818e034a0b4c203009504e64fc82c7152104d640d82a703a504a6585804a822f0edc52f83b881db1b0441a8f5081ab04c486240d19c163a82065c49d0271031e15382331c51014e67783a08097014c788800d1e2638dc77c85d71c0e07b406a8e0d1af600c406a8a4d0f063e7c3c487030efe3dd43cb80531e2238dc28181b3009616dc436839d1e06014406380cb06ce133428f851d0e2216047b286bd100e06048978eb4819748cc6448eb4818f3ddc19c80310ad601f48af875f19b245748a083ad0dba02ec2c58f6501da04d424390b7101d014e06a8539167a3c4c0298b948173180432b85dd0d76059468640539c6e3c4406383991e0615bc3928f75224a041c0b4860300a606648ad809d030e014401a81b3191635ec05c80d10bb620947af40c7967a03544f240b99af603540638f0901723c0c1cc8b3d13c9031e78a8d7b018e00c471b8b3d0e8a15b475a40c7838a3c0c028833b006219ec787841b081a38dc59e803b01963c2a05ccf1100a20cec78a84f90062322c03e856b01720f0c1e281290b0a20bc33b86751e1e106c71b803b036605a403280c7022d04a6401872f0ade38da06ac0d502520e0c04140d587063be44af80d4825335ec01880b71c6e0034788838f0ade3c0c39681c50e02457c78440d580960e241ca8f031aba3c4202dc0431729002e02d9069043a3a742c1800b0a56016c0f3829d0252029c06a8299050241a410c8207085212045bd412981aa002c295805b03ce042c0899069043a38142588c1b0b06016c1039069043a14ac0f381130532035400582810a7200ac3e2400b845e016c93f805b030a002a07dc5cb081e102c04f857508f9002e285805b00161904094400b853a14ac0dd800b0aee280c02380d58a56016c0f3829d20d20854103858302e606ec10e80d50a1637c432084b30bde21b42dd81090706280c022841d04fe23d4933875081ab016c2959069043a160c0f38299053a0354258864d1a0a105402d9069043a035405083830b06082410380f584ee41dc7588eff1fbe35e206ac05b0a5641a410e81bb0b06079c14c821902260a0c10a820702f608bc48a80d514060d2407a8317082245ec59180fb209a0ada07ac52b00b6079c089858307060dac025886c81ab08bc295805b20d2086c10e821903ce0a7408982070b0606ec29c80d500960dcc8bd80f50ab2029c4e840f5983e296463d8d27231603d41d98d1a86e7160c02d852b03ce044c025836b0692245414c8283040e0c5a1b5c38322162eaa1a4c037006a38c206ac05b0a56)) (q (ReplayFast.packedGroup 6 0x32943a841fd9c1206ae10d89348247003401081ab02463a8458581bb84360b620d5c123001a2cf40c8c021043e24a20c1c0df1835020624882028043008410f80810e162bbc40f802107ca087c38582230126158a081c5410a8a27f2044c0891df9020604080210436087c1f0822303fa01240cd91850eee202c08189f313720ab4025410387fe2fd4514408184360f9410f83e1044628945578a7f156e27940dd8e630a8614fc3b88fc51922073c04040e3922a003c66b4093903e184c00780a68043086c0d583e5043e0f84049802101c60e2c25a810305ae187464289a305ea243a081c1ab0126499c11183e501c60284010861107c20e2c25a810318a620a417d867081c7024c0d592670042087c955840f1f1a231a010c1ab0126499c36a818300420e2c25a8467017e0aba010c3e107ca06ac04986d524ce060c0108223043610344148481054e087c48886fd037627945128aaf14fe2adc5588abb0a7e0c6c2c680a30336461429d92090ef21dc43d28fc5062e0f1c107825b18e2195c30381648043197c1bd80e30041060e10d819101261b540d5926707ca08a420c86490386087c65a83e10e5643d41a182a7019e060c4458071144a2abc53f8ab115762acc0518430845308a40c880930e5643d41a1821b07ca087c1f080cf122228945578a7f15622aec55980a31a3908a6049872b21ea0d0c36a81ab07ca0f8432f837b05e60dfa101c2e71e0e0ee43b68313031a006c01183848323086c1f2821f0a722124006842701d206ec04990f5068606ac9338481054e086c10f83e104461bf4067819104062a4c572844f2011080e74a84b903fb01c44ec41bb844627945128a7f1e862ada0c1c22314da27ec4ec89f3137227d44f289cd0d960ab4180835e8127087c170827904f60f9410f809305c105a613c82e0825b088c340812d0e1e1dd418e8a91068a2a4a0b1c6e902d1057613c8f6e828b14d43a5413b9fc6112c563412990921aac2d885d904922c9a085c04504f2035c197841f1636313c4384109844627ea07dc07b2156322206ac0d5053d03d67a7880d23ca2c5a044c3930095017e0fe8d7e80af48fc6cd404980e227ea016ce2704aa3972007c02d04fe16dc007850b23721574819852702c500b6007850b0712012401688490539012618385b7001e0c0c819402d8b6e003c424850b046e206a007c5b7001e0c0c02f802d007b08b416082b5147100b6007805706060be41838849060a017c7bc804b005a0e0c0298125007610745e28e732492395c45b8fd100d62c52016c00f043e020a007c0571092017c07a830b1396012c1128f7905fa44cc05b80890c8218ec28583dd073e00f429c8f5d017e0e743c083e50aa61a04377831f024a19e401d85670aee055c20e841701e603dc09d833d08fa10fc0168ebf0092395c00788b681eb17d431d884921ee017c4e5808900ae0894188884907ca02dc31d86410bd21bbc33c85670aee080c171905b10a63adc6be80311185031e37786688113015c112805f0a16157c29485f513962124025863b0c82049401d8417083a10fc82489d080bf2124320863b00ae017c2a991c1237a173433c85f50aee142c063822507ba022442c874702160a8a044d1c10b9a3fac06e91bd044a047c11d808905fa03ec83980cd018223a2066c3e5016e0e0c8de8325005e0d5c251885312ea3bb41cb8d7c818f18ec42491c10b9a031c151817303060be445340c78c76212417c874680bf18ec424850b10da0a8c0858b8b0c82218c2fa831880af18ec424850b00ae031c02f886d11660a8a063c249042a2c8204ac0b31391017e02b8553018e212410d863b0c820e7c02f829f0e6a03343a58215008e05cc4e4841d01e9017e10c86410a1618ec10487b30aa6025406388490b9a09d433c824906323fac0448015004647ac188805f02ba2342063c2090f6618ec32088490a1604242bb821512f9015e10487b31092031c02b8669078a12ca02bc50b0c7608243d980c70aa6025432082190252085493f8d850966171c00e85bb081649fc2a98e550e9617d41da831102b2015a094c0c710920864285863b04121ecc2a98095043619042fa85d3078a44cc6b4876b02ea04a40a28551062105160a288c08253103c07ac4c507d9031e285886d043635a41f540958bce09241614057873e108a01ece211cf210d4769402b805600f4183830d05c215542ac8225036200ac186830705c200f4834830f113a00742868f7905fe187446c403d861a00ac18384dd09b606ec01e867905c100f610d8082805708a4005830d005600f48348057076900f617f84dd061a00ac60a8129070608a4339803d0a1a09dc83b8ed314263c0201ec03d0056137417f830d182a0c3c114800b025206ec26d86790a561d2c04a8f95090203a42ab83070936012c5f280cf16121b2c415836114f902561da927e807b143417f84dd061a00ac60a82291cf6066401e81290706002c27a86732022031c15083510e921e141a788150ada09dc75e85e51d5100ae114850d09ea14ac339803b005603d40f38039042a0254030829b0d1209dc1318f1f1b063af478c815115190256015820902520e0c114809481eb00ac094830d03ba0bfc00e824500c20e0c1148209012b143407a402b845204a42ab81bb09ba136c33c8307061a0bfc8348f79012a) (ReplayFast.packedGroup 6 0x423c1088573010a0bec13d91bb0c62484c01980eb0a2904463ad8f7f1369042e5558f7f163103d610f80f500422a4207ac02113f203d41858021131e0b1c08583dd021b2ad41ff821b1459042e07a830b1cc61dc47e282c7021600844c78ad90b1612e429c821b145a073c6488a71039a0b44705410b80422a4418580f500422eec4c7822323ca1ddc405810b0972040c2a383dd13c227e2085c021131e2eec8f2858b0b1a042c10d8a32821700845dd810b021a27b475089de821b008483c84591265042e01083dd15b103d6010822315e502a64c7898b101e20443ef877b22064164541408f81d202fc10f802103d603fc0964073818202fc11182e511f22162008c22300e22a12003c0a900e6023c00380110732003401080f5190a308a07ac21f05be206c6db838e815301cc0088399001a087c0548edb217e05cc07a821b02d63a8c4ec40f5801a0044003807301523b6c1cc90bf02e603d41ee864f054e086c0b58ea3137641ba07ac22313f63a8c10d816a815300340088007011e01cc10f83990c9e0a9c627802104362c1c010868101623a14515408d84462c442258b1680e7023c0108073194201cc047802118c60044003800d0c9e0a9c627901d00e60e64010842b1db642fc7ab92cd02f605cc088810d070a1b5c16b91510902291c27440738022001c0068021011e03d4611864f054e313c80e808d07320f7410f821b00e61a0458380a9016228ac2d5831523ca1dd43bc87710eae1f7c3d28fc50216105408a8af715b22b8c6489075086607340d38dbe822b112c4158ae90cf60494273410b80422c1c1538c2307ba042c1688115089620ac5748a510cf6048e092826a822b2b645718c9120ea10b40e6875482171a0416b8279084a120425d8ad9039e29c207ac0111db6087c385810b01ea01ce10f808f000e00441cc800d189e01ca085c21b0182004476d808f073203d4966816b082a0de2046c1fb011903d610f8011001a3b6c16f81ba811b023c00380110732003410f808d0c9e313c153807380e602c6010822315262bcc415844b09022b9454792cd08023fd2039c011000e003410f808f07320f7403988d30b16163410d8a2880e7008434083dd160e2a445458f57259a162c8c7840100e5023610f808f000e0034046821f0042088c705821b1ace24645848f4317c9023e003800d011e187c0588b3d043e0232058c08f0c3e0642047c00d000e087c0588021011e222c5c840a9861a0932047c21b01ea030405f821f0022001c00683dd073202c40258021044607340e180091636192485f818d0d7204bc05482d106160bec4c7818b0216120404780cf14da2a4450f88311515042e10f8021131e00441cc83dd001a088c05b8b75011e0902054c007001a004410d804b03862c6c0608009039a087c1cc83dd004202dc16b828f0152042c736884b041e2dd2054c0bf018206340ac813f015103d610f8007001a02c4046804a81630a9c49c83c280a703bc0674007800e0c3c20f800d061a087c010821b0be245d4374804b007600fc16c89c301de25ea01fc0211845001e07a861f083e3d1c10d821f004200fc06080bf00220e641ee800d044602dc1ab8419082617d4966831105c643e44298d5916ea014c153863d0c860b5c3db8115003e3824501818d0cce02c42b380070736230c0778dbc822b087c010820481eb086c01f821f0bb6003401087e10832045407a82d912510456577804a81eb087c010898f04462c245f28cab0d960b2457e8a5a807f087c287801107ba0084111803f0db6086c18587810bf900fe0a580c1083e00441cc83dd001a10642098ca50bd217d46288a871dbe086c02992cd0c3e087c153863d05ae0a940e6803f015302dc5ba821f0042088c3408073011f03d4903877115b22d1c516403f843e008400380730d0228ac19387711f8a324456f8ad709062b62003cf47016e3564003808f0e021cb46fa81250ade367a008c00d00420fa40548123043e08a40d2863d0832104c287841f0bea17c4321835b0022005400b803f0182038408a8161027a3144652836b04360b5c6138f68822b00841f4803f0c861ab42f8863d043e06ac08a865d003219b421c4115843e0a9c0108115052a08dc4458b028357087c01083e9015203040708c030c5e0dac1eb9065054a0b5a0d2c1a503fa08a4091821f03560b5c309800d189e40741268021045a08dc64281131f1a1fb47b892b51c1108de01089d0845b03040fe8123043e06ac16b802107d202a44e88113046d06960fe8123043e06ac16b802107d202a44bb8113045a069411bc65304361872116c22d03fb048c10f82a70042088c0fe823713f507f6091821f001a06ac16b82a700420fa4054888b052a0a3c060862f00e23234425804502ae12920d5c1230452003416881fd047606ac445423b8246088c4fd81fd0042087c153823793f23d244ec41fd861a00844e882370452048c168800d0042184418581fd217e300c3f68f551ee238220fec30b046e08a409182d1001a313c01083e902f608ec2068f7103f908ee9668d75079a41c41f34237861608b609182a7043e0084114800d12ee3d5c308842b189e08dc11d822d087d08ee0bd83e9079a41c473f42378856300c116c4e922a108a6091821f001a08a4046c2e102d20232114c123043e09ec170420f91ca)))) (q (q (q (ReplayFast.packedGroup 6 0x39040398901089a097c4e34073938a11545ec4017802e0f7410d821f0006029404b82e105ae191c039409780060e7400b86150a72012c10d821f00421a046118b071456498436380b0802f0e741c180070006038c29c821b043e008411180b7002e0b5c4e58f790d020c7c73d8199059e1e7403d8e56807f057c7364017873a321400b821b0c2e02340608011043e000c0038021012e055c4418b8b06e6009601f804a802f000c04680c1017e0ff4008821f05c2191c30980a306fa009407e80170cd20c42012c21f00060b84323861301460df42a9855907ba009404680bf01ee02e60f586ef1405028e2a9839d190a0f74001808d043602fc008821f000e008411184ed1f7a471c04b815f164607aa04bcbd31c59023610d80c1017e004410f8003000e088c04680df01460b8416b80eb0c8e025c1ee839d09aa02e46428bdb124a11a44384097843e000c05182e101d6191c16b821b018202fc0d8809701c22072075c0b90436087c00180a305ae207407582e1203a184c15380070852120405f80c1011a037c01083e901de2f6c27284eb01ea05ec1ef92b5054903d635a88e91222494479c886881df087c00180a305c2313c0038429002200845db887081d7087c00180a305c2313c16b8613000e02fc060808d01be086c00883a1256a02e440e82a502f60d4c2728bdb10e102e610f800301460b5c0038429011a030405f8011004220ec14882fd176e0632051c003043e028c4e5829c814702fc060808d01be086c003811f014632945ed91770c2d028e00384290902087c0018021014a012c01d82b7160e028c23f8b7a814b087c0018974812f001c21480bf0182023406f80110042088c05081b108d22f6c21d8c5b10a102360038426806713942959192802b4b0c00a89c5105500460018011006645d2008c0330022000c10f86e9004224a4025803f043601a600782d8806717c4008c21f00060044374803300220a9c55140338022087c00189ca80230c3c17f8010802b2f3451e4011806600441ee821f14fe00cc10f8021131e00540018223019e2a4c0348097090221849388a94806700441ee8015043e000c003802110561204808842105fe20ec10d803305ae0b8440e81f2806743dc0b14011802a0c3c17f8011043e000c010822300d2033a008c30f002200542408b3b2022242434f86cf0902087c010898f044624a404680b9170a3d3c0528032817313ec611408d8c4a3dfc430401180420fa400a821f0006088c00882e105fe0c3c067806909021214666866511ee228a034c82b07362a4c3f88a74802300841f483830ce6001c48a8010802b03ac10f8021061e263c3398003000e088c5488a5515e6033c051918500761de451a889d0e2e023480882ff14fa01a45388137002a086c48a8761145a27e405c83ff07ba0eec00840eb843e0084187898f0006088c17086cf01720f7456c8a9115e6162c25c853914d102e610f8021061e263c1118a9115e604344fc40a380a62952046c48114aa033c0778f63092e2baa001c30d000500ce5798f4f1525004600380b700223aec6c088b91dfd004600392530b0a20043808787069635e4018827c800700cc17d830301ea004436480030616001c05b821b006e26dc4f189d303d225bc43a858d0402122483f8cf3032e46443eb80910ec6060437d90f10b82145c390403381ea00cc042d06b067500ce00189fe80230424001c21b01ea0c2c00880030066087c042882b1efe008457e40858d9200844c78bbd09761f6c3ee88211016008454a84570a86097434c87ea80670c2c07a80110006087c1638021131e264c1668aad010a0bec0ec400380660b1c019830b0042087c4c7801101ea023417d800314ea021406740038b1a0a9c010898f0d9223c44ca8a7b0c262f84098896107ba2a6c5de80a3000612ea046c0330616008410f898f002203d44bf8a23010a0bec50d4085a0fe1f644028fc1091233cc32d8309203e3fcc2be8d00806703d4046882b043e287c07a8011011a20ac364830b0042087c4c784bb0fba202c3eb8fc500660f7400380b70b1a3edc2d68539019e2a5c5458843039e32448478a65039a0214168888918fa358a046c30b0042087c00880f5000e12045de85f5206e3d3c21484210eee3dc44058a2b085e14e413c8ac480670c2c10f802100e224ca008c0f5043e0c2c01980b9011a3f8c008408d84461c241638818806700cc10f80f50616042c0468bbd058e17d45628f4f24c20e74058408d8216023418580210066087c4c780f5044604444ab8b8b2132089c11f83f701d50446111882b1525042e04683dd01ea088c019821f1f260c2c010898f000e0a9c16880e30216003c08884bb10561f5c5338a21161a2a62088c48104f210a2085c007006e088c05b8ea312562e2408590370ef21f7c1fd8afa82172aac510899110862a62046c033000e4ad41d0830b0042087c4c780f50446154c7bc8dcd1882184c8e082fb044e03ac04683f9153d03ae7c984bd240e1f5c555899114ee1d8c87840b984462b4c4d08a85058e1d6a019c21f044600cc1ee80f506160a1c0858111002100ce07a82230616087c143810b02222aa422b804b061603d410f8223050e04445548fcd0fae3f1454c85a50042263c5108591132212240518c730636115c05c8843000e288405185911322) (ReplayFast.packedGroup 6 0x4de37783d482631bbc2c7412d8002344208fc001183d045e00088e2822b000435941138dde19e2088c6ef114500663778018821f1bbc2e9410d8dde050a085c6ef0aa1042637784f2820b1bbc26b40f98dde0cfa07ac0011a6d03be37782c281d7000411240e3800206ba070c0011275037e000893c813f1bbc04f40d180022502066c00112c90306000894e817f00044a240b98002256205bc00112a102c600089428153000449f40a5800224da04bc00112d1024600083ec811f00044a3408d80022522041c00112b501de000895280eb38fc0fd8f1c80e738c41318f0080d3003c328406590da00ae007802a80af382c007924100ad007e00f8a8880bb09b43fc404d8002306c1f6403f85760afc4fe40258002020a010c001129a27f200fc00f0de9005e00083f0802b00041f5401180f6140402683aa800f143c1c4400580ca00ea001c507076d0006002800f0436030405f8015002e04fc0c6801f00120094495888b043e000c16b8113054e11740a58011000e008411180b70d021bf44e88a2b160e000419583dd0742329424c86ff0eea1de41ae82b301d21f3c38787a5091a03e483a8ad4804b005c06080bf002a04fc0c6821f0006007c16b81130042318c4b6401f803e005c00a8005001e004410f80030042329424c841718ca3fdc494401f802a0014007821b000e00844bc804b111a0b644e840178436087c001801f004a359c84c89cb002e007c10d802500d20012012c015000a003c06080bf043e000c003802507424ad401f83730b9a27ba01fc007000a003c01283a1256a007c7058016804b007c00a8005001e030405f821f0006001c010802512224ad417e81050bd2229c1b9804b1c1625da012c01f002a052c002800f0436004410f8003000e008411180b7138a012c4bb83ef0552066c360832b0eee202c09d8acd00ee14fc617401f843e000c17082d7054e0054002800f043600440038021002e007c012803f083a0bf402e8073002a02fc0ac4073808e280a02ec63d0c861db42bb88ae807f0acc1d089111259009600880210902087c00182e1000a190c16b82a7002a003c10d80c1017e001c17e80730dbe023c07b81eb13a202e408781c51071005e008821f00420ba48a84015800a003c10d80c1017e004410f8003000e008400a8017004a0e8495a803f10a6128c704805d054e39fa02ec007000a003c0108003043e004405f80c10436005400b802507424ad401f88530946382402e89cb1cfd017601f8021000e000c10f8011017e030410d8005001e005400b802507ba0e8402e92b502f6044c1a98117019a338a01fc007000a003c0108003043e004405f80c10436005400b802507424ad418880b70cde0bdc0a091dd052225d4145402586221c14012866f05ee24140a091dd0522382a012c705108e128c52d80091c11005e10f801100060c441718007006e001400780b712221d4c95a80171cea2ebc7514017800e001400782ed0ea624441c1801502f600dc071821f0022000c18880c1017e33ac3968701002e19bc17b814123ba044c2a5827c802f030405b827d01220f3403a83bf033d005610f801100060c44002800f018202fc010818d05de051c00a801706e639fa00ac21f0022000c18880c1017e06340a3812f00420014007821b000e4ad41d089110e0a211c4e28869002a00fc0128d671926111201fc005001e02dc01f841d16e900fe1c88dee804b0fbc15490051365005e70582e105ae18f41524005843e000c01282d7011a0b8430980a5012e044c01f8005196a1ae400b80e9043600841118ea313f6101442b819d13b62fec4de40a5843e000c01282d7000a0b8465a86b9002e0234074821b018202fc008800700424ad4137800907422444642818d025e07ac382831105ee211c52280a515062b44802899e814b11fc4b5403f807e087c001802505ae00141708cb50d72005c04680e90436030405f8073004227e442b89f4812f030405f8011043e000c03c403f843e000c01282e105ae184c04680c1017e004403c8003043e009416b80051256001c01b8289011a004401080b7052200fc73a8e0900f6425c33d8c7d1cf901e60c681eb1db20a92039c81d02261874177818c804b000c10f8005002e086c010804b0c9e00946b380d1000a000c10f80170436193c0258007111a00846504025800a193c001821f004a005e153864f0dd1001610d821f0006088c00b856300e6001415389cb06e6184c422400580e6000c10d821f000e01e440e82d70096001404b80a3872639ea04bc003043e008452085390436088c18f4005843e000c10d807300f2207416b80c10446005c2b1816b0142001c0718539004202dc0028a4b149228f42b28a14800b08ac73d87490f3a001403d8e5723a101e60398223002e158c30f80070006023401b853901d2086c05f8011043e008403c804b05ae18fc5948097080e317c79886bd1f6e2044054877b03d6461407f8f6a812f28c422689271c8101e6010801713a101de566842f144d01ce11180170142158c001808d0436030405f821f000e008405b8f7b114e184c177818d110603fc08982910c9a1ae4039804b07de25dc18a819b06563f4492488b70ee231f403c807702d901ce0608003011a088c00b80a1017e229c1778f7b031a044c447821b1106001c10f8021138a)) (q (ReplayFast.packedGroup 6 0x20ac240814d021e0b7c70584b7090232840a6c0eb11ba053410b410f81d6023484c916d054e20ac240814d06161dac170811311ba043a08fc30f1aea100425b808d05d23f8a08dc2fb0101045e075812903b223bc0e78438821f085c07541079fbe3b0a082c58b1ec904062ac8113049215e207dc30b0101026604c838081e339ec1ba8e22816302c471e82051e3d036e26c84e30a5614bc29981bb02cd02f62da810e81730a040308080804f020401382c4816b1c54034c3030101014e10586c30326177c029871880c718840b2405b813a162c36583150ef21dc43bb87a510160f2487180630a3215f42bd90b30a9e195c3f781651eea181c1b4404d9fee003c930403191961de43d290510ad600c448e8051013a03ec5218c0902020d0405e403d817200f4354806924c100f605c8bc5004a00f41cf88da807b06b405c86d9003e00941ec809301b60c0c10c8b37007a003c2ac81d3014e109c306804d081202d201ec3831c1600f402d40db835a1b6405c8025178a0f6439380f1083a498448982030af103166b480c081730b547ed82d3012502de2c589f281371ac48df402b805617e42f890830dd20094414818f210605541ec802b0be217e42ed849f0ce6033c046822d0eea1d5c410809b01722b9c0628a51016e18d4029814f0a7a1b9205cca07020e041405c80bd15b902de0628ad5123a02da04dcd1b023e06a408d80bc8057126c368868d0cc60c1c1868b3b20223e6426281730136029c015806e8137126c36884c502ea05cc06d83d90d1a19843318307061a0bfc59d90111f32127c10f8f6f0136045c222837723da079a08bd06507ae0ef43168a350849026e26c846b0a6a026c31683d681b7126c368868d0cc20c1c1868f99093e19cc00a81550222036c006839906aa06440b181cd1ede076451d804b019e023408b8d1b045206a2116ccb123ca0412115c3b1012108a653680bc844b1be46f2422384da2132110c20901d5087e6b480ea843b0b2c2288107140e43ac8c684368107020c03589fe80931cc426484cd0bbe0d32004c009009104a6004812883b300240ec406580120192108c009156d0136004804c841700244fd41ab801206aa0fec00906c9065e004819682db00240b641d3801220f209ec0090279070e0048330836300242d241a9801231ea050c0090141065600484b0830b002411c40f5801203d2075c00901d505f600486da812f002404b401580120052082c00915f103160048ae48187002456d40bb94f21e0c7cf87890e061dfc3cb84ff0f4e22e4897913116ca02ec85a40c1801206c200bc009002d02460048090816304640e98e6880df17c406240199b7e07ec1d94009804a0f8c012801900de16dc00480870da617d4860860f0c9100661108018810f067422b8ca100d602e200cc21d004a03040fe82d705c2184c36980b1095e16dc04383710031021e043806e818307f416b82e10da601bc2db8cb508263e340438024816307f403782d70c3a02c44e881fd05c21b4c2db82d7196a17c47c28310816307f403782d70c3a021e1f18228810302c44e3406f844202340fe82a7004a0f8c108402382fa21c2004c00907b60092004c0090046004e03789f28013004c0fe800904f6156c175862318aa3212011c01307060884004830b03fa087417d82a70746023406784df0ef21dc47e2802300d6034404780b7020e082a037c06b0181008e3d289d5137227cc1058c910c160f2a00dc4c10101004e1d181fd054e0884004830b043a02340678195064e1de43d2801313e62abc03780c0802742444dc80d100de2892004c1fd0442002415385a705c20b5c36986130f6e15dc1dd80130046006c07e90f52162461c0a58105196a107c01b8cd70186318c5c8401b84420b8436982d70c2615dc1dd80230f6e002400d86a51212323c18c82e719f60c4200dc22105c21b4c16b86130aee165408785b104450026110821d038600242bb86d305c1002610e83bb0036079428990690012087c1478087161e06345e482f708ba070c1108185039a0a9c1d18f6f0c3e1b4c48484c706220b9c238814b0352056c56583e9070608945058a3f04523d3a112c2250453318c035812c844b169c7758d4f1a9213dc2a487f70fa202347a7848c8447088417082d70da632d210fc1e31236078210dceff1c7a243483b42119e9e0672107c24f113905e671d8e3f1c6605e471a420584c600ea0d0cc8903421d02100c1fb1d2d07f6117895e82630444547402b85ae00ac006836280570bfc3678131005649e2058c06b016102562d18094801305cc004412183ea04820a1c4dd028507e606c82dc83e713f4630408d874a02320a7c2bd029d07a610a8366805b012c1c6802c814708cc051838c83bf22c408c8d9c83b3077c07540698dae01a20e7c5c90cda027a0e2c00f085104a610a80ea81cf1bbc0734001800204a20dec6ef078906ee37783ae836b1bbc1e741b180022c9a0d7c001066d06ae0008394830f00040c341a78dde07e20a6c6ef029906960008246833f1bbc138419d800206d20cbc00114110646377853683170004497416d8002208a08ec001023905ae37786e682c71bbc45e41618dde22fa0a3c0010d7d02d600080b482871bbc1c34141800206f209fc6ef1de903c637780f0827b000446640ad8dde02b209dc6ef0469) (ReplayFast.packedGroup 6 0x7a2038c03500623f4445b92490176395a031c05901d6015c13980a1050a30547f58093037a0bf4550821301c615c202cc0eb00ae09cc06c807101ba105c7c6805900e607740f481d91b5e018c0be405980ae09cc03884171f1a17347f58b6b05e2107423d82fd01ba176c0408cd701d60824046803501d2089c02c891104222aec365807d042608542b8818f065a1dd43ab887904d101f670581c7241625c44f587251d4a0ea2038c0eb00ae09cc06c864f00fa01cc109821503ba07a414c829b03d601c417782ff010715c4261817c80fb015c139806d01020234327803f004e03ac0398213042a0a6414d81eb00fa0bfc55d80218bbe008203ec83b06221a2421040739c1600c2038c83b23da0c442108f270d1101b60408d1504be2c7a031c64f017a105c7c6883880af01b402b8275065e0b8402b806d065e212403883a11f96031407585cd04ea190c31e8063173e17545c0801d0d6e0e02031c06d00ae0cbc424807107423f2c06280eb0c86212406e827511ba23ac031407180ae0cbc036827505c2015c03682751fb6015c036832f051e031431e864301d6212406e827511ba23ac18c831101960fa202bc06d001e09d42e68feb01ba176c03883330062020c10c805719c623a2038c06d001e09d4040808d0062017c07c8b3d07260c5415d803b03f63c6c0088eb880db01cc036826d01020cbc038838300fa14e4075808d04120c5490581ed04a60212038c06d065e01cc136808100e201f429c80eb011a00c4104831503da021426881d4810b02146a18db30342369a042c2631ada3a9c0088e7680fb01c4036807304da482c0fd81ed00fa006438f8db080e301c4018407380da00c4197826d010207ec0f680eb044a094c039407d81ca109a039ce9b04c636b2036c06d023200ec058826300e6360c64d80e10726099c0fd80111d7901b688a8fd91bc5019e131825680c70c4407a91ea80b7094464f403d981e00f40f781d080a73cb40838d8680a3002483b403d9cd607bc7564031807a0d1c018403d814e27fc01e803113f202d417c89d4807b00c4053803d13fa014424e8491019e037c4ff805300d101465e28031810a00c487a80a713fe023401880df019e021430f802510ee082c1ec80b7041621ec1c1819b20ae0f6402d89f28063037c04289fd00a2034c05383d901d6082417e89ff011a082c908877710161de43d2877105961d8c105808d0d9621ec43b89f313aa02742c59051020a438c4c2818100fa15ac29e80310c0241b4843405180da279405389ff011a02144fe80cf041648443bb880b0ef21e943ba87b50d9621ec43b808713e6162c8288bdf020a438c4c2806300fa15ac28c805100ce14f44fb821d026627d2043c3d90109018e3b988050ee20c5432c80630f41021604680a7010e02044fc808513fd02ce0098ac4810f023415e808d014e082c06f89ff13f2068c40c83f918c6279408f8086814f00ac1868081060e023418782bd12520c8473f40958432006a041c3030dae0864705835910be036c0f1405b80b6413a026c30301d5007e6d081ed1b61006e4dc806b01a1002e009800d001e245400586a31f0a065c08581eb01fe004c0078081029606541c1800d061e0bf41828c15011a1ba4066868101e2066418a8329075605bc3bc400b81ee03cc0cb830502161f54374800b03d5004e007810300260c2c48982fd060a057c0cb800d0216108410b883b0201004e081800f0aa61564006804d1226006c1ce801f01d6004c85f8dcd1165004e0068559001e040c026801b003e004c075401f92260c1c36b81b50e7e13ac2bc822b22f6128c210401b807a03ac00f8013873a02540068219011a003c2ac83830a7200dc0598091030e024c05381a70c1a159c00d808101e2272c3a487310336227c009401b849e003c00680b30122086400d81b300560e0c10d88f5010619ec71f90771e01006e0078913009a15640c381a70af2006c04840b3812a086400785530ab237140598d6907b20404186830b026a184c06a8edd02f604e40a184a318d219ac0894139811a05ac4298fe3027104d618582fb001e154c006927f1caa038c0c6814908da076a080c1030aa604d4309897501a902560068219001e244c026810301b202541398101016635a41ec81e90d9e051c14c81eb0622090c08983b11c59051e08182730aa604d693f8e55076904060488187012607e204ac0950202061c2e8410382060bec181830b01d60034007810301720c341ce813501262f9a09ac091169a3712081c081001e0384021c12b008503860ef804a8067149c1a48032815702ac07540cd87ea15fc0d88aa4815338547228e490de63552052c06b034901d677181ea804f3c0471f8075241500260138303011a01c44fe800902060eb400440278102043c015800900e2040c4fe8027011a116403688410151009e03889fd0012009c040810f0056086422c806d01c202a42ef8d2e812f025c05280cd028e3f82087c383002d001608c800481f307dc74140ad873e3cfc79e8def01d639641048d8b1da2098c7ef4087810e02b404685310fc61dec36683a721320a9c1944087815a12dc04340ad826a12040469207021e02b41ab80f7038902b60878559087a184425b839d0122100c05680f91392067c0894135811a20ac15390990e15043e046810f026a))) (q (q (ReplayFast.packedGroup 6 0xc0e68383000a093c153832f011a137c3ba87390eae00640988311003a03a4132826b0372089c2ed85bf05ee313c438817124ce00c406b81ff005e011400480a51cc10076002824f065e006407582091fb60a3c30980070c8617cc08b4007849e33040034019865e005637580048013000c2ed8a0d00120ce47f7877f0f063e7c024853b0a861f942bd88168013000c2ed8e4311aa391411e8e14800f30dc0018383005220fc15c8c890e821e443c38a79099e0e6461c915b07820242002c031054e02041858303011a137c3bc876f05f60c3413d8279000a014402d400586160c0c046830d00b60c0c153808d09be1dd43ae873904f609e413680251e8e0a9c1cc800700d600140fa816d05a20102002c003141a399470e807b0009001e0018d41024a355a002c00303fe399c7158da11c3a032472840038012000c0028007001a003c05180f1122a00640cc80150085001e018800300be00240fd80070042107c07c81c105823ae4044801580d622e2004c031001200340078081009a082401a891503961c943cb9115000607dc00f8d788013000c02c80808007009c04082791e8e09ec001800d122a072c3928797065e03ac1048031001235a400e90770706005200ec1ed00cd00260018009004e02041688279001a0cbc00e80ea8013009c040827900060034018827b1e8e24540e587250f2e011c185832f01d6082417d830d001206540c2907703da019c109862303ba00f4036405180d6109c2148491011e0fcc24091a500ed00f60ca800d03fa321421382db0305000e19780eb0412009c04082791e8e09ec018800303961c943cb8063007a014c02882d11eaa244483b4051865e03ac104805100a500f6013808106160cbc0758031041209e47a3827b0006072c392879700c60734153808d061a00f416884df0eea1d74020805b833a01ac0a08fe280834aac36a8a6d0c9217fc146806b017d00f6018832f01d60824013808104f23d1c13d800303961c943cb80630c460a5c185818b042a084c153808d09be0c34020811d073200f2020c1c3022a010409e403d990a0f6401e80c31a3641e456e403d83f60234056889f0351009e1278005065e03ac01e802702ba0b5c31f864700b6057c03a9043052a01fa02dc027007a00c40ae86470c7e093c19782d701d6001402d802b0622017447780c7023901766b491bf018e005202dc6470c7e093c19782d701d606bc03f8583042604a44778a2f02220192013c24f007a0cbc0758209006206fc0e0800500b601743f0841d05ae190c31e806100ea410c14a810f004d01863f0863d0c8617c403c405d80b6093c01e832f011a00c4153815d05ae3304627901d0c261a0412683270ef21c5c074832f01d60824002805d052a01d41888871019e0bdc097885302a5016e127803d065e03ac0028045083e057416b841b01ae313c80e861300de21c40858075052a085a01ec03d001a2124030403d8062020c02d814b00620cbc12782d7008e03ac1048005007a084c0ee82950212056409381ab03f601ac0968eea80b7016c3f0863d0c8617c41278079865e0b5c2f980788107093c018805b0a1e0cbc16b87e10be2190c31e807901061064879408380620cbc127805b0a1e0b5c3f085f10c8618f403c80eb000a005c03e807f9ad2024203ec4130a1e0cbc109812903b2077414a85c7013e0d5c2bb81090116039a01ec1bf000a3a8c4958189007901e619780eb000a0c4408b91bf00e33f9c0e74061865e03ac104806080db084c19781c3022a01fc086867080cf08c474c8c891ac9018e73a8ea3191224aa013ce75004e3a8c440892a80c3001403384cf057220fc27382590342351202ece75004e3a8c0d0892a80b700140fd8c36808700141198ebd04b23aa2010c00500c2003c02d401f9d62322477f4019800a028c90580f0800f00141198cc8800b018c0108019000a0034003885f05f244ca002c01900c60204010832f000a0c140bf401980321734010850f01d60924031841f001a001c20c801f0062010c59e401f81ba1ab402e82f1042e178c188401980da018c010800d01d60b5c1498291051e006402280d9083602bc3ea8b3b00f24074191401980da018c16b828f0042003400f80190061007e036806305ae0a3c0408021001a098c00f803080db018c0408021001a001402280eb00e6085406c80af041a03f406b815b0ae1018e010826d049e003402cc30301d6082402c803100be07ec78d8fdf1d7101661818057811a0b1c018401d842a14ac93f8d85003a2362029c1fb00a5009e0f68200803f07ec00f4013832a004c050402180ae09cc0108fdb00420a4419780eb00ae009c010805702ba0164010805704e60cbc075828f1ad2036435786470d4a1674031811304860c44015809080c7008419780eb051e35a400a40598042015c0ae805704e60084153808101d2089c197808d09be1dd43ab82690bb603ac1478d69030e32d2013c10b03d5008602b827301b2008419a82f904320c145b58c150d4e139426e81d3006222740f28f448043015c139808d00b21cdc15590c309ca137417f8021004e004c47e4027913601ca010c08103e6193c036803f15760084013405981d6023402b827301020364074822700b2018c1c18013032a00fc60a8feb09be0bfc3ba875704d201c410982150106) (ReplayFast.packedGroup 5 0x19610480c0803735a400d40638412065a030c24f02fd017e10488e880bb093c51a405b9a7e006a014c24f1fb5000e001802880b3093c7f54053849e3052026c2790101012e0018d908093000c7074045800638c2021c0031aa501060018e3c807f000c709403d800607fa01ac00304c900be001826a805708240f040278006393a011c0031bfd00860018e3e803b000c70b40178006394a002c017000a0c3433988ed0006001407586e9041238ec71e8e131aa613dc3fd8b64802f005c00e800319ae0e0c002808d01d600c4104805f05763a0c71e801f1c25007600e8017000600143278413011a03ac018820900be0aec59e8e3b1c7a384c71a8c8907321d0471987910eb1007e644873b0695007600b80eb00060e0c0028209011a00fc71d8e3d1c26012c6a98c890e821e443c38a791c620e6471987591c6a105434a4017810200140598081002e09fc00180050d29005e001808d0afe0c2c075800502ee27f4705805f03160cb43bc87df002a09cc00b801d00d6025a00ec00302ee27f47058f951b5e2cf420a839915de05e200bc003141a082440d8f551c7638f47098e3f1c4238cc2df89f0802b000c34a4005865e001c00b801521ea00140038016800b0054002824f00560c4436a80eb05ae330446e86a511d617cc0384007865e001a004c0030152392a003c009000e0e8400e801f004202441b783d3015604fa010c0f701e640ac08481370121007e002824f0706007c0038023003a0e840048091188e0db40468681054e0c9c3b8876300421204250849910562bdc57580ed22de0bf453e40218846088c0928020803f00743408007074200240028f55028a3f2c14a8003011a0a9c0ac8327085200843ba85db0eae048a00ec009000a093c44c4007800e107c00f40078012007c20c85e318a2001c1aa8005049e0c3c09d801d01d5007e00f80078012001412780eb05c20b5c1048613051e0a5403a80070c8601f2011c00319ae36446d18da11a8236640908a788033000c1278029099e20fc15c801914f219cc3bf83110f2e45a2010c0031cb6353c6ce8d571c86320c70d4019899e20fc8f482b880130cbc00180eb04120064004838300623a8c4958e7519121d043c38a792452106400fc0eb1ad200141278cc10121007646e821680330cbc00180eb011a0024002824f054e137c3ba8757003203a413582650bb6089c1708131203a313c01182168033000c075820900123d1c0188ea31c1224ac73a856d1912290c39e860502a21ccc0eb8d9080130cbc0028009003a000c046812901d2093c15384df0eea1d5c13582650bb6089c1708c4f1fb633044798e6c8013)) (q (ReplayFast.packedGroup 4 0xe0008011000a000c01880b9000e025400982f9066601640f8803300be012c13080488007001c04a831b000200140068539000500460348007800a003c0034009806e24541c18041008a0084021803f0696008c19c81b71f3602ec03d8789009e1bda003c005001a245400083830442015c02080450086007c01f4003870600ec0208045007e00440214001865e000c0268005001a212448a80e9054e14e41c18221011a00dc000814b02ae057c17e815b00523c3401890f30506154c3408009064e0d443ba877f0f061ce43ab8f5b1f3e00f40178055039a006c0338099002e009c7d8801c800300140468003009a03a442482a709be1dd43ab8035044e001c31f85530ab200543558129000200a4208809b02c230c200ac5590aa618fc07784b5018e30c2003c169000700140068007008e03ec0a5884900523c3403185530ab200ac41f84cf00062d8415c4007800a21240068015007215642a980070706019400c804718ae00ae147842718ce016c8d740158dd6001e0028849023600c40068221011a0a9c29c84df0eea1de439c876f007a073400d803100a20242002c005060a001c0398007002a01ac002809500ba083c610802b03920e8430d835700c20ac200ac007002901ae03480048017093c0054033849e00ca033c24f139d) (ReplayFast.packedGroup 1 0x94002800f000e0254001801100020014005801301d2003417c8053005a083c103812b0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28273 : (runProg 6 (evenMask 217) (s28273,get4 s28273 0) p28273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h38 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,(R Z5299 u84 84),Z1037,Z1037⟩,⟨(R u106 Z2110 106),(R Z6232 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3019 63),(R Z7178 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4244 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1338 u82 82),Z5711,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨(R Z3201 u30 30),Z7328,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4616 u38 38) u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u94 Z1536 94),Z5826,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2547 49),(R Z6656 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7651,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5093 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6108,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6980 u70 70) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5461,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6280,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3073,(R Z7215 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z318 15),Z4406,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,⟨(R u106 Z2393 106),Z6534,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z7392,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z578 12),Z4714,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5890,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),Z5154,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6146,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u127 Z2850 127),(R Z7050 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,Z5538,Z1273,Z1273⟩,⟨(R Z2237 u108 108),(R Z6320 u85 85),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,(R Z7248 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4470,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u12 Z1408 12),Z5774,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u104 Z2495 104),(R Z6562 u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3268 63),(R Z7445 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4804 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6051 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R (R Z6884 u70 70) u82 82),Z2664,Z2664⟩,⟨Z3524,(R (R Z7848 u108 108) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z879,(R Z5222 u84 84),Z879,Z879⟩,⟨Z1977,(R (R Z6174 u82 82) u85 85),Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R Z7081 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3729⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4138,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1304,Z5587,Z1304,Z1304⟩,⟨Z2318,Z6414,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4554 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5802 u38 38) u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),Z6599,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨(R Z719 u70 70),Z4894,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1783,(R (R Z6084 u70 70) u108 108),Z1783,Z1783⟩,⟨(R Z2697 u84 84),(R Z6919 u70 70),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3585⟩,⟨⟨(R Z964 u84 84),(R Z5266 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2065 104),(R Z6210 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2986 u42 42),Z7117,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,(R Z5306 u84 84),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6248,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),(R Z7184 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4336 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,Z5716,Z1356,Z1356⟩,⟨Z2364,Z6470,Z2364,Z2364⟩,⟨(R u94 Z3219 94),Z7333,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4638,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),Z5857,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z7662 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5129 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1822 4),Z6120,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R Z7005 u70 70),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,(R (R Z5473 u38 38) u102 102),Z1236,Z1236⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6288 u118 118),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3086,(R Z7223 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),Z4418,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,Z5750,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6540,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7411 u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u12 (R u4 Z583 4) 12),Z4722,(R u12 (R u4 Z583 4) 12),(R u12 (R u4 Z583 4) 12)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5942,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),Z6691,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7762 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5160 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z6151 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z7055,Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,⟨Z1285,Z5547,Z1285,Z1285⟩,⟨Z2248,(R (R Z6332 u85 85) u108 108),Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R (R Z7255 u82 82) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4506,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5779,Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6568,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R (R Z7463 u85 85) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R (R Z4850 u38 38) u102 102),Z669,Z669⟩,⟨Z1712,(R Z6062 u70 70),Z1712,Z1712⟩,⟨Z2668,(R Z6891 u70 70),Z2668,Z2668⟩,Z3540⟩,⟨⟨Z888,(R Z5231 u84 84),Z888,Z888⟩,⟨(R Z2002 u40 40),(R Z6184 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7102 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4156 u38 38) u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1311 u30 30),Z5606,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2328,(R Z6430 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,Z4578,Z459,Z459⟩,⟨Z1466,(R (R Z5806 u38 38) u102 102),Z1466,Z1466⟩,⟨(R u113 Z2533 113),(R Z6611 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7623 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),Z4901,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1789,(R Z6091 u70 70),Z1789,Z1789⟩,⟨(R u49 Z2705 49),(R Z6929 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3594⟩,⟨⟨Z969,(R Z5271 u84 84),Z969,Z969⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6215 u82 82) u108 108),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u106 Z2994 106),Z7144,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),(R Z5310 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),Z6260,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3050 127),(R (R Z7189 u82 82) u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4374,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1370,(R (R Z5721 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u106 Z2375 106),(R Z6476 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3233 63),Z7342,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1549 94),Z5861,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6674 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3437,(R Z7679 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5145,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1832,Z6130,Z1832,Z1832⟩,⟨(R u63 Z2826 63),(R Z7037 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1247,Z5497,Z1247,Z1247⟩,⟨Z2193,(R Z6304 u85 85),Z2193,Z2193⟩,⟨Z3093,(R Z7228 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4434 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,(R (R Z5755 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6550 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7424 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4759 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1645 94),(R Z6032 u70 70),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2634 113),Z6700,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7768 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R Z5164 u38 38) u102 102),Z811,Z811⟩,⟨Z1911,Z6159,Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z7065,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3706⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4016 u38 38) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1290,(R (R Z5553 u38 38) u102 102),Z1290,Z1290⟩,⟨(R u12 Z2252 12),(R Z6340 u85 85),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3122 u108 108),(R Z7262 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4518 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1424,Z5785,Z1424,Z1424⟩,⟨(R u49 Z2516 49),(R Z6583 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),(R (R Z7480 u85 85) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,(R (R Z4870 u38 38) u102 102),Z689,Z689⟩,⟨(R Z1736 u42 42),(R Z6067 u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R (R Z6904 u70 70) u82 82),Z2678,Z2678⟩,Z3559⟩,⟨⟨Z924,(R Z5246 u84 84),Z924,Z924⟩,⟨(R u104 Z2007 104),(R Z6195 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z7108,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4182,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1318,(R (R Z5621 u38 38) u102 102),Z1318,Z1318⟩,⟨Z2338,Z6438,Z2338,Z2338⟩,⟨Z3175,(R Z7299 u85 85),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4592 u38 38) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1480 94),(R (R Z5810 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2538 113),Z6619,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,Z7631,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z742 79),(R Z5063 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R Z6098 u70 70),Z1799,Z1799⟩,⟨(R u49 Z2717 49),(R (R Z6938 u70 70) u85 85),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3614⟩,⟨⟨(R u4 Z978 4),(R Z5276 u84 84),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6220 u82 82),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R (R Z7165 u108 108) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5427,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),Z6271,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3061 127),(R (R Z7194 u82 82) u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4388 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,Z5729,Z1381,Z1381⟩,⟨(R u106 Z2381 106),(R Z6488 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3241 63),(R Z7360 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u12 Z569 12),Z4692,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5872,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6679 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7684,Z3458,Z3458⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5149,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 Z1845 104),Z6135,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2841 127),(R Z7043 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,(R (R Z5512 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2229,(R Z6316 u85 85),Z2229,Z2229⟩,⟨Z3097,(R Z7234 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z354 4),Z4458,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u12 Z1404 12),(R (R Z5759 u38 38) u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2477,Z6556,Z2477,Z2477⟩,⟨Z3264,(R Z7431 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),Z4767,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6038 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6706,Z2647,Z2647⟩,⟨Z3510,(R Z7809 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6166,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R Z7070 u85 85),Z2912,Z2912⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,(R (R Z5557 u38 38) u102 102),Z1297,Z1297⟩,⟨(R u12 Z2262 12),Z6404,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3127 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4538,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),(R (R Z5792 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),Z7575,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4874 u38 38) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u106 Z1758 106),(R Z6079 u70 70),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2687,(R (R Z6913 u70 70) u82 82),Z2687,Z2687⟩,Z3572⟩,⟨⟨Z941,(R (R (R Z5259 u38 38) u84 84) u102 102),Z941,Z941⟩,⟨(R u104 Z2061 104),(R Z6200 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2961,(R Z7113 u108 108),Z2961,Z2961⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4218 u38 38) u84 84) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 Z1326 94),Z5661,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2343,Z6447,Z2343,Z2343⟩,⟨Z3191,Z7320,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4604 u38 38) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5814 u38 38) u102 102),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2543 49),Z6627,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7647 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z5069 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z6103 u82 82),Z1812,Z1812⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6972 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3618⟩,⟨⟨Z985,(R (R (R Z5281 u38 38) u84 84) u102 102),Z985,Z985⟩,⟨(R Z2104 u42 42),(R (R Z6227 u82 82) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),(R Z7172 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5301 u84 84),Z1038,Z1038⟩,⟨(R u106 Z2112 106),(R Z6234 u85 85),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),(R Z7179 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4250 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,Z5713,Z1341,Z1341⟩,⟨Z2351,Z6458,Z2351,Z2351⟩,⟨(R u94 Z3210 94),Z7329,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4620 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5833,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2548 49),Z6659,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z7655 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5106 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R Z6111 u85 85),Z1818,Z1818⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6981 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5463,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6282,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3079,(R Z7217 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z320 15),Z4408,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z5747,Z1392,Z1392⟩,⟨(R Z2398 u102 102),Z6535,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3250 127),(R Z7395 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z4716,(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5902,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6686 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7736 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),Z5156,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6147,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R (R Z7051 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1274,Z5540,Z1274,Z1274⟩,⟨(R Z2238 u108 108),(R Z6327 u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,(R (R Z7252 u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z406,Z4498,Z406,Z406⟩,⟨Z1409,Z5775,Z1409,Z1409⟩,⟨(R u104 Z2500 104),(R Z6563 u118 118),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3269 63),(R Z7450 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4817 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6885 u70 70),Z2665,Z2665⟩,⟨Z3525,(R Z7852 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R Z885 u22 22),(R Z5224 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1989,(R (R Z6175 u82 82) u85 85),Z1989,Z1989⟩,⟨(R u49 Z2930 49),Z7095,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z4146,(R u12 (R u4 Z146 4) 12),(R u12 (R u4 Z146 4) 12)⟩,⟨Z1308,(R (R Z5589 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2319,Z6416,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7289 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4556 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z5803 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6600,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7600 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4897,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R Z6087 u70 70),Z1786,Z1786⟩,⟨(R Z2698 u84 84),(R Z6920 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3589⟩,⟨⟨(R Z965 u84 84),(R Z5267 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2073 104),(R Z6211 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2989 u42 42),(R Z7132 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1141,(R Z5307 u84 84),Z1141,Z1141⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨Z3042,(R Z7185 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4340,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1364,(R (R Z5717 u38 38) u102 102),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6473 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u94 Z3222 94),(R Z7338 u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4642,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5858,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2569 113),(R Z6667 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R Z7673 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),Z5138,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,Z6122,Z1826,Z1826⟩,⟨(R u63 Z2814 63),(R (R Z7028 u70 70) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1239,(R (R Z5475 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨Z3087,(R Z7224 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z340 79),Z4422,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z5751,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6546,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7415 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z4728,(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨(R Z1629 u30 30),Z5950,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2624 113),Z6692,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7763,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5161 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R Z6152 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,Z7056,Z2870,Z2870⟩,Z3699⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4006,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1286,Z5548,Z1286,Z1286⟩,⟨(R u12 Z2249 12),(R Z6335 u85 85),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3119,(R Z7256 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),Z4508,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u12 Z1413 12),Z5782,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2511 49),Z6571,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z7465 u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R (R Z4859 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6063 u70 70),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2669,(R (R Z6896 u70 70) u108 108),Z2669,Z2669⟩,Z3542⟩,⟨⟨(R Z889 u22 22),(R Z5236 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2003,(R Z6186 u82 82),Z2003,Z2003⟩,⟨(R u113 Z2946 113),Z7104,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4158,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R Z1314 u30 30),Z5607,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2329,(R Z6432 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7294 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4582,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1470 u30 30),(R (R Z5807 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),(R Z6612 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7624 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4903,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R Z6092 u70 70),Z1791,Z1791⟩,⟨(R u49 Z2706 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩,⟨⟨Z972,(R Z5272 u84 84),Z972,Z972⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6216 u82 82) u108 108),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z2997 106),Z7151,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),Z5418,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2170 106),Z6263,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3051 127),(R (R Z7190 u82 82) u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4378,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1371,(R (R Z5722 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2377,Z6480,Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z7356,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4686,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨Z2594,(R Z6675 u108 108),Z2594,Z2594⟩,⟨Z3451,(R (R Z7680 u108 108) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),Z5146,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u4 Z1833 4),Z6131,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u127 Z2834 127),(R (R Z7038 u82 82) u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1248,Z5504,Z1248,Z1248⟩,⟨Z2197,(R Z6310 u85 85),Z2197,Z2197⟩,⟨Z3094,(R Z7229 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4436 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1400 12),(R (R Z5756 u38 38) u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6551 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7426 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4763,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z6034 u70 70) u82 82),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2635 113),(R Z6702 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7787 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5179,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6160,Z1912,Z1912⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7066 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1291,(R (R Z5554 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2259,(R (R Z6344 u85 85) u118 118),Z2259,Z2259⟩,⟨(R Z3123 u108 108),(R (R Z7263 u82 82) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4520 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,Z5787,Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R Z6584 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4871 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6068 u70 70),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2681,(R (R Z6905 u70 70) u82 82),Z2681,Z2681⟩,Z3563⟩,⟨⟨Z934,(R Z5247 u84 84),Z934,Z934⟩,⟨(R u104 Z2009 104),(R Z6196 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z7109,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z164 4),Z4186,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨(R u94 Z1320 94),Z5643,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3177,(R Z7303 u85 85),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4598 u38 38) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u94 Z1483 94),(R (R Z5811 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2540 113),Z6620,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7632 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,(R Z6099 u70 70),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z6959 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨Z979,(R (R (R Z5277 u38 38) u84 84) u102 102),Z979,Z979⟩,⟨Z2083,(R Z6222 u82 82),Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R Z7166 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5443,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2180 106),Z6272,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4390,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,Z5731,Z1382,Z1382⟩,⟨(R u106 Z2386 106),Z6489,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3244 63),Z7361,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 (R u4 Z574 4) 12),Z4694,(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5879 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6680 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7685 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5151,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R Z7044 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1260,Z5519,Z1260,Z1260⟩,⟨Z2230,(R Z6317 u85 85),Z2230,Z2230⟩,⟨Z3099,(R Z7235 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z364 4),Z4462,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1405,(R (R Z5760 u38 38) u102 102),Z1405,Z1405⟩,⟨(R Z2478 u40 40),Z6558,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z7432 u85 85) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4769 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6040 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2654,Z6707,Z2654,Z2654⟩,⟨Z3517,(R Z7843 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5214 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z6168,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2914 49),(R Z7074 u85 85),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,(R (R Z5558 u38 38) u102 102),Z1298,Z1298⟩,⟨(R Z2263 u42 42),Z6410,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3128 63),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1443 u76 76),(R (R Z5793 u38 38) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3316,(R Z7576 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4875 u38 38) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1761 u102 102),(R Z6080 u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2690,(R (R Z6914 u70 70) u82 82),Z2690,Z2690⟩,Z3574⟩,⟨⟨Z943,(R Z5262 u84 84),Z943,Z943⟩,⟨(R u104 Z2062 104),(R Z6202 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2965,Z7114,Z2965,Z2965⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1327 94),Z5662,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3194,Z7322,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4606 u38 38) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5815 u38 38) u102 102),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2544 49),Z6628,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7648,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z5071 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z6104 u82 82),Z1813,Z1813⟩,⟨Z2755,(R (R Z6977 u70 70) u108 108),Z2755,Z2755⟩,Z3619⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2105 u42 42),(R (R Z6228 u82 82) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z7173 u82 82) u85 85),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z5302 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2113 106),Z6242,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),(R Z7182 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4251 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5714,Z1343,Z1343⟩,⟨Z2352,Z6460,Z2352,Z2352⟩,⟨(R u94 Z3213 94),(R Z7330 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4626,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5853,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2549 49),Z6660,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,Z7657,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z5116,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1820,(R Z6112 u85 85),Z1820,Z1820⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6996 u70 70) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5464 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6284,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3082,(R Z7218 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z328 79),Z4410,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,Z5748,Z1393,Z1393⟩,⟨Z2401,Z6536,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7396,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z4718,(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨Z1606,Z5915,Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z6687 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5157 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨Z2855,(R Z7052 u82 82),Z2855,Z2855⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1282,Z5545,Z1282,Z1282⟩,⟨(R Z2240 u108 108),(R Z6328 u85 85),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R Z7253 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z408 1),Z4500,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1410 12),Z5777,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2503 u108 108),Z6566,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7453 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4829 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6054 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R Z6888 u70 70),Z2666,Z2666⟩,Z3536⟩,⟨⟨(R Z886 u22 22),(R Z5225 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1990,(R (R Z6176 u82 82) u85 85),Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z7097,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4150,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1309 u30 30),(R (R Z5599 u38 38) u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2326,Z6420,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4566,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R (R Z5804 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,Z7604,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),Z4899,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R Z6088 u70 70),Z1787,Z1787⟩,⟨(R Z2699 u84 84),(R Z6922 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3591⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5268 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2074 104),(R Z6212 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2990 u42 42),Z7134,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1142,(R Z5308 u84 84),Z1142,Z1142⟩,⟨(R u106 Z2167 106),Z6255,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3045 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,Z4356,Z249,Z249⟩,⟨Z1366,(R (R Z5719 u38 38) u102 102),Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6474 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3224 u118 118),Z7340,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5859,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2570 113),(R Z6668 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z7674,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5139 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1827 4),Z6123,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u63 Z2815 63),(R Z7031 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,(R (R Z5477 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2191,Z6291,Z2191,Z2191⟩,⟨Z3088,(R (R Z7225 u82 82) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z341 79),Z4426,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1397 12),Z5752,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6547,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7420 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z588 12),Z4730,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6030 u70 70),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R Z6695 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7766 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5162 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z6155,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7058,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4010,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1287,Z5550,Z1287,Z1287⟩,⟨Z2250,(R Z6336 u85 85),Z2250,Z2250⟩,⟨(R Z3120 u108 108),(R (R Z7260 u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4510,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u12 Z1414 12),Z5783,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2514 49),Z6572,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R (R Z7466 u85 85) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,Z4866,Z676,Z676⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6064 u70 70),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2670,(R Z6900 u70 70),Z2670,Z2670⟩,Z3543⟩,⟨⟨Z917,(R (R (R Z5238 u38 38) u84 84) u102 102),Z917,Z917⟩,⟨(R u104 Z2004 104),(R Z6188 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),(R Z7105 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4174,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u94 Z1315 94),(R (R Z5619 u38 38) u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2330,Z6435,Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z7295 u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z465,Z4586,Z465,Z465⟩,⟨(R Z1471 u30 30),(R (R Z5808 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2536 113),Z6615,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R (R Z7625 u108 108) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),(R Z5060 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1796,(R (R Z6094 u70 70) u118 118),Z1796,Z1796⟩,⟨(R u49 Z2707 49),(R Z6931 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3596⟩,⟨⟨(R u4 Z973 4),(R Z5273 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6218 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z3001 106),(R Z7163 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z5421,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2171 106),Z6264,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3056 127),(R (R Z7192 u82 82) u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4382,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1375,(R (R Z5723 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2378,Z6482,Z2378,Z2378⟩,⟨(R u63 Z3237 63),Z7358,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4688,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5869,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6676 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7681 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),Z5147,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u4 Z1834 4),Z6132,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u127 Z2837 127),(R Z7040 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1251,Z5509,Z1251,Z1251⟩,⟨Z2212,(R Z6311 u85 85),Z2212,Z2212⟩,⟨Z3095,(R Z7232 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z349,Z4454,Z349,Z349⟩,⟨(R u12 Z1402 12),(R (R Z5757 u38 38) u102 102),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6552 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7429 u85 85) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4764,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z6035 u70 70) u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2636 113),(R Z6703 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7788 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5190,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R Z6163 u118 118),Z1913,Z1913⟩,⟨(R u88 Z2903 88),Z7067,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1292,(R (R Z5555 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u12 Z2260 12),(R Z6348 u85 85),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3124,(R Z7264 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4530,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R (R Z5790 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u49 Z2521 49),Z6587,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3296 127),(R Z7573 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4872 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 Z1752 106),(R Z6071 u70 70),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2684,(R (R Z6907 u70 70) u82 82),Z2684,Z2684⟩,Z3564⟩,⟨⟨Z936,(R (R (R Z5249 u38 38) u84 84) u102 102),Z936,Z936⟩,⟨(R u104 Z2010 104),(R Z6198 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z7110,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R Z4211 u84 84),Z194,Z194⟩,⟨(R u94 Z1321 94),(R (R Z5654 u38 38) u102 102),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2341,(R Z6444 u118 118),Z2341,Z2341⟩,⟨Z3182,(R Z7304 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4600 u38 38) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1492,(R (R Z5812 u38 38) u102 102),Z1492,Z1492⟩,⟨Z2541,(R Z6623 u118 118),Z2541,Z2541⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z5067 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z6100 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3616⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2096,(R Z6224 u82 82),Z2096,Z2096⟩,⟨(R u106 Z3007 106),Z7167,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5454,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2181 106),(R Z6274 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3063 127),(R (R Z7199 u82 82) u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4398,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,Z5739,Z1387,Z1387⟩,⟨(R u106 Z2387 106),Z6490,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3247 63),(R Z7389 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 (R u4 Z576 4) 12),Z4710,(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5882,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3462,Z7686,Z3462,Z3462⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5152,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 Z1850 104),Z6139,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2847 127),(R (R Z7048 u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1261,Z5532,Z1261,Z1261⟩,⟨Z2235,(R Z6318 u85 85),Z2235,Z2235⟩,⟨Z3101,(R (R Z7236 u82 82) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4464,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u12 Z1406 12),Z5763,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2479 u40 40),Z6559,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7433 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6042 u70 70) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R Z6711 u118 118),Z2658,Z2658⟩,⟨Z3519,(R (R Z7846 u108 108) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5216 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z6170 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z7078 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1302,Z5562,Z1302,Z1302⟩,⟨Z2295,Z6411,Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4546,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5794 u38 38) u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),(R Z6595 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z713 94),Z4890,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1765,(R (R Z6082 u70 70) u108 108),Z1765,Z1765⟩,⟨(R Z2695 u84 84),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3575⟩,⟨⟨Z960,(R Z5264 u84 84),Z960,Z960⟩,⟨(R u104 Z2063 104),(R Z6203 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2966,Z7115,Z2966,Z2966⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1330,(R (R Z5676 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨(R Z3199 u30 30),Z7326,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4608 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5816 u38 38) u102 102),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2545 49),(R Z6654 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z5072 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z6106,Z1814,Z1814⟩,⟨Z2764,(R Z6978 u70 70),Z2764,Z2764⟩,Z3620⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2107 u42 42),(R Z6230 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,(R Z7175 u82 82),Z3013,Z3013⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),(R Z5303 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),Z6246,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4334 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5715,Z1355,Z1355⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,⟨(R u94 Z3216 94),Z7331,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4634,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5855,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z7658 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5118 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1821,Z6119,Z1821,Z1821⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6998 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z5469,Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6286 u118 118),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3085,(R (R Z7222 u82 82) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z331 79),Z4412,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6539,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7397 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4720,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5935 u108 108),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R Z6688 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7760 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5159 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z6150 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z7053 u85 85),Z2859,Z2859⟩,Z3688⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3994,(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1283,Z5546,Z1283,Z1283⟩,⟨Z2241,(R (R Z6330 u85 85) u108 108),Z2241,Z2241⟩,⟨Z3115,(R Z7254 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z411 1),Z4504,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u12 Z1411 12),Z5778,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2509 49),Z6567,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z7462 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4840 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6056 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z6889 u70 70),Z2667,Z2667⟩,Z3539⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5226 u38 38) u84 84) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2001 u40 40),(R Z6182 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),Z7098,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),(R (R Z4154 u38 38) u102 102),(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,⟨(R Z1310 u30 30),Z5605,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2327,Z6428,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7291 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z4574,Z455,Z455⟩,⟨Z1465,(R (R Z5805 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7611,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4900,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R Z6090 u70 70),Z1788,Z1788⟩,⟨Z2700,(R Z6928 u70 70),Z2700,Z2700⟩,Z3593⟩,⟨⟨(R Z967 u84 84),(R Z5269 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6214 u82 82) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2992,Z7136,Z2992,Z2992⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),(R Z5309 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),Z6256,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),(R Z7187 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4370,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1369,(R (R Z5720 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2371 u42 42),(R Z6475 u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3232 63),(R Z7341 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5860,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2575 113),Z6672,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7678 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z758,Z5144,Z758,Z758⟩,⟨(R u4 Z1828 4),Z6124,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u63 Z2824 63),(R (R Z7036 u70 70) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1242,Z5495,Z1242,Z1242⟩,⟨Z2192,Z6292,Z2192,Z2192⟩,⟨Z3091,(R Z7226 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z343 79),Z4430,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,(R (R Z5753 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7422 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4757,Z618,Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6031 u70 70),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2633 113),(R Z6696 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7767,Z3496,Z3496⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5163 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z6156,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z7062,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4014 u38 38) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,(R (R Z5551 u38 38) u102 102),Z1288,Z1288⟩,⟨(R u12 Z2251 12),(R Z6338 u85 85),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3121 u108 108),(R Z7261 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4514,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1416,Z5784,Z1416,Z1416⟩,⟨(R u49 Z2515 49),Z6579,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7467 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z682,(R (R Z4868 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1735 u38 38),(R Z6066 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2671,(R (R Z6901 u70 70) u82 82),Z2671,Z2671⟩,Z3553⟩,⟨⟨Z922,(R Z5245 u84 84),Z922,Z922⟩,⟨(R u104 Z2006 104),(R Z6194 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),Z7106,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4180,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1317,(R (R Z5620 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2331,Z6436,Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z7297 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4590 u38 38) u102 102),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 Z1479 94),(R (R Z5809 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2537 113),Z6616,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z7626 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R Z5062 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,(R (R Z6095 u70 70) u118 118),Z1798,Z1798⟩,⟨(R u49 Z2712 49),(R (R Z6934 u70 70) u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3613⟩,⟨⟨Z974,(R Z5275 u84 84),Z974,Z974⟩,⟨(R u104 Z2081 104),(R Z6219 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3002,(R Z7164 u108 108),Z3002,Z3002⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u85 85),(R (R Z5422 u38 38) u102 102),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2172 106),Z6270,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),(R (R Z7193 u82 82) u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4386 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1376,(R (R Z5724 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u106 Z2380 106),Z6484,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3239 63),Z7359,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z4690,(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5870,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6678 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5148 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1838 4),Z6134,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u127 Z2840 127),(R Z7041 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1254,Z5510,Z1254,Z1254⟩,⟨Z2214,(R Z6312 u85 85),Z2214,Z2214⟩,⟨Z3096,(R (R Z7233 u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z353,Z4456,Z353,Z353⟩,⟨Z1403,(R (R Z5758 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2454,Z6555,Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R Z7430 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4766,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R (R Z6036 u70 70) u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2645,(R Z6704 u118 118),Z2645,Z2645⟩,⟨Z3506,(R Z7790 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6164 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7069 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,(R (R Z5556 u38 38) u102 102),Z1296,Z1296⟩,⟨(R u12 Z2261 12),Z6402,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3125 63),(R (R Z7283 u82 82) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4534,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5791 u38 38) u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z7574,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4873 u38 38) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u106 Z1753 106),(R Z6078 u70 70),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2685,(R (R (R Z6912 u70 70) u82 82) u108 108),Z2685,Z2685⟩,Z3566⟩,⟨⟨Z940,(R Z5258 u84 84),Z940,Z940⟩,⟨Z2029,(R Z6199 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z7112,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4217 u38 38) u84 84) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1324,Z5660,Z1324,Z1324⟩,⟨Z2342,Z6445,Z2342,Z2342⟩,⟨Z3188,(R Z7306 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4602 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1499 u85 85),(R (R Z5813 u38 38) u102 102),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2542 49),(R Z6624 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z5068 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R Z6102 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6970 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3617⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2102,(R (R Z6226 u82 82) u118 118),Z2102,Z2102⟩,⟨(R u106 Z3008 106),Z7171,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5455 u38 38) u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2182 106),(R Z6276 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3071,(R (R Z7201 u82 82) u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),Z4400,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2390,Z6492,Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R Z7391 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z577 12),Z4712,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5887 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3464,(R Z7687 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),Z5153,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1856 104),Z6140,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2849 127),(R Z7049 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1262,(R (R Z5533 u38 38) u102 102),Z1262,Z1262⟩,⟨(R Z2236 u108 108),(R Z6319 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,(R Z7237 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4466,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,Z5764,Z1407,Z1407⟩,⟨(R u104 Z2494 104),Z6560,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R Z7444 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6050 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z6712 u118 118),Z2660,Z2660⟩,⟨Z3522,(R Z7847 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z878,(R Z5218 u84 84),Z878,Z878⟩,⟨Z1923,(R Z6172 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7079 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4123 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1303,Z5573,Z1303,Z1303⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7287 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5795 u38 38) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),(R Z6596 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7592 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),Z4892,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1770,(R (R Z6083 u70 70) u108 108),Z1770,Z1770⟩,⟨(R Z2696 u84 84),(R (R Z6916 u70 70) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3579⟩,⟨⟨Z961,(R Z5265 u84 84),Z961,Z961⟩,⟨(R u104 Z2064 104),(R Z6204 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2978,(R Z7116 u118 118),Z2978,Z2978⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4240 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1333 94),(R (R Z5708 u38 38) u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2347,Z6455,Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z7327 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z512,(R (R Z4612 u38 38) u102 102),Z512,Z512⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5823,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6655 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R Z7650 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),Z5091,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,Z6107,Z1815,Z1815⟩,⟨(R Z2775 u22 22),(R Z6979 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3632⟩,⟨⟨(R Z992 u24 24),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6231 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R Z7176 u82 82),Z3018,Z3018⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28273 ok28273)
