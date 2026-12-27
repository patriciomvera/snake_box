import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s18355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 8929061900174174208146) (lf 1098955282677432332) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1135030266031079580) (lf 3359035)) (node (node (lf 918820095354028164) (lf 138553498501216) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916399648923) (lf 9003074038853966594068) (lf 103916399648923) (lf 103916399648923)) (lf 16846250155) (lf 3539313)) (node (node (lf 12282159239) (lf 860290892853379092) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 846774590507515954) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 918841536836894748)) (node (node (lf 4362346521) (lf 891820484734795844) (lf 4362346521) (lf 4362346521)) (node (lf 63227757748243) (lf 7748542345840383574084) (lf 63227757748243) (lf 63227757748243)) (lf 8658034801) (lf 1117005970372755534))) (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (node (lf 31339638464533) (lf 909804097522712588) (lf 31339638464533) (lf 31339638464533)) (lf 106994141370981130044981282) (lf 3162439)) (node (node (lf 13892706439) (lf 9297996781644673400884) (lf 13892706439) (lf 13892706439)) (node (lf 35738221977629) (lf 107756703383588) (lf 35738221977629) (lf 35738221977629)) (lf 1135039063399366860) (lf 3506557)) (node (node (lf 14698373275) (lf 108864469516324) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 7748524321546269409330) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200477940) (lf 12482797626)) (node (node (lf 1315079680977813508) (lf 945866978798223434) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1761367) (lf 1098993765584797778) (lf 1761367) (lf 1761367)) (lf 3219847) (lf 864776894657298448))) (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (node (lf 134153036538004) (lf 7231925398996240449556) (lf 134153036538004) (lf 134153036538004)) (lf 1876069) (lf 3227987)) (node (node (lf 12013723795) (lf 8265123241897275113548) (lf 12013723795) (lf 12013723795)) (node (lf 1135012671898730652) (lf 909835981346619428) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1974509) (lf 113262784528400)) (node (node (lf 88521223348365) (lf 107758515421222) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758980293) (lf 909834881834975288) (lf 13758980293) (lf 13758980293)) (lf 14020102025499227619388) (lf 963877534318641198)) (node (node (lf 129205167022219) (lf 666609713080860684) (lf 129205167022219) (lf 129205167022219)) (lf 712729) (lf 3375389) (lf 1080983764853276688))) (node (node (node (lf 11476770955) (lf 119860458373196) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558553) (lf 7748479269057321205780) (lf 35737953558553) (lf 35737953558553)) (lf 7986798631) (lf 3514795)) (node (node (lf 99516339658901) (lf 909832137485139980) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559201) (lf 107756703383590) (lf 12953559201) (lf 12953559201)) (lf 112434676557187077582389300) (lf 918823944382414872)) (node (node (lf 86441664369572614215221262) (lf 1098976173398417458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 134148204068920) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 115457138689183988937637950) (lf 1116999922454822970)) (node (node (lf 1974465) (lf 1062926485121433612) (lf 1974465) (lf 1974465)) (lf 1843419) (lf 3162407) (lf 6715425574329711493144)))) (node (node (node (node (lf 1106053) (lf 7084360458003596869660) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 846753702739410956) (lf 31339638579237) (lf 31339638579237)) (lf 778319) (lf 3375425)) (node (node (lf 112160656171140) (lf 6862999539014284247086) (lf 112160656171140) (lf 112160656171140)) (node (lf 7010609527555859234970) (lf 93462246801444) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68727060930637) (lf 3277173)) (node (node (lf 3825410069) (lf 909808494965243924) (lf 3825410069) (lf 3825410069)) (node (lf 963883583311200390) (lf 97863514652722) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712130775) (lf 1008895937198424092)) (node (node (lf 6510092321) (lf 945863686705791044) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668770955282) (lf 9002956971651933814852) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8657969217) (lf 1117010368419266646))) (node (node (node (lf 1409392645) (lf 105565196386356) (lf 1409392645) (lf 1409392645)) (node (lf 64325524299813) (lf 1098955282677825548) (lf 64325524299813) (lf 64325524299813)) (lf 1876163) (lf 3162443)) (node (node (lf 1224996691971784716) (lf 7084387493895012302902) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106115557187765) (lf 6979780644) (lf 106115557187765) (lf 106115557187765)) (lf 7449731119) (lf 3441023)) (node (node (lf 18143888187405) (lf 111057050353700) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314800843) (lf 909824988243640370) (lf 129207314800843) (lf 129207314800843)) (lf 17181909236) (lf 13825761358)) (node (node (lf 10773348927598900822020) (lf 1098989367538212938) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 103367511432038389123694614) (lf 3326211) (lf 12214255632))) (node (node (node (lf 1630343) (lf 112162668904506) (lf 1630343) (lf 1630343)) (node (lf 30239992635415) (lf 801722104512135188) (lf 30239992635415) (lf 30239992635415)) (lf 7047258149) (lf 3539287)) (node (node (lf 1220629) (lf 107764958093380) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 111057654333476) (lf 532543) (lf 532543)) (lf 7852679219) (lf 123156241842192)) (node (node (lf 12684894365) (lf 134153237332006) (lf 12684894365) (lf 12684894365)) (node (lf 1679557) (lf 1098986069003108408) (lf 1679557) (lf 1679557)) (lf 16980549869) (lf 918841538447507508)) (node (node (lf 1053944578863022218) (lf 7231790286609372577804) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8120967193) (lf 3522845) (lf 98966247473176))) (node (node (node (lf 11476885643) (lf 138552156323916) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023605) (lf 7305793440084505690132) (lf 66524816023605) (lf 66524816023605)) (lf 7584161893) (lf 3309923)) (node (node (lf 12147957909) (lf 105012756545548) (lf 12147957909) (lf 12147957909)) (node (lf 565315) (lf 891820483057057830) (lf 565315) (lf 565315)) (lf 13724936103172250566708) (lf 963877532842246168)) (node (node (lf 1564833) (lf 107756703440952) (lf 1564833) (lf 1564833)) (node (lf 16040714439) (lf 882808888037507132) (lf 16040714439) (lf 16040714439)) (lf 2105535) (lf 963882483530252364)) (node (node (lf 63225878454323) (lf 6936777489418304241676) (lf 63225878454323) (lf 63225878454323)) (lf 2072795) (lf 3359023) (lf 9150404799263056248856)))) (node (node (node (node (lf 1597573) (lf 100067235512366) (lf 1597573) (lf 1597573)) (node (lf 33538661834773) (lf 7748515293456293724172) (lf 33538661834773) (lf 33538661834773)) (lf 1827023) (lf 3506497)) (node (node (lf 3154239499) (lf 9150593962542034059310) (lf 3154239499) (lf 3154239499)) (node (lf 9224227823600260169882) (lf 846774590507466788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 139104396091627) (lf 3424633)) (node (node (lf 3959660571) (lf 1098983322371915796) (lf 3959660571) (lf 3959660571)) (node (lf 581701) (lf 8707709977384637136946) (lf 581701) (lf 581701)) (lf 9150697582724241866934) (lf 1135014318951071772)) (node (node (lf 15100813465) (lf 122608700686404) (lf 15100813465) (lf 15100813465)) (node (lf 2007251) (lf 8707773038774536716358) (lf 2007251) (lf 2007251)) (lf 17249050817) (lf 1117012567442522202))) (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (node (lf 103915996995733) (lf 882786895388770324) (lf 103915996995733) (lf 103915996995733)) (lf 1892547) (lf 3342667)) (node (node (lf 3422724115) (lf 8855355991966666555450) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021045) (lf 103361072824356) (lf 139100906021045) (lf 139100906021045)) (lf 16040714415) (lf 107212584452112)) (node (node (lf 10477894764999764770828) (lf 6980100132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8043708269824413548682) (lf 1098976173398753330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8255135803) (lf 15033720928)) (node (node (lf 10847144912192639614982) (lf 1098993770618060882) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 999917328870719638) (lf 3408145) (lf 14362001424))) (node (node (node (lf 1253509) (lf 112163071557696) (lf 1253509) (lf 1253509)) (node (lf 93696104730989123407855638) (lf 891794094777892884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564549) (lf 3473755)) (node (node (lf 10182836929063844724740) (lf 105012755988492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581247) (lf 1098993765584617508) (lf 1581247) (lf 1581247)) (lf 111830139851395719213236274) (lf 878287699444989976)) (node (node (lf 12684861581) (lf 105014769811498) (lf 12684861581) (lf 12684861581)) (node (lf 1679501) (lf 1098987168514752568) (lf 1679501) (lf 1679501)) (lf 9445872513900345131196) (lf 864791194952532022)) (node (node (lf 61026049810471) (lf 9002677717688710758412) (lf 61026049810471) (lf 61026049810471)) (lf 12765696389844703002698) (lf 3490079) (lf 112160387203096))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (node (lf 11511308769138242387992) (lf 9002893894868871446548) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 7315742795) (lf 3244397)) (node (node (lf 1677910023) (lf 1062926485121916940) (lf 1677910023) (lf 1677910023)) (node (lf 1614019) (lf 9002812842170206535722) (lf 1614019) (lf 1614019)) (lf 139104933028021) (lf 1116982327987077144)) (node (node (lf 1237135) (lf 129749620613176) (lf 1237135) (lf 1237135)) (node (lf 16174932173) (lf 909830485801779260) (lf 16174932173) (lf 16174932173)) (lf 2023663) (lf 1080976071694614604)) (node (node (lf 92487031319405306755432466) (lf 9002812825677532119052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2072801) (lf 3309875) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 113261375242286) (lf 1597575) (lf 1597575)) (node (lf 64324987412501) (lf 891789699013197836) (lf 64324987412501) (lf 64324987412501)) (lf 1843361) (lf 3227973)) (node (node (lf 5301985295) (lf 9297978767246163886132) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 945853783786012708) (lf 68723839311931) (lf 68723839311931)) (lf 1135039063399416036) (lf 3375485)) (node (node (lf 10537361547) (lf 12818251812) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 7748515314347014651954) (lf 1663051) (lf 1663051)) (lf 8121131065) (lf 13087703092)) (node (node (lf 352291) (lf 1098986069003329604) (lf 352291) (lf 352291)) (node (lf 1613973) (lf 8707809069770579001418) (lf 1613973) (lf 1613973)) (lf 17248952545) (lf 1117024659922944112))) (node (node (node (lf 1613957) (lf 105565330604086) (lf 1613957) (lf 1613957)) (node (lf 103366241173652) (lf 81370840088596) (lf 103366241173652) (lf 103366241173652)) (lf 1925283) (lf 3490127)) (node (node (lf 10134659219) (lf 9298276011418640646208) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971869) (lf 945863679390810148) (lf 139100905971869) (lf 139100905971869)) (lf 13577380161132323242088) (lf 107214597963792)) (node (node (lf 103914386186389) (lf 134148203995172) (lf 103914386186389) (lf 103914386186389)) (node (lf 59928551710789) (lf 103361072824376) (lf 59928551710789) (lf 59928551710789)) (lf 16846119099) (lf 16643981379)) (node (node (lf 10994736881380117200906) (lf 129757338239080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 794711) (lf 3178773) (lf 16912449552))) (node (node (node (lf 5033271307) (lf 136352327729216) (lf 5033271307) (lf 5033271307)) (node (lf 135252682399894) (lf 1098959680723943444) (lf 135252682399894) (lf 135252682399894)) (lf 15906676933) (lf 3375457)) (node (node (lf 99516071190675) (lf 105012756152332) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581121) (lf 846774590507466790) (lf 1581121) (lf 1581121)) (lf 16309182643) (lf 878300893584719896)) (node (node (lf 778273) (lf 882810542271004722) (lf 778273) (lf 778273)) (node (lf 15906480269) (lf 115455700910136) (lf 15906480269) (lf 15906480269)) (lf 1007735) (lf 1116992774085738550)) (node (node (lf 16040452267) (lf 891789696731217932) (lf 16040452267) (lf 16040452267)) (lf 14698569931) (lf 3227941) (lf 131951596797976))) (node (node (node (lf 9887797112474035109892) (lf 123159932829786) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 67623924949035) (lf 8707773011286746021908) (lf 67623924949035) (lf 67623924949035)) (lf 15906726059) (lf 3408241)) (node (node (lf 12282175639) (lf 81370236092436) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 882798992432857130) (lf 1613893) (lf 1613893)) (lf 9298276040563618513076) (lf 13087506460)) (node (node (lf 2214830097) (lf 105015977771068) (lf 2214830097) (lf 2214830097)) (node (lf 16107815116) (lf 7453376426261984362564) (lf 16107815116) (lf 16107815116)) (lf 8658067577) (lf 1135019267223158860)) (node (node (lf 102816619585683) (lf 909804095509299212) (lf 102816619585683) (lf 102816619585683)) (lf 16980385949) (lf 3424567) (lf 113260167282716))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 8929061901273685835922) (lf 7305757406889440149516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 794719) (lf 3473723)) (node (node (lf 112159649513604) (lf 136355548954736) (lf 112159649513604) (lf 112159649513604)) (node (lf 138001394393267) (lf 3758407716) (lf 138001394393267) (lf 138001394393267)) (lf 15772246187) (lf 3424627)) (node (node (lf 14429905047) (lf 882810540257738772) (lf 14429905047) (lf 14429905047)) (node (lf 5839118407) (lf 882803388063350834) (lf 5839118407) (lf 5839118407)) (lf 7986667575) (lf 927848736091652124)) (node (node (lf 6509830169) (lf 1004411581708681284) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 909834883848290372) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658034785) (lf 981902379597906006))) (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (node (lf 64325255864357) (lf 945832894541742092) (lf 64325255864357) (lf 64325255864357)) (lf 1892581) (lf 3260743)) (node (node (lf 13892968591) (lf 8265006135112823734324) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311925) (lf 108856349229092) (lf 68723839311925) (lf 68723839311925)) (lf 7584211047) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 108858027065380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 891810589734125618) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 140754200477940) (lf 12886237248)) (node (node (lf 1315106070263537698) (lf 111063493050442) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 5839151175) (lf 3285391) (lf 1008892084880637968))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 7305712375291212873748) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 3277139)) (node (node (lf 12013756563) (lf 8855419052257054507084) (lf 12013756563) (lf 12013756563)) (node (lf 1135011022429913244) (lf 108858631045156) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1990771) (lf 117660831105040)) (node (node (lf 103914654638229) (lf 115461539381286) (lf 103914654638229) (lf 103914654638229)) (node (lf 1679563) (lf 945863679390810168) (lf 1679563) (lf 1679563)) (lf 14020102025499227553852) (lf 1008913530592428078)) (node (node (lf 837765199679471754) (lf 6567707499954620760076) (lf 837765199679471754) (lf 837765199679471754)) (lf 8120885273) (lf 3391773) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 123158993305676) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 846758100785922068) (lf 66524816023607) (lf 66524816023607)) (lf 6912794663) (lf 3539297)) (node (node (lf 10537345173) (lf 909804096918732812) (lf 10537345173) (lf 10537345173)) (node (lf 17248559293) (lf 6979780646) (lf 17248559293) (lf 17248559293)) (lf 13724936103172250681396) (lf 918841536568459288)) (node (node (lf 1319067) (lf 1098983324385181746) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 1099008059235991608) (lf 13893198023) (lf 13893198023)) (lf 2105595) (lf 1116998271643877440)) (node (node (lf 16107700398) (lf 1098955282677268492) (lf 16107700398) (lf 16107700398)) (lf 15101288653) (lf 3326247) (lf 7084360455804573614104)))) (node (node (node (node (lf 1138821) (lf 8265006121918684200988) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 8707709956493916209164) (lf 31339638579221) (lf 31339638579221)) (lf 1843423) (lf 3408193)) (node (node (lf 1140973575) (lf 7084360467899201519662) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029098) (lf 891806189405683748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13429788193594314408036) (lf 3309941)) (node (node (lf 10268893333) (lf 945837291984273428) (lf 10268893333) (lf 10268893333)) (node (lf 1035941177349128326) (lf 1062947375842525234) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130743) (lf 1008913529384468508)) (node (node (lf 10805813401) (lf 945863680263340100) (lf 10805813401) (lf 10805813401)) (node (lf 14698602707) (lf 1062957271447568452) (lf 14698602707) (lf 14698602707)) (lf 8657838145) (lf 1135024764781297750))) (node (node (node (lf 2483134469) (lf 112162266251316) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299797) (lf 801722100888141844) (lf 64325524299797) (lf 64325524299797)) (lf 1876131) (lf 3244363)) (node (node (lf 149535729000462) (lf 9150422830154240180278) (lf 149535729000462) (lf 149535729000462)) (node (lf 106115557187741) (lf 129749620293668) (lf 106115557187741) (lf 106115557187741)) (lf 16175194347) (lf 3473791)) (node (node (lf 33537319477269) (lf 115461539381284) (lf 33537319477269) (lf 33537319477269)) (node (lf 120410416439435) (lf 9002920932959310135346) (lf 120410416439435) (lf 120410416439435)) (lf 8389615707) (lf 14362632278)) (node (node (lf 30239724199943) (lf 115461539561554) (lf 30239724199943) (lf 30239724199943)) (lf 135804116164807) (lf 3350935) (lf 12482723856))) (node (node (node (lf 13355835527) (lf 123157785346106) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 9002812830075578630164) (lf 65424633258023) (lf 65424633258023)) (lf 7852630117) (lf 3211609)) (node (node (lf 29139004497941) (lf 134153237332063) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 1062960569982205988) (lf 516155) (lf 516155)) (lf 7986896947) (lf 136350381572112)) (node (node (lf 103914386137229) (lf 134148203995174) (lf 103914386137229) (lf 103914386137229)) (node (lf 15906480325) (lf 909835981346619448) (lf 15906480325) (lf 15906480325)) (lf 139104664527037) (lf 963877534721294388)) (node (node (lf 8633913991695749628042) (lf 7453151215494289850380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 991257) (lf 3359007) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 119860592590926) (lf 13624369291) (lf 13624369291)) (node (lf 66524279119897) (lf 7453367392674450538516) (lf 66524279119897) (lf 66524279119897)) (lf 8121098345) (lf 3342691)) (node (node (lf 12147990677) (lf 76972794044428) (lf 12147990677) (lf 12147990677)) (node (lf 581699) (lf 107759119400998) (lf 581699) (lf 581699)) (lf 139104933028083) (lf 981891931351760920)) (node (node (lf 1269911) (lf 107764957872184) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 7453376421863937851452) (lf 13893165199) (lf 13893165199)) (lf 2056439) (lf 981896879892283468)) (node (node (lf 32439284424723) (lf 7231925394598193938444) (lf 32439284424723) (lf 32439284424723)) (lf 1794205) (lf 3506479) (lf 9150449835259330035736)))) (node (node (node (node (lf 1138823) (lf 102266258800686) (lf 1138823) (lf 1138823)) (node (lf 64325524299827) (lf 882782499758440460) (lf 64325524299827) (lf 64325524299827)) (lf 1843297) (lf 3522881)) (node (node (lf 5301723147) (lf 6863008549512073887796) (lf 5301723147) (lf 5301723147)) (node (lf 1548349) (lf 882803388063301668) (lf 1548349) (lf 1548349)) (lf 139104396091621) (lf 3449251)) (node (node (lf 6107144219) (lf 12818104356) (lf 6107144219) (lf 6107144219)) (node (lf 7047012421) (lf 9002857882564526833714) (lf 7047012421) (lf 7047012421)) (lf 2039929) (lf 11678277678)) (node (node (lf 15101075617) (lf 1062957277017636932) (lf 15101075617) (lf 15101075617)) (node (lf 1728661) (lf 9002920943954426413126) (lf 1728661) (lf 1728661)) (lf 17249018097) (lf 1135026965952036954))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460787) (lf 891794094777729044) (lf 134702859460787) (lf 134702859460787)) (lf 1892515) (lf 3359055)) (node (node (lf 5570207763) (lf 9298122885732774887482) (lf 5570207763) (lf 5570207763)) (node (lf 106115557138589) (lf 1098981670956531748) (lf 106115557138589) (lf 106115557138589)) (lf 1974385) (lf 89620666875920)) (node (node (lf 10478020867438799962132) (lf 129755190755364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8634004080183119200394) (lf 9003074055346641010738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980598971) (lf 15033983072)) (node (node (lf 1400875) (lf 1098993765584724050) (lf 1400875) (lf 1400875)) (lf 1108007568553951382) (lf 3457297) (lf 15033171984))) (node (node (node (lf 10201645188) (lf 113262583201856) (lf 10201645188) (lf 10201645188)) (node (lf 104465887019158) (lf 909808493555810324) (lf 104465887019158) (lf 104465887019158)) (lf 7852564517) (lf 3490139)) (node (node (lf 10182836931262867980292) (lf 76972189581324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564859) (lf 129749620686884) (lf 1564859) (lf 1564859)) (lf 16443662515) (lf 10939990040)) (node (node (lf 6936696433977169445004) (lf 1098983323848310826) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906480269) (lf 945866977925742648) (lf 15906480269) (lf 15906480269)) (lf 1056891) (lf 878307492667850806)) (node (node (lf 11142328850567594852366) (lf 801717702841630732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12765570287405265141786) (lf 3522847) (lf 113259898847256))) (node (node (node (lf 42333143932939) (lf 131955757547606) (lf 42333143932939) (lf 42333143932939)) (node (lf 1531963) (lf 891794097059708948) (lf 1531963) (lf 1531963)) (lf 7315742763) (lf 3342701)) (node (node (lf 5838921751) (lf 1098983321835044876) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 882798990016839722) (lf 1630403) (lf 1630403)) (lf 16712114405) (lf 1116999920173121560)) (node (node (lf 1564823) (lf 134153237332024) (lf 1564823) (lf 1564823)) (node (lf 16175079631) (lf 945859282820808764) (lf 16175079631) (lf 16175079631)) (lf 2023615) (lf 1080976073842098252)) (node (node (lf 102816619602099) (lf 846753699786588172) (lf 102816619602099) (lf 102816619602099)) (lf 1843357) (lf 3326259) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (node (lf 33538930286629) (lf 8707754992490189996044) (lf 33538930286629) (lf 33538930286629)) (lf 942181) (lf 3260741)) (node (node (lf 11745222795) (lf 7084387492795500675124) (lf 11745222795) (lf 11745222795)) (node (lf 33539064504349) (lf 97863514603556) (lf 33539064504349) (lf 33539064504349)) (lf 1080994218402152652) (lf 3391869)) (node (node (lf 12550643867) (lf 105015977410596) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 882803390479368242) (lf 50033081294923) (lf 50033081294923)) (lf 8121032761) (lf 12215148598)) (node (node (lf 417827) (lf 945864779774967878) (lf 417827) (lf 417827)) (node (lf 2007189) (lf 9002956974950468698186) (lf 2007189) (lf 2007189)) (lf 17248821441) (lf 1135043458626453624))) (node (node (node (lf 10000375941) (lf 112162400469046) (lf 10000375941) (lf 10000375941)) (node (lf 134153036538034) (lf 9002776801278559600660) (lf 134153036538034) (lf 134153036538034)) (lf 1990851) (lf 3539279)) (node (node (lf 10403094675) (lf 7896134317226884448332) (lf 10403094675) (lf 10403094675)) (node (lf 864795044787683484) (lf 107759119400996) (lf 864795044787683484) (lf 864795044787683484)) (lf 1657395039200723052) (lf 112161125400592)) (node (node (lf 10537361557) (lf 105015306240038) (lf 10537361557) (lf 10537361557)) (node (lf 42336231399437) (lf 1062952873400696888) (lf 42336231399437) (lf 42336231399437)) (lf 9298289549712696230074) (lf 16644595832)) (node (node (lf 90068884532267569981440010) (lf 134153237332072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8120967255) (lf 3277077) (lf 1008911876090232848))) (node (node (node (lf 5033517067) (lf 138551351017536) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 7231970434992514236436) (lf 35737953558581) (lf 35737953558581)) (lf 16443547845) (lf 3408225)) (node (node (lf 10268876947) (lf 860290892316508172) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268288241696) (lf 882803388063301670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007157) (lf 878301993096364056)) (node (node (lf 221207) (lf 882803389875388466) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 1062964968028782648) (lf 1695823) (lf 1695823)) (lf 1007727) (lf 1116999922186387510)) (node (node (lf 1071961176664260750) (lf 909804095509135372) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16846119115) (lf 3260709) (lf 136349643374616))) (node (node (node (lf 112710479093899) (lf 131956025983066) (lf 112710479093899) (lf 112710479093899)) (node (lf 94905178124558541550665754) (lf 9002920916466635718676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943819) (lf 3457393)) (node (node (lf 14429659287) (lf 105013292875796) (lf 14429659287) (lf 14429659287)) (node (lf 11953940561512599404548) (lf 891806191687614506) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2023543) (lf 878297595318222876)) (node (node (lf 4362346525) (lf 1098983325056270396) (lf 4362346525) (lf 4362346525)) (node (lf 16107962574) (lf 891820485338775620) (lf 16107962574) (lf 16107962574)) (lf 8658067569) (lf 1135019269370642508)) (node (node (lf 6863008549520194945170) (lf 945832893065134092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2072781) (lf 3506487) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 7453331359479384997900) (lf 1482805) (lf 1482805)) (lf 778331) (lf 3506491)) (node (node (lf 112160656171146) (lf 138554572243056) (lf 112160656171146) (lf 112160656171146)) (node (lf 103916399583387) (lf 103358119854116) (lf 103916399583387) (lf 103916399583387)) (lf 9224444023324234301610) (lf 3178869)) (node (node (lf 1253401) (lf 882786897200971796) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768159698950) (lf 891810587452309554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130803) (lf 963877533110681628)) (node (node (lf 4362346513) (lf 909834889686761540) (lf 4362346513) (lf 4362346513)) (node (lf 12470404365078690807826) (lf 945863680867319876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8658034753) (lf 1008923977362178134))) (node (node (node (lf 7158066364012550996100) (lf 100067638165556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864341) (lf 9002956940865608237068) (lf 64325255864341) (lf 64325255864341)) (lf 1925349) (lf 3293511)) (node (node (lf 927837190347636870) (lf 9150449850652492824628) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723839311901) (lf 111055640920100) (lf 68723839311901) (lf 68723839311901)) (lf 7584211023) (lf 3359103)) (node (node (lf 1286173) (lf 122608834625572) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 9002902918560800620594) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712122612) (lf 13087801408)) (node (node (lf 1315106069256880132) (lf 111057654505546) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 7986667603) (lf 3293443) (lf 11677319184))) (node (node (node (lf 1171591) (lf 138550679928886) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 7453286327881157722132) (lf 31339772796967) (lf 31339772796967)) (lf 7852597349) (lf 3293523)) (node (node (lf 14161436819) (lf 8855446081551400173658) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898681500) (lf 1062958370958917668) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 8255348851) (lf 119857706909712)) (node (node (lf 10805813397) (lf 115455096930342) (lf 10805813397) (lf 10805813397)) (node (lf 13758980237) (lf 107759119401016) (lf 13758980237) (lf 13758980237)) (lf 14020088513050675347516) (lf 1116999921649516590)) (node (node (lf 1053944579064422562) (lf 666609714423037964) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 991329) (lf 3473693) (lf 8264843990133075312664))) (node (node (node (lf 11476787339) (lf 131955086458956) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 8707709960891962720276) (lf 66524279136281) (lf 66524279136281)) (lf 16040911047) (lf 3162467)) (node (node (lf 99516071190661) (lf 945860934504169484) (lf 99516071190661) (lf 99516071190661)) (node (lf 1153027620231151776) (lf 882808885621522470) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13724918087124272316468) (lf 927848735823216664)) (node (node (lf 1319063) (lf 1098976173398679602) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 7305793462074738245692) (lf 16040714443) (lf 16040714443)) (lf 2105591) (lf 1116999922857476160)) (node (node (lf 1466419) (lf 846753699786440716) (lf 1466419) (lf 1466419)) (lf 15101288605) (lf 3162411) (lf 9150395792063801491480)))) (node (node (node (node (lf 1204357) (lf 8855419025868775440412) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 7305793435686459179020) (lf 64325255864371) (lf 64325255864371)) (lf 1827035) (lf 3440961)) (node (node (lf 3154255887) (lf 9298023799943902789678) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 945849385739436068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429734148749317144652) (lf 3342709)) (node (node (lf 10805780629) (lf 105013293416468) (lf 10805780629) (lf 10805780629)) (node (lf 1035945575395639430) (lf 1098976173398360114) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880247) (lf 1080971123422527516)) (node (node (lf 12953329821) (lf 107764958167108) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 1098986069003403332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249050873) (lf 1135024766928781398))) (node (node (node (lf 4630618117) (lf 117659824472116) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 81367618846740) (lf 64324987297813) (lf 64324987297813)) (lf 1925351) (lf 3260747)) (node (node (lf 149535729000460) (lf 9150449851752004452406) (lf 149535729000460) (lf 149535729000460)) (node (lf 139101174472891) (lf 134148203675684) (lf 139101174472891) (lf 139101174472891)) (lf 16175194343) (lf 3506559)) (node (node (lf 33537050976269) (lf 115455096930340) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 945853785262669874) (lf 129206509461643) (lf 129206509461643)) (lf 8389615675) (lf 14362894422)) (node (node (lf 56628540203047) (lf 115455701016658) (lf 56628540203047) (lf 56628540203047)) (lf 135804116066455) (lf 3293453) (lf 12885426192))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 846758097833099284) (lf 65424633258007) (lf 65424633258007)) (lf 7315693637) (lf 3359067)) (node (node (lf 83417800140907063963435012) (lf 860268902083624972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516151) (lf 115455700910116) (lf 516151) (lf 516151)) (lf 8255332403) (lf 136352529055760)) (node (node (lf 10537312397) (lf 882810541734133802) (lf 10537312397) (lf 10537312397)) (node (lf 13758931085) (lf 945864778902454328) (lf 13758931085) (lf 13758931085)) (lf 16980549821) (lf 1008913530995081268)) (node (node (lf 1433647) (lf 666609717644263436) (lf 1433647) (lf 1433647)) (lf 1549304248956272664) (lf 3408159) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 123159127523406) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023577) (lf 882786897804951572) (lf 66524816023577) (lf 66524816023577)) (lf 13282196226605860044900) (lf 3211625)) (node (node (lf 6641530511650192507012) (lf 122604942589964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 614467) (lf 801734195918815274) (lf 614467) (lf 614467)) (lf 16712114419) (lf 1008913529116033048)) (node (node (lf 1269903) (lf 107758515421240) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 891816087292264508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056431) (lf 981896882039767116)) (node (node (lf 63225878470707) (lf 7305712370893166362636) (lf 63225878470707) (lf 63225878470707)) (lf 16980336797) (lf 3162419) (lf 95667980976156)))) (node (node (node (node (lf 1204359) (lf 105564793733166) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 7453376395475658784780) (lf 29140480991253) (lf 29140480991253)) (lf 1585337444088922144) (lf 3547567)) (node (node (lf 3154239495) (lf 7084369478396991160372) (lf 3154239495) (lf 3154239495)) (node (lf 35738222026805) (lf 891810587452260388) (lf 35738222026805) (lf 35738222026805)) (lf 139104396091597) (lf 3187075)) (node (node (lf 6107389979) (lf 105014769303588) (lf 6107389979) (lf 6107389979)) (node (lf 860231) (lf 7305793456577180106802) (lf 860231) (lf 860231)) (lf 8121131113) (lf 12080930868)) (node (node (lf 303139) (lf 1062957271447494724) (lf 303139) (lf 303139)) (node (lf 16443400341) (lf 1062958370959196230) (lf 16443400341) (lf 16443400341)) (lf 17249018081) (lf 1080987066810892384))) (node (node (node (lf 1155205) (lf 138550545711156) (lf 1155205) (lf 1155205)) (node (lf 134702322573461) (lf 81370840072212) (lf 134702322573461) (lf 134702322573461)) (lf 1990891) (lf 3408207)) (node (node (lf 3422740499) (lf 9150566947541339553850) (lf 3422740499) (lf 3422740499)) (node (lf 139101174472885) (lf 891820483057057828) (lf 139101174472885) (lf 139101174472885)) (lf 62129856946281) (lf 1335312)) (node (node (lf 10478020867438799962124) (lf 129749620613156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8634058123378647646346) (lf 882808885621522488) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16846250203) (lf 16107462768)) (node (node (lf 58827831894059) (lf 129755190755432) (lf 58827831894059) (lf 58827831894059)) (lf 1108007568553853078) (lf 3490065) (lf 16107044880))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (node (lf 135252682399922) (lf 81370840236052) (lf 135252682399922) (lf 135252682399922)) (lf 6778560549) (lf 3539291)) (node (node (lf 10182836931263069331460) (lf 860280996711710732) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564855) (lf 134148204068900) (lf 1564855) (lf 1564855)) (lf 16577880243) (lf 13087473688)) (node (node (lf 270363) (lf 105015306289202) (lf 270363) (lf 270363)) (node (lf 13758931085) (lf 1062960569982206008) (lf 13758931085) (lf 13758931085)) (lf 1056879) (lf 918841538581725238)) (node (node (lf 11142328850567594819598) (lf 76969572335628) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12765696389844703002650) (lf 3178789) (lf 117657945423896))) (node (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487979) (lf 9002902902068126203924) (lf 33539064487979) (lf 33539064487979)) (lf 7181262891) (lf 3285391)) (node (node (lf 10268893331) (lf 1098955282677751820) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 891806189405798442) (lf 1663171) (lf 1663171)) (lf 16712114357) (lf 1135014318682636312)) (node (node (lf 8191210140627507527822) (lf 882810542942093372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16175079629) (lf 1062952873401057340) (lf 16175079629) (lf 16175079629)) (lf 9445859000902036996286) (lf 1117004865827602467)) (node (node (lf 100617462112403) (lf 882782497342423052) (lf 100617462112403) (lf 100617462112403)) (lf 16980385997) (lf 3424565) (lf 105563585773596)))) (node (node (node (node (lf 1335435) (lf 123156980039726) (lf 1335435) (lf 1335435)) (node (lf 33538930286613) (lf 9002902897670079692812) (lf 33538930286613) (lf 33538930286613)) (lf 876647) (lf 3293509)) (node (node (lf 13892706443) (lf 7896044232040197341236) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860085) (lf 1098976173398310948) (lf 68723570860085) (lf 68723570860085)) (lf 1135039063399416012) (lf 3416479)) (node (node (lf 14698111123) (lf 107764957872164) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385855918146) (lf 9002893911361545863218) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 113643749955258445950943288) (lf 12214362166)) (node (node (lf 1400995) (lf 108858631249990) (lf 1400995) (lf 1400995)) (node (lf 16443285653) (lf 1062960569982451786) (lf 16443285653) (lf 16443285653)) (lf 3162371) (lf 10200743952))) (node (node (node (lf 13221601413) (lf 113261912113206) (lf 13221601413) (lf 13221601413)) (node (lf 134152566751380) (lf 801722101290909716) (lf 134152566751380) (lf 134152566751380)) (lf 1990819) (lf 3162451)) (node (node (lf 12013707411) (lf 8043708269816829296716) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898730676) (lf 1062957271447273508) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1657395039200723048) (lf 112163272884240)) (node (node (lf 103914386186381) (lf 12818251814) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551710733) (lf 1098981670956531768) (lf 59928551710733) (lf 59928551710733)) (lf 2072701) (lf 16912769148)) (node (node (lf 102816082649227) (lf 134148204068959) (lf 102816082649227) (lf 102816082649227)) (lf 6510272537) (lf 3293461) (lf 981896874993221648))) (node (node (node (lf 9597722763) (lf 113263388508236) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813337) (lf 7305757411287486660628) (lf 31339772813337) (lf 31339772813337)) (lf 7047274567) (lf 3473761)) (node (node (lf 10537312403) (lf 882810539720867852) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 1098976173398310950) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68727597867061) (lf 864780748853870616)) (node (node (lf 221199) (lf 1004410480989077554) (lf 221199) (lf 221199)) (node (lf 12322848423038629232654) (lf 1098993765584617528) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 974959) (lf 918841538850160698)) (node (node (lf 1581231) (lf 945832893064970252) (lf 1581231) (lf 1581231)) (lf 14698504347) (lf 3309861) (lf 138548666662936))) (node (node (node (lf 112710479093893) (lf 131956428636256) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 945837292588253204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943787) (lf 3482023)) (node (node (lf 12282159251) (lf 860285395295158292) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 9002902914162754109482) (lf 15369543813) (lf 15369543813)) (lf 8121147507) (lf 878300893853155356)) (node (node (lf 6509830173) (lf 1098981670956818492) (lf 6509830173) (lf 6509830173)) (node (lf 16107962572) (lf 8707755023276515573828) (lf 16107962572) (lf 16107962572)) (lf 8658067553) (lf 963883583041880142)) (node (node (lf 8929061901273753084066) (lf 76972793724940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1679517) (lf 3211577) (lf 119857237147676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715425576528734748700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286643) (lf 7748479264659274694668) (lf 33538930286643) (lf 33538930286643)) (lf 778327) (lf 3350935)) (node (node (lf 918820095354028164) (lf 138555109113976) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393259) (lf 801734195516096548) (lf 138001394393259) (lf 138001394393259)) (lf 1941613) (lf 3228021)) (node (node (lf 31338296188949) (lf 891794096455729172) (lf 31338296188949) (lf 31338296188949)) (node (lf 1035945575865442498) (lf 945853783786061874) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712130791) (lf 981891931620196380)) (node (node (lf 6509830161) (lf 909834883244310596) (lf 6509830161) (lf 6509830161)) (node (lf 12470512451469747699730) (lf 8707809066472044118084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8657969249) (lf 1080981571400237142))) (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (node (lf 33538661720085) (lf 1062926485121990668) (lf 33538661720085) (lf 33538661720085)) (lf 1990885) (lf 3342663)) (node (node (lf 149534722342924) (lf 9298023803242437673012) (lf 149534722342924) (lf 149534722342924)) (node (lf 68723570810909) (lf 115454224302116) (lf 68723570810909) (lf 68723570810909)) (lf 7584210991) (lf 3383707)) (node (node (lf 33537051025429) (lf 111063492804644) (lf 33537051025429) (lf 33537051025429)) (node (lf 113813212455051) (lf 7748542335944778924082) (lf 113813212455051) (lf 113813212455051)) (lf 17181909238) (lf 13691543628)) (node (node (lf 10773348927598900822020) (lf 122609103339594) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 5839151127) (lf 3318163) (lf 12080021520))) (node (node (node (lf 1237127) (lf 105565599039546) (lf 1237127) (lf 1237127)) (node (lf 31339772698647) (lf 7748434233061047418900) (lf 31339772698647) (lf 31339772698647)) (lf 7047258181) (lf 3342675)) (node (node (lf 7748434236364146507923) (lf 9150666047623862812768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1098987168514752548) (lf 1564735) (lf 1564735)) (lf 7852679251) (lf 119859854393360)) (node (node (lf 10805813389) (lf 12818645030) (lf 10805813389) (lf 10805813389)) (node (lf 130305886871693) (lf 1062957271447273528) (lf 130305886871693) (lf 130305886871693)) (lf 14020102025498824900668) (lf 878304193998700596)) (node (node (lf 1053937981793255562) (lf 6936642381429482881036) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 794649) (lf 3490077) (lf 95667712540696))) (node (node (node (lf 13624270987) (lf 136353133035596) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542169) (lf 9002857866071852417044) (lf 35737953542169) (lf 35737953542169)) (lf 16577781959) (lf 3260771)) (node (node (lf 10268876933) (lf 945832893937762316) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 1062952873400696870) (lf 1597507) (lf 1597507)) (lf 13724936101522781798452) (lf 963859940656201752)) (node (node (lf 1319055) (lf 105015977410616) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 7748515319844572790844) (lf 13893197967) (lf 13893197967)) (lf 2105583) (lf 927853686511222860)) (node (node (lf 32439284441139) (lf 801717703244398604) (lf 32439284441139) (lf 32439284441139)) (lf 1794253) (lf 3244331) (lf 7084369463003828371480)))) (node (node (node (node (lf 1335429) (lf 98967723868206) (lf 1335429) (lf 1335429)) (node (lf 33538661834789) (lf 7453367388276404027404) (lf 33538661834789) (lf 33538661834789)) (lf 1827031) (lf 3473729)) (node (node (lf 5301739535) (lf 8855355985369596788782) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 97860293378084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13429788191944845590604) (lf 3252619)) (node (node (lf 87971199107220) (lf 81370840555540) (lf 87971199107220) (lf 87971199107220)) (node (lf 8486466157489704943750) (lf 7453331380370105925682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577650871) (lf 1116999920441557020)) (node (node (lf 12953329817) (lf 107759119622212) (lf 12953329817) (lf 12953329817)) (node (lf 1728709) (lf 909835983359918150) (lf 1728709) (lf 1728709)) (lf 17249050865) (lf 1008926176385433690))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 846758097832935444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990887) (lf 3293515)) (node (node (lf 1204243) (lf 9298023804341949300790) (lf 1204243) (lf 1204243)) (node (lf 103916399665309) (lf 882808885621522468) (lf 103916399665309) (lf 103916399665309)) (lf 16040943823) (lf 3539327)) (node (node (lf 85835946946058649289785356) (lf 12818645028) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058124478226456770) (lf 9002956961756329164850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8255332411) (lf 14631067738)) (node (node (lf 10847144907794593103878) (lf 1062964968028889170) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1108007568553951430) (lf 3375377) (lf 13690830864))) (node (node (node (lf 1253511) (lf 138550948364346) (lf 1253511) (lf 1253511)) (node (lf 65424633159703) (lf 882786895388934164) (lf 65424633159703) (lf 65424633159703)) (lf 7315693605) (lf 3391835)) (node (node (lf 10182836931263069331474) (lf 666609717040283660) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516143) (lf 1062964968028782628) (lf 516143) (lf 516143)) (lf 7718199347) (lf 138549404860432)) (node (node (lf 12684861589) (lf 882798991828877354) (lf 12684861589) (lf 12684861589)) (node (lf 1941709) (lf 108858631045176) (lf 1941709) (lf 1941709)) (lf 16980484285) (lf 1135014320561684532)) (node (node (lf 25841409253391) (lf 8707529812508821061644) (lf 25841409253391) (lf 25841409253391)) (lf 1794139) (lf 3473695) (lf 105563317338136))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511308765289750364184) (lf 8707745989688981749780) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1925227) (lf 3178861)) (node (node (lf 1237015) (lf 1062954524816015372) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 7231925411090868355114) (lf 680003) (lf 680003)) (lf 16980582645) (lf 1080971123154092056)) (node (node (lf 1564827) (lf 12818645048) (lf 1564827) (lf 1564827)) (node (lf 15101190349) (lf 7748542341442337062972) (lf 15101190349) (lf 15101190349)) (lf 2056383) (lf 1008918479804039244)) (node (node (lf 92487031301390908245950482) (lf 801717706465624076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1843405) (lf 3227955) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 112161863598126) (lf 1335431) (lf 1335431)) (node (lf 64324987412517) (lf 7748524300655548481548) (lf 64324987412517) (lf 64324987412517)) (lf 2105569) (lf 3178821)) (node (node (lf 5301723143) (lf 9150404814656219037748) (lf 5301723143) (lf 5301723143)) (node (lf 35738222026781) (lf 909824986230177828) (lf 35738222026781) (lf 35738222026781)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 10537361555) (lf 105015306240036) (lf 10537361555) (lf 10537361555)) (node (lf 860229) (lf 7453367409167124955186) (lf 860229) (lf 860229)) (lf 66528306077753) (lf 12080144436)) (node (node (lf 319523) (lf 1098986074036666436) (lf 319523) (lf 319523)) (node (lf 2007237) (lf 945866979402203210) (lf 2007237) (lf 2007237)) (lf 17249018049) (lf 1117015865977405536))) (node (node (node (lf 1220741) (lf 102266795671606) (lf 1220741) (lf 1220741)) (node (lf 134702859460757) (lf 1098959680723779604) (lf 134702859460757) (lf 134702859460757)) (lf 1925315) (lf 3457359)) (node (node (lf 5570453523) (lf 9298122889031309770816) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472861) (lf 909834881834975268) (lf 139101174472861) (lf 139101174472861)) (lf 70926084186217) (lf 107214061027344)) (node (node (lf 86322065875085) (lf 134153237332004) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 891816085010481208) (lf 1679437) (lf 1679437)) (lf 16846250171) (lf 16644333688)) (node (node (lf 10994736874783047434250) (lf 129749620686943) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 9076798001593970114710) (lf 3522833) (lf 16643981328))) (node (node (node (lf 2885787659) (lf 131954281152576) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161174) (lf 1062930883168108564) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443613413) (lf 3318163)) (node (node (lf 86321931657363) (lf 860285394758287372) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564847) (lf 1099008059235991588) (lf 1564847) (lf 1564847)) (lf 16846315699) (lf 878297595049787416)) (node (node (lf 270351) (lf 860290894866645042) (lf 270351) (lf 270351)) (node (lf 130305886822541) (lf 1098989367538040888) (lf 130305886822541) (lf 130305886822541)) (lf 1056863) (lf 963877534855512118)) (node (node (lf 11745452175) (lf 882782497342259212) (lf 11745452175) (lf 11745452175)) (lf 12765696389844702937114) (lf 3195173) (lf 123155503644696))) (node (node (node (lf 9887797105876965343236) (lf 138552827412566) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 32439015923739) (lf 909808495569223700) (lf 32439015923739) (lf 32439015923739)) (lf 15906726091) (lf 3375473)) (node (node (lf 10268893319) (lf 105013292859412) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 1098971775351849002) (lf 1728707) (lf 1728707)) (lf 16980549813) (lf 10940022812)) (node (node (lf 2214830105) (lf 882808887433527356) (lf 2214830105) (lf 2214830105)) (node (lf 15034073292) (lf 1098981670956892220) (lf 15034073292) (lf 15034073292)) (lf 2105473) (lf 1117004870861127756)) (node (node (lf 102816485367955) (lf 891789696731381772) (lf 102816485367955) (lf 102816485367955)) (lf 15101173917) (lf 3359031) (lf 112160655638556)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (node (lf 64325524332597) (lf 7748542315054057996300) (lf 64325524332597) (lf 64325524332597)) (lf 942183) (lf 3342661)) (node (node (lf 11745222791) (lf 8264979113515059462196) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860061) (lf 103358120001572) (lf 68723570860061) (lf 68723570860061)) (lf 1135037413930598604) (lf 3441021)) (node (node (lf 12550627467) (lf 107758515421220) (lf 12550627467) (lf 12550627467)) (node (lf 99739700883462732043010058) (lf 7453376416366379712562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140754200477940) (lf 12483584058)) (node (node (lf 1466531) (lf 1098987168514957382) (lf 1466531) (lf 1466531)) (node (lf 134154513055892) (lf 1098989367538286666) (lf 134154513055892) (lf 134154513055892)) (lf 3187075) (lf 10469212176))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574676) (lf 6936777493816350752788) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 8929278100447367282850) (lf 3195219)) (node (node (lf 14161191059) (lf 8265105227498765598796) (lf 14161191059) (lf 14161191059)) (node (lf 9298023808194401697948) (lf 1098986069003108388) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1974511) (lf 113260637044752)) (node (node (lf 10537361549) (lf 107764957872166) (lf 10537361549) (lf 10537361549)) (node (lf 59928551661581) (lf 891820483057057848) (lf 59928551661581) (lf 59928551661581)) (lf 68727329366077) (lf 918841538044854318)) (node (node (lf 129205167055019) (lf 1099008059235991647) (lf 129205167055019) (lf 129205167055019)) (lf 991319) (lf 3326229) (lf 1080976068271767568))) (node (node (node (lf 10403029131) (lf 117661435084876) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136309) (lf 7453331363877431509012) (lf 66524279136309) (lf 66524279136309)) (lf 7047274535) (lf 3490145)) (node (node (lf 86321931657349) (lf 882782499154460684) (lf 86321931657349) (lf 86321931657349)) (node (lf 11806492703664705568800) (lf 103358120001574) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 66528306044981) (lf 878307490654584856)) (node (node (lf 778255) (lf 945860937054306354) (lf 778255) (lf 778255)) (node (lf 12322920488879339945998) (lf 129749620686904) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 909407) (lf 963877535123947578)) (node (node (lf 1974447) (lf 76972793561100) (lf 1974447) (lf 1974447)) (lf 9224371956382669815962) (lf 3326245) (lf 8264925054926368129048))) (node (node (node (lf 85771370446980) (lf 136354475212896) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916399648939) (lf 1098959680724336660) (lf 103916399648939) (lf 103916399648939)) (lf 16846250187) (lf 3506545)) (node (node (lf 14429642899) (lf 105013293023252) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878448541828) (lf 9002956957358282653738) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147479) (lf 918823944650850332)) (node (node (lf 2214797329) (lf 891820491177246788) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 9002902928456405270596) (lf 1728595) (lf 1728595)) (lf 8658067521) (lf 1008919579315667022)) (node (node (lf 8929043885775664726162) (lf 1062926485121597452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2072733) (lf 3277113) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p18355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbea33ec47517e119862028be68caf00bc5db465388a62f3a0d3c195034d14a60188528834306540d042df85920b7a0dcc199037106ee0cc81ba864b0bb41924615830a1fa220ac403082906c60cb81b0835f065c0d741d5859e0752190c2ed0641068e0ca81a2835306540d441f1833607c216dc2c905b50e1e1778386860b0bac182438385de0e0a1c2c2ef07090f4e20283d287af10141eb435f88120d7a1e8c40507a1172e30a85ca8c27185430945b78c2a16da0b0c66102c1171e33085c68c73198431c46078cc2194a2dac6610b69001e30380068bbf181c2ef45f38c0e17ca2d2c6570b4916b632b85ac8c8b195c322467b8cfa19ea31bc67d0c6d134634984d08beb1a4c2fa46898d3a1a6a327c69d0c9d199e35386668b531a9c2d4464d8d4e1932319c6a70c65180635386008bef1a9c2fb46758cea1a222ffc6750bfd192e34b864a8bfb1a5c2fe46658d2a19922cec6950b3918f634a863c8ac31aac2b046838d5e1582335c6ad0ac119a635485608ccf1a942b044d18d061342210c6670841199633284208ba719ac21045d18cd210820b0c5d102c1173e2e781608b97174c0b045a98b960582003c5a9000d16962d280068b3b167400345c382fa100c20a865b0d3a170c08881330d3614b42a086590d4e180410c827a979b06542258bcc84f70b2c13d427d859609f21eac40507a90ea620383a886bb10241ae436188120d8218fc2ed063d0c8e1768322863b0bb418e438985de0e22249c19d09250a2e169828a914b0b444524c07881e302a5fbc18717ed2f7e2c58bde97db11d46034be389b22fb25eec2f517c52eee1748bba97ab113c5ea4bd780922f5a5d6c2cb17b910361788bac83b70b5c0ed436d88220db20e1c19d0385071e0ce81c6838b06740e242ff85e20bfa198c2f506610cbe17a832e84ab0b5412a425985aa0962148c2d305210a261698288839306740e441fb833e07ea0ffc19f03fd0e3617b838c861b0bcc18643b7881e0eda1dac40f07690ece20783b284a70b54129425785aa095a101c19f040507f60cf81fc8403067c10041cb833a072a187c2f3061d0c2e179830a860f0bcc183430985e60c22199c2f506650cd617a8334875f103c1d743b1881e0ec2172c2d105c90f7e20683de912f067444b4bb5881e2ed25edc19f17b5307e0f78bf301a517362e68160885f10bc27c45f98d2617e260ec4e50c3a1a2a249c1d700ca071a248c5bd0d15027e2488493087d026e04f809b0049306e16a850b01f2095a60cc17b052e305e08881328b9305f43318133095b18542e4428b8a660a2a255c4ad095610fa60ac2d501f2094a348c6930d21304e17b82f1073d0a36169828c9823080c01281bd023e0a3a0f7c19b03dd22962c882e48fd70b440c782b505c917a63f585e88b5702340ea446188c2132c1258421036216ac335428f85a60a3a44bc48300da07223f3c57909ba15023f2c19900ae06e23f1c7e30fb60efc3ea47e387820f2c43a47e18fce1f843f1889504da225a3f1c26104ca22923f0c7e70fca1f8413187e2981f15ac2b18526981b15ec2a04c0b81f60eca604c02d05f5301e0cc805b03710bee22682fa8b3f0cfc226847305d2066402b802d0b3d187632b861c980b02cc017822d176e2ebc06845bd8cae16f2601c61f0b7f181c2df453b885a10bc29d4c01884a109c29d4bff85a2166c0c982e483a7129c167808d03a52ff62bd852b0912150c25d8bfb8d361a7433c4bf98afe0b6a5fbc4030b0e10525fac44b0a7e123a0dbc44f08e6066402b8bd5036e190c2ea4bf38bda16e25f8c05b036d17b634a85ec97df218c244888097db03141c64251859a09425efc2c917bd2fae35385e88263100c20a81310113196c34e85c2810b0214005808897d305740544be782260f5a5f2c4a709792f8e031833497c3100c0c48bdf082a184432fc6610cbd2f7e0c482de97bb14c408a827a97b7136406281fe8a53086405880d2834f11240d345258a5215942924bd98ce217625ebc42908460c2a5eac195005606a25e9c47109192f4601a8082979f06545e6c22903512f2e17482fa979311cc2464bc7820a03425e2c18f021d2f0e0c5810e8d1f1864338c68f0ce12f061148bbf8a7e139a2d3c61d0b4e17962ee81a48b3f06e42f2859f0c2e0bea314c6290d2a185a5dec10d021605d25ddc45100620bea5dcc0b301a52ede229822d03512ed6287810307652ece17784c701660e225d8c0d3175f176c2ddc6750b752eb601e82fe9757018403f40bb85ea120c0368332817302ec05c817497530ffc24e4ba7882212c41b645e3833e08d45d345ab8b56178a312c6570c4922b62b084bd0d4a1fae35386768cdb1a5431446218b3e1882321c6950bc9190607d81748b47168c32145a18b4219b2315c62b0d1e1902317c48f0c521a5433745ef8b4e18ba2f0c6950bc1179e2f7868f0bcd16ce32e84a18cfa16ca24ec4a1084a1272080c10101fa009207bc0f701ea00923f4c08d01550b7616482dc8fcf1fa43f5826b04be1f9a3f5c7e9115a09743f547e984d2096c13387e8974f02f426981fe974b2e945aa833f16812e9619e833b168d06960ca81a497472e945d18ba7156608245894ba5974a087c103821b15392e9e106822315212e8e5d18ba5974a084c1148a8e974b2ab41078b0c97472a7c58082171679) (ReplayFast.packedGroup 6 0x69c4c64cfb8352131c05985d50bba176c31e85bd0cea0e1c06883c309c92efe1168cb2928f131c5df4653834e194c4c6468d835a06d4332465385aa0b4c63e82050066194c4a3868c8ca70b541698c7d0462339c2f189bb12f2130c10284e70a7a00cc329869d0bba18745e58337136a127e2138435093d338e16982d719c5069e18b81a699a3003400a80528a2f003400d8080834f079416982d5034e081463e8cb3045a240a0d3cccb13120bbc46e88fb08be065c16982d505ae145c0fd8c7d03fa02bc00d8903098610d401781cb034e25342ea863d0cca0e242398475079e264c4c28347868e334228bc1a311ba0b5c16885dd0bae16f42d085170966078a28bcccb131223ec22f82d305aa11b428b8997046a134c4818203005e00540598035178f2f1c029447985a60b5c23c8ce28a2f145c4b54cf983462f665ec848c99c30b5c16881e292a311cc238895119c2268a470c8d519c2238267bc2610f5126c605982d305aa332c10184d3136133d605880b3122e332c4954cf380ae01644a68ce1130933c611181a880e701cc2ce41b98c8606e2677c26519db09b441c4ceb99d61124223891c99d7263422a892e99d316842364ce785a60b5405e820299670b4c16a899719662562672c23312e9338e03081ca99c30b4c16b848300da072a66fc4730cc933762de80d299b711d41904cd9885a0cca66bc4090132058266ac35b09660de22d2c5a50bb925be4b7851b0a3226ea4b7c96f0a2a25ca668c47717b9318602980130101312616b82d10982078a4a4cc491795251e2ef81a8927f318409948fb91f6251a49ec0590bba16b403c491386c602ea47dc91311f60c5c49f493b80920c32489c913005e24ec4a4820519a217742de80d1021224f2669c151058133464898949040a327a667c15105a60b442a682c0999b01240294cc5824a33124a1c29f108d24ee05980b1128624ec665c2d305aa332606284d90405331e01c82fe998b14f41604cc38a321392660c6710915328e16982d7194532fe42c82611085313e16982d7189d32f6131826101a212442724cbb82960aea65cc2d305a2054415d4cb389a607f24a4c949122524fe1cc893e994b11cc3f24949994a24ec4a48209127932b628a8832994701840e14949995a328c49f8cb3129220ca65bc02f01a232d65d781a8929324f40b98169021e14641ce8948996705cc2b481690ae6043c1ce8522994732b40828455006606a42ee85bd196623ec65180d09967329449d8455006606a42ea863d127a15a42b98cb31292148c28c8832996732ac419839512860efc658c4cf016e0e1a657c10901a132b616a82d1127a1f84655c5690ae6149a654c5690ae6148a652c2d305aa0b440fe81fb18fa134c05788fb129208b40178453035217742ed85bd0cea034465281050a261f8449e4ca78352139433a85da994b0b4c16a81fd0986134c272894899470b4c16a80af016207ec49d4ca181d2043a26bc2a30d290b2e165852d0ccd135626b84d48a8714b42a14c9f805e068264ec45b0819315e04c8c569937197c303841502aa0f5a32dc52b0afa05f462882a70cb532662c684ef0a45325e2ca8522985330a416f4c95822214b413d4c9387de0de2648c353093930ee14f8c3a991f129425d4c8d90fe322e1e587d6876f040c1db4bf98a562fe2644c489110d321e0758152990b0604151857f04ce0b6a626c57f0a56313263bc11b051d317e0798c76984b081463e8ba2976f062461245b382f215ec03a8c5e81cf05e42da85c7176d02a62d980a881b7036c073802498b7316c0544c83806a01fa640c38b076531fe01b8052975b079c5d64c7d817a07ea63dc601175931e608183b48cb7196c2a04bf98afa2fe263bc50304a12f3e027805101ee2f3a63ac05318e700540764c718b9618ea637c0f30a061aba636cc21015531ae296852b116930ee088852d187604d2634c03b00fd319e233830c874f181c089852b02c20e9c1ea4c6581f2043a631c2dd026a31862e3861098bf12243564c5d822e04640124c5b8942173a31ac64f0c69316618d8c5789520d7a26ac4d50ae917be2f785d098ab16742ea81a88d5b023425386ac986f0a9461b4c53811a02a2628c57d0829310e1528c42989f11e40e24641881e1902626c2dd0a86312e344860a81bf037c06b8024987b057461e4c498352177c30f4c4783a62fac2d745318a620c6c1eb410182020962622c09906c1310e0bd8be8988314e41ef4c3f8076020261ec2dd185202a261dc543095b12b435145c5826a171405441f983f2094a61cc0f904b12fe65fc8414986f15fc16e4c35894a0d7a619cbd518632f642474c2f8cfe12f2616c17d082930ae2c482dc985316d43084c2783122fa2612c58b05b92fa62c58be898471284055467b8cf612f2044c135011210522dbc5b70155308631985ae982302ac2db84bc8b8b12842e24c0b8b46186a604c52b07a930161a8808497f3150c32dc6890cb52fc65fb85b301552fa65f082dc97cf0b6c5f0c6110cbe10525e7c02501b6043a5e0c045008e05d25dbcbe902691abe0b0866a8d5b02a425d85b78b6e1a02355c52b0cc11aa604780aa8d4f150422585428d4b067c6084461832e1182098c17d02611a762298bc08d370b245f04697867e30222d5c2cf0b551a561648bf88d27065460242fb85d2)) (q (ReplayFast.packedGroup 6 0x18745e58239024e04ac05880d3034e0342095c8fb048a23fa084c455006605cc2b982d111fa255c11381a90bba16f408484f509ee04ac0d6829f052e22e41c883b3077e22da0d6c1ad11f904ae4ab88fd025606b606980b30722257a095c17305a615cc1688391108e257c1d982a5016606b4459410982e60b4c2b982d102120e444af83b3016604ac44e81ad87820342095c29f052e229c1f884ef11460f14419410982122552093c2d305aa0b44095409188aa00cc16982d505a208fc2e9809112ae258c0d485dd0bb616f433a8127025711e4449889507fe0a6444c41278256255c1688127053e0a5c27488a707e20f14451412791fa0b4406a812710120fcc1e388a282570b4c413412784c22552048c45500660ba447d82d3058e0b5c1688529122225ec46580b1035217542ee85df0b7a034c092812b024e11e412481ad1136222415285a7114202441f885cb113e198c329c58b082906b6092847904ea06b44a945298a520c5c48645298992115401988fb016214a40d485d50bda07bc12289668a5302c42648455006606a42ea85dd0bb617b42de867503e214a414f84e68be31a1c1ac80870ca6222c46b88cd0be223ca445c653047a32e2329c4550066333c329410982120352403c455006606a2329c8d7119a236405882150ca606a22f8c4c9042a02c42f845d38ba623f411689628d0f0d6404388fb12b2240c343868b848a25aa343c0b1042a00bc3438997034202c42ea85ed03de133c1c889888d0f114c26481a903de17b42ea45f1805e114c2f881a88c3730dc2d486088c3305ec63145f185a60b442ee85db0b7a19d40698cc509cd174e10b82151221169e22a803305d2065c0d58c5483db115401981a48397169c5e5405584ea238446a80b105d20b5416b82d1053e0a5c0e588ef0a9222bc44681ed00a9072e19c8471091d015647d819705a60b5c02a41ad91f6065c16982d705a207b414b888b00ab06b40d585d30b3a11bc02a81ca84df091413745bf853220a21acc087123a0d6448c44c5806a333224fc58505bd11e616982d505a2224c44a8297100d0d6648b88fb048a23441ac841b089a11444998937093e11e426285bf073623da2dfc0b1006203445f981ee898b23ec12282d505a233b224fc20b093e23da23cc479122a0b4c16884c504ea246c2a582bd058208dc09288f7016200c460f44c585a60b5444984f511550d6648b835911a223dc24f839b126e13141c9892a898b132447d8245016e07bc2f686851985127e16982d1040a081c65d891a86b3245c47d824511a202c4018820b06b224ac08480d10b7217b40f784c9072224da1acc20b006202c447d8245099e07bc2f883478b7a187406980d11796069e0928105066e3182043c2d305aa069c4b9891d11a2327c1028087126e08d4269823311ee080c454800d0036312447b891b194624544998473068e0cdc041434780620b4c1688bcb0c3e18642df867101a6123c1528942810f069c468808719462452043c1a7123a25cc4688c9f093e339c47b803105a60b54101801b015e0034665892b098e081430d84e5010e0cdc1ac8bbb1266187c4a385bf01a603440bb84c51231021e0d38ccb1256131c4b988d1193e081448e849f19ce23dc16982d504060034057801b00621a1c3458933068e0f3c1c486470b7e021a345c1a7199624ac263897311a2327c102891d093e339c47b82d305aa080c00680af0036186c273853d05a2251c66946879256131c49384750d0e00c42dd808781a60494043468785d223ec0cb8d070841186e018868b0b7a18740698bbb024a0cdc043449f999624ac263820505d210d467189150d0e24cc24f835917ea139c342863d07120f3c5ee892708ea248224fc6871266332c49584c7040a000c67a88f7093e186c33a84e717eb14f467d449f886a24ac263820505d22f2c19b8bf509ce14f424f4bf58d0a00ec6718915124211d44938063029a021a490c8fb032e341c3324687886a338c48a8ccb1256131c10282e911f6065c2398bf5000633d447b8231123614fc2738d090d0a1a1c30e86650ce22f2c231848b066e0ce449084b3124e0d8c1bc4bf5886a338c48a8473199624ac263820519fa23dc118891b0a7e139c68486870c8a19c41c48bf5079e0cdc66e4cfd886a332c49584c7040a33f434584e70a7a342a67ec4c719f9342e16982d10a7e334e669891a993f332c16982d503f631f40fe800d015e006c2698cb9193d33f630e8cfd066e2eea684c2e911f6065c2e88d0788be24ba67ec6450c3a0e245dd83cf19bb0ce45ee8926993f24dc495891d11ee00c4261891b0456337464f893319f70d6424f4cdd8ade15a429e855109ce0d6434580870b7a04945dc4c9f80620b4c168822b0a7e251c45088a70d160a5c66e4bc78bc206ba4b9c1a7123a111c49741a783ca069c22a84531966265c102823512d6240c01788a9193e194e2ee85bd195d069e67e8653034e332c48689ab12e600cc67d4973999626ac059803305a60b544dd84d3040625cc0068015035217742de8bc69a0b00d40298d038026020a680c3370109318601a8c6092e70b4c16a8205044207f426989728d1f2f2c347848c9363054404248a9815e26c2262c1e505a60b54168826504da22a408881350b82180413d8c95098a139a67fc407070d33ee1168cfa99fb) (ReplayFast.packedGroup 6 0x624519423f80da08fa653c453194d34ae2998290985306146144d298a12147a614cc29015525be2858c3886570cac1b648ed92de20ca275c4eb11d90ed628483b498ef0abc63b4d2788ce15d2692c89703b517a60c282dc8977129c25d85e903a912f62c084bc819b00bc0664d1989a6080a642c19f01ea03e468c45bf904e16fc41a468f854615fc3478c8481ab11fc19740cf81aa000c06745a58b4a0682691c0b301622c62248c453092124de2258936888f11542234c598a163162622c4a9188934862278932997b143c62c4be384b632f21d3c405074d0d7e204835e8a5302cc2944bdd89ee09025dccbb917ba2f8a425c84b10a9336e02d8cda888f11342238ad29a3f112422784551715139e26484e6991732fc3e74bb1997e2ec43ed44bd88d612f23b2c3c51915099613287649a13162416f42659a1209b4132484b90961ffa68ec3c70fb5212e14b884a818b03141cf4d1b8a56044c1ea47658eca1bca68cc1ff087603da68bc16b02e201bc07b490188f60d94197415b9202056c13d4089830e01d40444d15808606c2689c0350101344615384ac9a1f29345808215153d02a605484149a1b032411e4c69808631a245cc3e71171342e007801d0101342613282630db51d963b282610eb5341e5af89fd067e2d12537c33b14dd33f626981fe99f733ec67e879699f70f1467d4cfd87721e2267dc3bf0f0922d60898111116933e602f805d02e91d4e16082388dbf01a40ba425781de095a256c52b022612b223ec47d0389099636f82650ea51ae635c82650d61206612e88388fcf023440c44ad826612b43f347f384ce20ca14ac2950fde0a5c413429585420a543f94cf589f22e8a676c03b01d9338e0cf825499bf0b2c296829f19bb1a642a04cd790020a944424cd3854e1fd21d7c2f705e60eba65fccef197d1b5636986d5087d1cee39b873b087d1cce3988733087d333e667887f077221d2667c3c5077e21c226cc4d9073d332e05281748f4305f43d046358c6a0262662c52b0226150425681329987330c13682690f91330e3e7826b10510c86059832097c30a943ff41818b1606045f08c84998309fc0e24cb989ba151a65ac10304ad32be2b385710a4117262e48414993f0aa4101823c97cf0ab415a8200918f0f1c1e588c69467162c5f348fd91fa28ca64ac033179531e61338261104927e65d289ff13ea0ce44fc4c71902a09b43e34c6988c60c12631c33905f531660818258978f2f1c2ea4c55998217620d7c463035d2f765ee8bb898a72e74513833b17152fa60618be88d2b05ec15286949897193c3054c3d84fe08f261bc02f0349170e2be85c2983f09fc1604a33958e28cc10c8a94827b017c09e4bf58072014a08cc119023e0b0a565cabd13c20cec5654bf382420a425f4c281040126e64dc884304b621625f1c7d707761f525eec3c9078621c25dcc7db10fe0ef443a413d827a01fa4b9c03b12e5254e00589529763098c3e541c9850a07224dcc25f04d220e24d3c835091220aa4c8c0b901d925ce0a580ed003601fa4b3c34301a5213e4b382a3052a213a4b3c847053a216a4afc95f156e0cf44eb495f867e0ce44ed495580c2020a4a9c01300a5252606081fe928f01241854117822e031a4a1c44f19f10d660158358912b00c444a49378456251a2e9c3390ba5170e14e85c2926700ac0d248d5805e23522a5c4570a9524ae01688948a630b3c66b40998132316208ac1150a61249e0c28c529243061c5f447eb853e325234bc17b186d0ba617486968cfb066433e4657832a195a2c8c5910fd5246622a88ee922f0f6419a49158a1e31e2137c20904dd2406280825091ff0134184404b809605d247ec8fd042e085453a48fd948608b459246e989aa0802373c6e70dd210fa47bc5b501551a6e2c5869a91e7023c252836087bb01ac1ee833491df00cc4a448ed8b1a147a472c18d05c9238627a8524892300bc116849091b713240f748d98c7a0e1a190c02f0641235e26788ae91ab08840d448d18036003403f46258c4a17722a5c54b093123360a58c68919702cc65748b9871a0e7a45bc4ef058922ce01780d0915f06642218cde915707fc14848a981d60212272c4c709c9229e00d80ec914702f4076435f98e20d7a450c0bd0401227e13a8bec913b00d40294491898e12445dc489b88b2331a44cc425198d225619d8bca9127130424c488d84fe0af2066ccb50199072e01981ca89231244273488b9116102c208837691170d3c1a4899106a223b4205841113720d0c4d3837b066e00b425985d291130534042467b85be19ec30748098312162c29582a309ae1a3e62585408d0f0bdc5f1462f80920c222f8c07502f215ec15285e5987a318a2e9c471089a1a3a2d3c5930a4d14a62de864501a20f0c1c341af808606ba23cc4c109390ede2d685e486b32ec45ea434788920692190cbb1035108fe2418334835b11c419e812719aa12320d3c059067a01da095c2730405049e02c8471067a0c82084c50f076d034e212842306c60c2c009833281230164238833d0c5e0c8202ac359010e1a1c01984550be2024408488d7119a236c10a80b1035217542ee85d90bbe17b42de867101a601540f88391099e2392084c109024e083c10a8900824f042422a8033024e24040d480b1068e1772093c10908aa00cc0d485dd0b7a))) (q (q (ReplayFast.packedGroup 6 0x28c5d34619987a09022e4c95f1595167607d810e8427084c11485a48427167451b821314551676108822b1539159e1e387c88a1f119c287893a8a6f05f42e444b9936a0cfc47444838906276c0168ab6890700ac0198a0e888f119c284893a818f0d0406344218a1632621edc5710ace149a1d0cd1f088e2af42218aba871b165c0d5430f88ce1424187407780b201da1c4caa90a2a2ab21c0c0fb0a120eca1accbfb0971071e2878cb481ff14dc14840738736290202bc33f00e60cf458b833701fe015c0e3841906c60dda02bc0ff00e60cfc19e8b1700ae01ac033804112ba05d41ac80fb038e0d8c47f435992a6015e039833f067a2c5c19b805706620f841bb4057867e01cc19e8b1701fe2b6c1ac8aef00ae117c0cb833706b60d8c58a804307020f6448b84350726290401483890baa0e4458e865715250e2617586210b3a0c1405783a107190e06039833f15b60cf458b8363162a010c175835b01fe0d64577805708be065c58c8a93005634842ea86210b3a22bc1c0830486b30cdc48981c7862a2c520ccc06d0906071a07fc073067e2c6a06ac06706ce0cc2069c3db01a901ce03980d307322922069c31500e60cf419b80d3018e0e6452140d387322912063c0d306c60bfc004800b19b20c2a039c33d066e01cc0058199018e0bfc59189671651031e19b833d00e6002c0cc83590052032417f845b01fe259c0638a9511fa14541c440ff805203fc54b4389898e329a1acc2ff071e2c844b38b26833306641ac838f005208b418a8b2d098e1a4c1e58ca683330d64225838f05d601cc19e8a99152e02cc26383a300da0e1c54385a3033211cc210845d15350d661cb82fd862a2cc2063c397164901ce19b8899066e331c19e845b00e62cac59889670d1501ce19e8073071e2c9c59689670c3101ce17882fd0856031c012803f067a01cc54b89670d0501ce05982ef00520654116865706b201cc2ea40c788b6108c014833d071e031c5938a97165203fe59584c70a2a08b465340c7802a02bc0648337066a0f3c06380ff061a1a0c1c48b310d170c54592468395360c5454a43898cae175431e8389165a186618a8b208bff085c114822d147d16962d28215044e2c4a2d2ca67041e292a270c17900ea1ab226bc2a71971125e2cb8d3a883f0b4c1688cba858f079c580427789aa080a0abc2d910661f8426b40bf8502080a056c037017d029e0538157015909be2bf81130c3108be0478c6d11e5056e14e815a83eb165c47241eb8386019436f41ab8a16149a0d0c6e30dc20092097c449034504b65d88c8a825311542248b44820f322444140e1886e10a424b40cd88460c3205ac19d03b502c613482a309ba08ba04ac1f504a5010648e82d50162010404a8cf30056038448180b512b232cc1168721104902d647d82d5042a02d4066882481c3247404a802b19e6010405888fb05a60b5463e8959016a03346508824819b065c0f581e703561c5c2d240b585aa0b5c40781e71021025602080b105a60b4446e808700aa328c4ac894d04ea32ec4ba4041840a02c448e88c911f60b1c16a82d705a203844ac812d102220e402088dd00aa328c064894d04ea09dc0e78975046e052c4cb87f108a613240bd81a3025e17542e085ed0b5202d40f74041840a247401581a10baa17840208005025a23ec0d8845f131901062ea85ed123a00ac67982d105aa04b441c871d05ae20440708959040a02c447d819711920b1c0f7859d11b6106c20f852f0996010c04a8041132e25fc4b5898d020e253413a80cd12ea08dc48141078baa19b416982d7112e313c0e28985132610b4093835b128d03362eb85a10bb617fc13b81d1019a09bc23681070b121aba066c58519de1a0c06681290b9504b607089590d1623ea070c2050162247447d819705a60b5416b82d11992021c4c4802b05de04b4481823119ce08d44b58975098610d44cb81c508a606844a685d50bb619d407084e10d1a2052270c29904c61382070c20505aa0b4441c829705321fc427080e119de1f2a096c2d505a633244c4891d010e081416880b319d625ac4138cbf019a1a4c0968ce5132d209e16a82050e420b4441c80b10ad215cc290823309e225d414c88448e430b541698cc913120bbc48e88fb010e00ac67980b3032e0b5c16881a10baa17742ce85bd035620544b58261116502c648e88fb032e0b4c16a82d7106e211c4818055005e33cc40987210356209c10281a10baa167405880b312b233244c44827908e240c48e82d3104e08545df4847923a0b4c16a884718fa209c4ac8ca1841225aa423c83705a60b44423817302d225ac1308ca10f9920de16982d5106d2f662278bd91a41350e41d885104c6219a5d8c2d9176135060cc80570b3933761a68c9c8713131c1c4411d806600c451540c7823a031a5e3cbc70349056e26e852d0af2079c12f8cdd0bee18040ad4d3f811a316a69ec4f309da10fa199c067066534ee0c782e49a7305b41ef4c4182423102460c38b118134de2ef8d209a6b0e2c45e4d338812101402d8475064930c62398c309a63018c0414d2f824a021218fc409080a0c7a605c39311cd0e0e2638405080e0e0a17dc405080e131c17d8c0b070534b6204840508e20c7218fc059063d0e16202840701660e1205fc0bf00490c8e2388322891714fc225848a9467) (ReplayFast.packedGroup 6 0xbd417b8b6b07462dba04cc07305e60bd417b8109075e0ec435686e109f615942b5857101de05ac0b2817107be0db4132814f04a217ec2fb860903721bcc3c8878101321c3c0bb81130a621d1438b86950f360fec1f887770f2e0c6c08e40998d5a0bcc17b83b102e20bd41d7857106da1e040b5856b07be1e4437086f309f603bc0a782510bee18242fd86390c0e197c1ea879707e20fdc3cd8777013214ac18d874507ae1c5c0aa857f05bd0f560c183ff18a21e6a0dcc07305e60bdc08486ad0dc20ebc2b283b102ca09940b882f50ae20db40b5856b07be10ec0118019003e00440dc83c90dd61b941f486d107fa054c64381a1073607fc1ea86d887d31b841e482f305ee0ec40b882f5075e15c41b686e502d615ac1ef86eb09f603bc0a782510bee18242fd817d022614c40dd86d6837301cc0dc83af09f60bcc17b81090d5a1b842b283b102ca0994077814f04a217dc30485fb02e20bd42b8836d02d615ac1ef86ed0f1e1dfc1f4870b02ee044c0dd85310e850fa621d802305ea0ff40a98c870ede0e6c0ff874d07ab0c6c5958b0f04522a5a0dcc6e107e206e416dc3f307961b420dcc3af0aca0bcc17b83b102ca13ec08486ad0dc20994077814f04a217dc30485fb02d60bd42b583df02e215c40dc83ef05e60bd41b680230032007c00881a10eda1d9c0bb8113037614c439f41b9875e159417982f70762059427d81090d5a1b8413280ef029e09442fd860702e20bd42b8836d02d615ac1ef83cb0dd61bd40dc86e48377127c38b41b986361aaa0a7c2f305ee1b8435681090db60f2c3ad411d8cbe181c1ea40b1887610a421b843107921cca039c2f105ee047410280730d5a1b842dc8845087610a417882f709f20e7a039c11d040a10ec21480730a2602c4609854d09f102c6039814f01620efc38240b1823a0e6c03980b1037210ec102802303fe0bc417981bb0a322c0c1888b04837710ec102802303fe2c3436a825f0ead06e61028011029e008c07680c9052610ec17a82f7182a08045f381b90f1a31043c184ad02f21b0a058c205029e0324149872504d216140bd82db0c1a18442fa85c7016204cc23a83bb07d206ec3c9447585ea0bdc60c81330ebe31043c143e985260fc41f4870b0f1e04ce0bd8113026511461f987068843202415f869f0d4617e43098c5f0d2a1e141f98704857f14ac2bf854083770bd417b8c4107d60afa0a4c43b085210dc21886e70f061e34295868e80e7047410282930876008c214843708620bd417b8073029222540ff8201188206e43c486e70842142c0dd8c65031e0b120ddc7830e0a044c064839b0a46325c2bb85370f0906e621d8205004607fc21481b90a9a13e416282e3035506e621d82050046080413f827303fe0b545f4801f05e2004417a82f7073e03b464281bb08a20e8c5cd8a2515a22bfc0dc8b8888a30bc417982f5172628745bf8ac715fa06e602c833b0056115423a81b9179506ee10282f105e60bd444981bb08a6088c5a589f715ea2cfc02c892b08ea06e60dc86168377006400f82f105e60bd455a8ac1124a2a2c4ec845100b20cec2cf847512562b1430b854f0c8619b40dd8cdb039a0d6c162818f1995224e214843705e20bdc1d188d904462ae44ee8a8d0b3e2b3c2a7889291b30bc417b83111685225608e82f305ee1cb446c871907361b5411188948dab0bcc17b8b2f07462c920a4c073023a0814149843b085210dc218814f02920fcc1f583ff1826136c36a88d90f1a1b9c3c287830afa319429587570a821a643008bad0ebe0aac392825b10111b5621d8023085210dc21881ff18ca1b5246cc2f305ee16ec38c8221112b2c141d18b068e330bcc17b8a9907462a52039c11d040a10ec21481050b72304c26d854d09f20f0403945bb85e60bdc52383a3148516e6011801111b501ce08e82050876008c17a82f700e607fc100842118821e343c1852b0d1e0e343924073823a0bc42dc8a9316062c7411080728b73047414985b90e0a0fcc0a783fd07d61e143b4878303060ffc3c685bb13ce270c11089d28b770cfc5fc45b9820a0814011801105e6049406580ed0622290a001c6850006236208ec5b9023a053c2dd871901d2006400880528e33008c00880ed0dc21d2a2ddc43b004616ec11881ff077e0ee4419874d0a16325a2ddc5bb05e60bd417b83bf06222c7c54a8b2113da2c9422a84c7183a24aa2ddc2f105e60bdc58c83a3162916e6609811d87361c6411982f105ee23a408e83a3112a2a4c4f58a41160600ac69188cb0b7216ec31e85db070e106c46a489591d20c4408ec2f105e60bd458f8b15152a290c4f68b05023a115444a8c03119523a617882f305ee2c641888b2091bb0bc417b87010eda1dec1cf817b02261a5c064893e91b7053c07645e78a16095213ac0b704ea07c42f38bec919319b430b892a916703a41cf489982360a22132c2e504c9072e22a81ca908f11c419c848c908b15341cf4839829601fa41bc50b0b4d209e2318d149023007c008835101051f86290856b0aa10f56330855318590e961d283d48c6b061c05445ff863618d435545a58bfe1692390c2f305ee101c20486e50dbe1df238ec18d056e229238bc1dd0e491b8e1de86d08dc30bcc17b86df81f60ec2356c509075d1a36258868c8d27061c5f8468d85e60bd4051836c8d07)) (q (ReplayFast.packedGroup 6 0x2660cf809884eb067c13a429b8e2a1c7c14d86f6853b1c5439e829d0e3d0a6607d83b4830713bc29240b58e2602d40c181df06f5092e13c824904961aba146cd2b057509d627a823a84df061409a4265811e30a20fac2990e3d06ee37b82970e3d06e6047816a83070fbc389872703be060a0cdc17103b5060e1f88735030602d435a87290e7a023c2bd8c8f0cfe1a0431c8613186a0c6c39781210e3e066c0ee872283370a642f4418389121cf205ac0a3096202d2075c0eb047105260cf8a3d042e28b2090c121029106060cf819d05620a2a0b5c5851851055e2a385530a8905562878c38829f05f40bd81790f7505260cf819d0a720a42054c17d00ea02a209ac5890cf504766228c210c2904562fe85d682130b24089861a81c3142c12c409785562392049c2ad03c501ce14f8c1680470a9413740079022001a00fc4cf04e900661cd852480230c0c6224007800e00440aa40078772001a008c007002201cc00c83f103ca0efc1f983ef07c21c043bb876d0ef6306c3aa86bd01e60b34295811302f2007c3b3868d06e61cfc3b984a7011a15ec0dc401f82f2140c07982cd0a56044c203808f06060e9c2e585a90c221a84324863b0b820ea46228361016e133c39f85550e2e0a9434a82bf02661a9c09a802917c500660038019003e0cdc1f880e105e20bcc011809302120cf404b83a31419042617882f305ea0bdc23a4093867e0ce4049402385e60fa4011833b0622286a011c2f105e60bdc5c383a316f9007e17882f305ea0dcc360830307c21b1c18d80228033001c00f83e1003204541b983f1021104561f9870282130f5c1498451066e0de434683f30e221c3437d80b1894e2ff200cc00705e20bcc03a80970746006204bc2f105e60bdc50b83111421007e1f08007003e114418d82f105e60bd4181802396f20c5c5c7401f85e20bcc03a83030033283418b8a1880230bcc17a801906e60fcc1f783e100220f0436886eb0dca1ac4181831b00ea285200cc3f307e20fbc1f080e100220f0437786d10dea1bac24483e906361b9434686d70b661ac2008c0230032007c00883c10341024e17982f505ee28541d18a1e800f1cb400381490dc2008c00c801f0022024c1f781a081270fbc35683cb0eed001e179872d075e15c417a82f7076205c41b6816b0ad60f7c0a782cd01de1b84356810900e602c404986eb0dca1ac40bc800681271cb417982f7076201cc058814f059a03bc37086ad021205dc049800705e60bdc1d8816b05ea0ebc2b583df0d5a0f2c3c8400785e20bd418d8483000d024e17983af0ae20bd417b83b102e20db435683cb0f01001e089840505ce001c32886550c6e184c2e58c57011e1adc36686b90375001e089819b0cc20f4c2ad80b719620d7c3238093012e001a058c11d05e60ebc2b882f505ee0ec40b8836d02d615ac1ef814f059a13ec37086ad01621bb436886f30dd61b94390858307fe0c6c37a852b1936184433584a90dae1c5c0c4826305bd02c60f280b105e60ebc2b882f505ee0ec40b8836d02d615ac1ef86e10d5a04243cb870f0f221e040c183ff07aa0c6c3cd86590cc618cc326861318ae04543a287610e2e0a34157815682931ab40a483c707961e5a0a4c6e10d5a1bb41e286f2823b1b8435682db07e61c3a04cc0e9047101ce039809904ca047438283f319f60fcc3c283ff0f1a10ec214843705e210c417b85cd0e9605241cf814501c61b9c0c087250b2e0b920a4c5cd0e960fac3c684db074a05240fa8724874b0e6c26d85cd0e960fac3c1818b092e319439287570546108208ec265023a0e9424f83fd07fe1dea24fc70107f61c421d2c26500e60f5c08e85410a62127c38583a507761c3a24fc07304ca0f5c08e85410a6214f408283fd01c616ec609877709ea127c3a445418046006400f80110a820ff43b783bd03411506371870a8a6314c438583bb0e1e125c61387248a63062c1fe83eb01c61dbc3b68c1302a615f429584db023615043ae8c7b0d310476039826507ae1be42dd8155077a04742dc86f2823b14c40398265023a1be42e6849f0db21d3c071818b092e054c392811b05321d1a24fc5cd0876008c24f81ff03ea1c9415186f501c6062c632449f8e32127c114839b0da9173607584f5182516ee1e183bb0dda16e6071859f8316054c2bbc16b021d14c613283ff0df112b60478c2287d30bcc17a82f707d10f5e1f783f307e20f5c1e086d087d32e641d18b9087af1c44380811d074a0efc38743a585e20bdc24b872505461bf427a88b284cb09941df83d6823b04741d2833b07d10f5e04c872c84cb026403982f507ae09941f783f107c21da43c68783095a14c43be831b140a01d436145318d1a0dcc3a086c30b661e1a256c2a50a61127e2dd82270e31099624f83d700e60fc429883c104c9127e1eb809900e6008c00c801f002204741d283e906760fbc1f883e10eee1dec3b684ad09b60e6c27a8749093e032c0d0849703221c9463287550843096c210449f85e60bdc24f44ad87c20fc41f784ad0a632ffc39244ad824a237224fca5d0746298223acb8107462de21f4c2f105e60bdc5b383a316c90f5e0aa809907721cb21d2c2f305ee280c1d18a0684cb0a94150879b0dea1d3c128c4f501d209020dcc40502c21734335864f0749055621d8429086e10c4399411d85e6) (ReplayFast.packedGroup 6 0x1bdc38f811104961faa00bc0b5011a23da007c00f002e067c04881e10212149400e816104d21bc460a8758803b090c12f801c821309ac12e826702c9024600781e1001e024c1b9873100fe0a4c5198722804308b451e400f801e008421e842b087210cc39d4021802e149200ec75904b61d8a007c00f04be09ac0cf871b182a1b4a007c017012610f40cf842b087210cc0ad802109ba137c048822d0292003c084849b06de0f14399400f80fe007400788388123008403f819f003a003c54782190292024441c89d48123008426f84dd00fe10ac21c80911556153c24c4091833e2a3c10c81491506005c0ad809306b602440908aa50cde190c2f08ca503ce209c1b18aa2824311cc247833f07322a82084c2171616279c02b8c311a41008600b86b5016a07340cf8b0d155a085452c81e3040a067c010800f021203b460a807f05261cd438d86f70b02079c0bc871f02423314156873c8213144c0cf8109038e305436983c30e55056e0cf819d15da2a2410b8af6821301fc15b82ab02b5005e00b81e101260dcc0fa4017840a02d40e6807f087a10ac00b84f902120814215843d002e13e41f881a10f320f143ca41a183421b2c1e286c8834302d4253843d085610e4219808d03420aec39d41a1830e05e4384401789de005c39881a109b602d40e681e30b2e091c1dc878b049b14242934247848e0ff437b42478cb6170c09041a186fa005e0498017003a10e421981a103220dbc1f0839107360cd41c0810f061a05c41ed836c834310e403f854b09b601fc1498021002e007421c800f073615341f983ef07c20e5c6858335048e1aec3b886ff03421de43b58179019615ec6624247833e17244fc820904422904522833b1385042615b81e28127042435a8093016a03be046869281271cc404983f30ded024e35a82470212024c394873d0af6102438f852d022205e405a808d094e0b3c0cf84ad0c06173c2b087eb01de0934129871a848f024c38f87310222091c03a83f50e4d091e0bc80b5011a01fc14985c4812702d40848247096601fc0e680930e79091e08480b50d6a16cc39383ef0e61048638f81210e5d042608481e10e69042608481f58e6201fc149824682b71cf40ad871a82131cd41f883f303c2042403f82c102420dd4163410987e6078403f82c1024202d404682cf0e5e1bdc39e87290e461014295811302f21a5c254857f02121824077866709f607d412c871a85bf0c4450c42db83c20b12163c0b50d761acc35f86cf0bfe1b12025c04d00950afe03a80e684df09a413740d19566086454840058226302462586948003000400280d082ff05fc15dc5b7097902b62328d26800f001c056429d800e34f214dc00718b9040600381008517001c68b40df800e037a06dc00701b50a260038bce813f001c04f427d800e12aa13cc0070d4903de00380f6804b001c0124275800e10fa0b0c19f02c21d4212bc3710e4d093e284859d046e148a124c2b50e79084e15282be839f0a4c10941bb889233c205fc0c3017d06d622488d4812b03f404a409b8a0a13aa04cc007039a02d404d407f80fe0ffc04c407f80fe0fc404c41658ec60b243a84161982a1b7203fc73100fe067c0ce809905160a6c0dd87230b2209d436983c90e6d01fe39884030dee05f40cf819d01320a2c38f8111049e02d4167807f150a2a440e881cf02c21cd42c3824b0e3605940da4161833e067404c828b0e3e2a4413c80b5150a073c0e882490e360a2420180b5059e067c2c58bb70c2218240b082570ccd092605a81cf03a2100c167829c848f309c39141b5833e100c05a82cf0e462edc308816101de094a03fc7310dee05f40cf819d01320a2c38f8111049e02d40da801d001e1ad403f82470966092413e89e900ea1c9c24a8bd9162109f605a81d10d6a023420182cf04f209f438d829d8496162c144c1e10e4509f620180b5059e067c0e3872b03c21c8c2c58bb70592182414e8736849312cc007801d00fe1ad437b809913ca01d4393849517b22b9a123c0b50d6a0234398840302fa067c0ce809905161c7c08881b50a7a073439a81e30b0e0594044871b0492091c25d8ad9089e079c619424782ca1c6c04c8587016a129c0468403033e0674145871f059e092c13e8247160109f620185a90cb22fda124c0b5011a0b3c0cf89e513d2092462d424f849e02d40f086b50e621cd40e985eb0cbe2fda127c731033e067404c828b049e1c8a13dc0b5039a078a127c1bb184d07d63048beb0c220b3c04681850b56093c0b040eb84f60aec13e40998132067c391873d03ea03ac37b86970c22182c2e3868905121c5411c823b0192136c15f872f0242306438f428981321c8c39e81f501d61bdc34b860b0d12067c5d182db09b6179c15f871b0e5e0b1c090871e81d70a2438f80990e7a07d4391819f01d61c5416d82c70bce1c6a075c19f01d50b1e12d82c68513067c0ce889883eb1c8c0cf819d03ea0a94144811b0ded0b6e21e819f0856081467a42c9833e179a0fac1f50e45095e27d8256853b13fc333415b82b61c5204cc09902ca1c6a04cc29d04ea02645ff87370da60f24398429d8e2a10f40cf8021085606740078ba309f2165c24b88e505ca03b40b18289053a343c12e86d282b71cdc0ad871e82cb067c12a82530aca059417242bb836a1182157c18f1149)))) (q (q (q (ReplayFast.packedGroup 6 0x8a641987c9079220ba10fc22909b2087c2058a2e843f087c10e8a36845310441148aad045628b22c7c1870f411366110821b0446299a0a1c191018100161bf8004818b031426c4139828604e41254583805615d2232c465127505ae046816a81bb050406e457f808635021b3c0c104ed0b261ee8366828b0b2448d413b828a04ec0ba457588be2f1a2b5c51512f115861678d3e8a730d3c1be445986760cfc5ce426b8a7209741358842815b20546228852802b02b4009801508b10eee3d980750ffd027e1dd855b078a027a2adc3c510b1155642a887f04c620fa163c867078a218a03ec065058d01ee03e807b01ed154e23a81991881066e0cd80e08a9732f43f1430f861e149a1b3c36702e914ee29d879c8a8f1f444288261107515160ef81988a831aa43f380aa8a7733dc3d642758a0e09d2241c05d090514e63e587db04be1f2229bc7ad0f6e09b43ce45358fea01d43d640dd81ba04dc02580248a67169c0e4c5090391020613d80808a632a4c1068abe87572c0c550821716910e2e62a81a483fb0e2c1d581fc84e30fcc0424247848e2ffa08ac271022a06a2123c4c1048d0136026836c8a43081416242758ad6141413a451788e62f62288c2e3050e092213ec27d058513ae258868301463492183ccbd060e23fc233825883b712c40ed425584aa013412941db8146076a274c3450105138e0a88c0488f70d4c04244598246012a1a5c34b0939106e274841b09c510462088a9e8403030410040ad815a0c320e7c0c104f103460e780d0815b14ec056443d844e201a217c423085d030606084ea835716540d5430b8b920884185443994aa2aa410a8b0886170c2c21e833d067e29aa0fec439065d030e67e84d30186030422c81fc887311ec21c40c5817a0312281c503168a0c445a74503862a0c5c59f44af806612ba1dac3b5039113fe1b18cd9128d136626c88b888ff090423f823c895300b425444af805600bc4e4425782e6095a194c4af065107e607e81f889f3101c63744d78af2135a114c2270452296213ac00f04e902fe11e80bf048111860bb84608203338c08044eb818605d213ec01b023e22aa06cc0d9021d09d613e827489bf330c3ed87f310b1135641a84eb105112ee42785be85470a8c669885a8777135442a42a590ce218c1dd885e839312ec26f87d6813f200c15288868137026c2778c990ad6141c04f81c889d70a943f744e78a66072226fc4bb078221c226acbe111010a8e15182a1100912ee1dc83c70fa90a3614682c4895b1d9468e8c8c88a702b422944ab88020e3c62044a98062270222cc2d302e908c60a582c50462116205cc0f7004a02e408744818902071224fc45b05fd126e59d89f3067e2cd224ac0fb0a2107262c7855080d301a40e443ad875a0922242c01b038509d624282748907018c1b6447f83e60b02143c481050d095e060825688eb14e45f9446181963442143c2870389116614882c085730ae424a808482a7165c0a9445380960c3210ccaad151e0864516435f95560d7c52b44518a2e33b216fc2df141a0c5450942df862e0b7a21fc43f156a0c5455d443f862e0c44561443d94de29e2185c9c9139e0ce44e54285815a0c2a05ac1cd016a0b5c0de828501ee05d221dc435040510e623f8248886f0e5c292435f842a2c2a026c04d06bd10ce18b8b34885710ac28d851916ed10c62188b69062a2d92218c311062e2db2215cb3d0a2a2ce2214c35117a104fe0a3813f02e910861108cb688232cf41168a4c881f11641a58cc68817089455943e984f6020a1efc29b02e90f5e05e802487ab13d445b43d381ee2f0a1e1c9b9104a20a41318832876f1eb43d482630f6d0ec61628c1f04790ebe2298bc680ef00ac1db802b00ed0ea62388bd8874f01ac033826684af095c0ff43a590ee0ee444043618a4614140ff435f875a319a17bc03b0216043413d82f7010204dc125433585aa03e40ba40e5813a0dea04cc0d901ca0262068c5a501a228ba194c3290a6a34e41b642f7801e09ec01d80df01010bd60c8859c85e70aa45ff42f188aa3252173c09903b50b264bd821712ad0b1e034817482a7142c2904109831a046c15581528097042402540ad821202b20f5c10903d509de0848276856f0424374427b821233e2133c1091779095e08484d4849704245e040b9821202e2124c1090ae905d60848174848f153c0e341f5821204dc4c841f1805600a451641e786a222220e3c34f09390426084840b08220d241bb41098212222a0d0c4630cc9067626781f08303044c29b416586aa1032084c3170211058601a8bab07fa25520adc00918e50526059822d196d048622a822111dd03b601b80ec82130c5420784110c5e260a050c453042e139a049c5df03d902460048d02803b027405080da801f003c35a401786e2078a007c00f0e2a01fc04882b90dee003c00b8091003a060438f811100fe0ad405a8093039a078c03f8293087a10ac21c843306e61ccc2c5808904ad024600b873c803b01fc38a82490e45005e04980170d6a00741b981e103e9007639a800f00fe007437b827b05661c5200ec0b50b661c9a00bc09306e20dbc35a8017030e1cc200bc7350af602d4253808d001e01fc14982cf087a10ac21c84330e2a1ccc1e284030e760b2438d80170bd6181430881d303aa30ac39182b30552) (ReplayFast.packedGroup 6 0x56e16982d51706079c53b810515923014092815116e210f4113815a85af12fc1be42d5866e268c09f42d385a60e6453b42d39a0204941cb838f02a22e7c5cb8b710a7e124456442d1871e2e5a164c5db0cea1774017822d098e14a427242b9804e0bda148c0391999035e07a80d6809b15c4026423b85f212a204ec09d065506260c4858e839f0b5c0e740dd80760372118c343059105be16885108247038c2ce40cd8566048a04dc4570931024611e86191991020e14880818106244453f809113a20d341be83790572003c1a6803900920334666836b01f60644320829b0101024651b8a7f0892103c5408d210baa1764336867102de0ae2041c0910092020a048c23b010729d4118840f150200e40488a370966077c25f808313a22f6423984711476066453d4083869a020c0428483013508ee16989d1006a227411d8a71069a0334042818b0b390b4e51b84b3012208ec53880c7081e29ec1d48a8081230244148c23b14e1024619b8a7f11362a0404889d1067a29ec06382b881230cdc0488337198e108c01c8a7f113a0a4449d82b9862a29d2148c33712220a3607d814684770c5c53f423194e20c4c53f41fb9a6e18c20e8c0351a6105be0638a7b069206b20b2c209001104fe44e8c61008a011c09f414580ea0eda043c06309d1009e67082d305aa01c40a28027017a021c18d81fa804f05141cd8ca905a60b54013841f07ae23b2013cca3073615bc0b782d1004e08ea0a2c4e300e205146738087084e05920a2c39b047615a42b9839b0a3e15bc16982d103a215440a288330b7e15ac4bd414585a60b44427814483a3328c0b782d102960a320b8c951136904be5a1839116910426028818b01c6043c6328525181e05c409781090b4e141c00780f70383070414e410980a2038c0c5810f18ca14946078171025e06f42cf8109016a078a0dec00f006a01ec4aa412f823631dc097406580ca0292097c0c30521034610f883280b705c401a83e880af059c0b8810e804f0ae411840158036002c0de82e680132a7400485dd0c3a005458e8027002a2c7402b8b2506262cc202bc0090baa19b402d89f1153a1764338812f1666113c0d68b2b00ae244c1b18af106f212cc5e4405b806a005458e8a9d025e2ccc22780090bb219c42ea866d12aa2bc46988b2b0672211c66a8cda802b2a740978b33089e00242eb85a10baa190c56e819512ca25841a589f1069a00f4598845f05fa2c940638b2b05da11c43328399149600bc4aa8af10cfa2fb4297801503a212cc23682dd0af213f466f8669136213440688320802b0bf459280c7165600242ea8643069627c41a6803d12aa2bc45f6827300b604bc5998471081a19b44b1837d06f20d6c1b48325079e0fcc1f88419082e300404083ad00290d2e54e812f1666113c00485d90ce217543368349035a2cc459580c70d1504be2078b1d062e2cc2013c33705e100265988a9d0892258c0f6812f068e24cc61b8b1d040a009c4f88a4b069a0bdc004805286370d5c45441f58a9e0d2a0adcbaf019d00260ad8045001207d40a0824a822f34845ec85d7083a33a206bc0d7022d0b76227838a854300ac49e8932809b05c402641c78982071a13ec4c10a7109be41987c91062203c2f487a684d300dc08741238552048a131c3890a36146456a42518542022a09ac4eb03c502c626a842a81370fcc1bb408b84a2200c04d880101621fd42e587c30f3e09a43f780e904de022c13187f118ca06442e4408b8b1206146848c290c1a1844046808b0d2216d4053813514aa1574251802915c62aa41d7851c84df0944401809b08d62002134c251100602c43fa809b10021e7c235818504d2342430885b5014e183434885891852022c046826f0aba128c5718aa907f21472128c25101621fd42e587c311c21fbc12d896f0fe109463cf80b10fea026c40085891852022c0c28d090c2216d430a80a711c2149427783d509aa2ce456f8a9f08d2160a04dc79f01621fd40c2827d0ffe162c12885eb0942183c16e829301361724401425181621fd413e87ff184e02c42e587c30526135412883c5100509f62e587c30f3e02c43fa818507e20dd41b988050fee1fe41f0808f0d521ff42d7852b063618cc32683d106ba0dfc18083030dbe1fea058c27d01621ffa13ec5cb0f861e7c0c385cf1006125c0c786f7051207840ee88010fda17342d78beb03a606cc4b78525181e238427784ed04f9173e2e480b183c220041f883e107de2ffc40287fd0fee077414980b10fd9172e2e785ca8bd71e7c0ef85cc8b9f173c1e087fa8bd30234253817e8b9f0f2c12688028b9b1fa43f645cb878e1ffa2e4c3c50ffd17161e387dc895312bc25443f980560eba135c20504d5029602280a487eb11ec1a98c9107f20df20e3c1c70a710bfe1fa8378838f0fc40e340cd819a0bfa2e1ccd710ad159e2b3882e81b303d406c432380b20c8a2e0cc9f048116ee13188528b6f089c65b44d58546135222cc459067a2e0a2d5c393180d10ee13f843b198116962c88ad308962b522c8c449088a110c56b4147810a051c1f445598982071a27ccb49042e2c0a26cc0a902ba04c204cc16702e2026408741f582de07d21ebcc25043d09362ca824c833f067c1eb40eb8ab203aa208c1790b8907d60b181f488170b3427c409b80fe026a115c00b114d)) (q (ReplayFast.packedGroup 6 0x2840a4815101020e3c4734081814205240e888cf010210145d986470bbe195c469414982a20e3c0a8834d029226b418a8cc71336009e2118027127505260e88151069a02041c1863f0c96331c6828441020a08fc4878149126108fe20384030a2a0f320e8c39902a30544602823e8377018c030836682a302040e381bb132a08fc0a889770a7e0fcc202840310f20fb444041bb847e06ec68281d1062e269415c890f038e00c40e289b6847f02840fec1fd11bd07160e2862918c507f618b88ea837702840e38081066e0d441a188f111be238c0e2862d0cda168c30b8bbb119e0e0c60540a1810206ec050802d067e0bec0fe8317135907f605080810376112c19f831d03fa08fc1c98908847f0d0c1b4836307260c4448341fd810206ec050802d08960cfc5e5861f0bbe195c18e8929080a0d0c1ec8860814307f41c780a083fb02841c5808103fa26841c186470bbe0e644848657125107f605081bb010207f4063823f0706191c2ef8399063e348447c431f8706191c2ef865712460c54498423f93360e244a241fd8c4e188c2ef85a307060e1432b8399121502861c589870376020448f83ad066e0ebc4c5823f07b2253c1d985d50c86329413980a112b63324343891506c60ddc20b81fc8143020448f81bb0716261c1d683af13160ecc2ed867507b2101420180a109120c7c46283f3101a01d43e0431f87b20c7a1d9c657072624121d7c3831a6e191a1d6c3ad13160e0c32385df17aa088c4b643ad86860da41b1835d13010e2e04081bb0812049c316838b0b460e0c4c583a7067a10141d683e110c10eb620284070806230445f43a7880a100c1f383ef10f10e2e20481270c5a168c1c186310bbe34841c243898812101c63441bb838e0e244ca8081136e24d40dd85d50c7a0e2a0ddc02b038e02040dd897087170e0c1c789ae8713071c18b89b6870b0e3c4964369881210142038d3511750d9e4a78d33130d0d7618a898e86730c5c4d2431f88121014201886b06e621e218ec33b11920c7a182c5951a510a1626083f481a70ddc06984170509020604089bf081e266418b89bc83f7101420188788103020449c41eb868a13fa0e2c3391a5902064de8081062e2662040c08111ea00ac22789bd038a26a4063899f129611742048407008606943128304838b020447a8093881207ec0934081812626641a68889010207144d8897c838b00bc22782270352175431e8385071e26ca049c0931352021e01a808681271024202847106720c74049863082df07140b781eb085a10d407c849486af269c418435594d20c54536434b801e014402782068657003c1b58049040d09a61bf8d1a843303ec0c58269040d085e2bd8c3a804308640108083042a0022010c217004100f6045817b02f21eb2013c0270079072601381c8864b009c1d34139804e04e203ec02700f9016e013805a828f009c0a340dd804e037209dc02702750c8601383668463009c11841fd804e07f2100c0270401030601380c08637009c22940b9804e02e2142c0270509012e013804a83d7009c0f54277804e09da15bc027056d09ee013827a85fb009c3204267804e099a125c02704950926013824882eb009c0ba42f9841208845248a410626290a17bc22301050ba61b7837519250af608482bc85bb11242ba42d1804e01f405c4207804e062c1ef4173804e014405c416983220a220a1c5091901045e5318173022e0c5452e41178286296c6638423052224ec0b4811709660bd41be4169804e050c52d80c714be331c211893b02d2299419e8206822f009c0a18a5b198e116c0418423127614540b48a65145e113c08b8207807a271a0b9c1430692296a0b8c3c710f905a62078a5b02870c5c53140558436081c10e8a2a8083009c0a18cd0804f009c1cc8cab004e05cc0b48573071e0ecc08787e28067013c0288024804f31240208317008226d40b8844d125e00cc0d285d90ce2009c24684b319c1009e4da804109720cfc0138054851b115401981a50bba1874174423f87b208fa0d0c2eb034105be23e816e839306640f5848108fa0134124415b839212b209fc3551361033e4ef80cf07322732067c3971452195c067838f1445033e22782c88007056c19c833d051a113c0018a1307320e3c1cb89cd14460b4c514400382b60ce4001828d019e2e3409f839b14da08845a2413f866e056c19c828d0006033c5c6844f027e0ae45368b45005e06a42ee85bd11960b4209fc041027d0b461c88b84819f056c19c8003051a0cdc1688471180a29b4116802f024a05441ff8b69179a14fc2ee85db0bb216f433a867107e6033c20d848b07922fba168c3371111000e146844f00060cdc1cb89bb11120e3c09f808117420414059842116c1000e146833700060e3c16a822d13560b7409f85dd020a0b4216ec02f179a26c45b942d5889e0b4a001c33707322434001840d084600f449d4003866e0a342278399032a056c23882ed14e60e3c53e84c70746000c2ea866508c628e2001c4c71362298c5e680030d390b462de8d2f019d0a360ad83391576056c19e833713be0e3c1cc8397146a2b544978acd198e02cc2638423007a24ec56183a3070e18f4342893713622ac201ec13f007a0a320adc15b1442121c22c839914ee056c510848708b22b2422782d1072e2e7c169c2c90cad) (ReplayFast.packedGroup 6 0x682014c23b0051059e03a84d882af031c27c405b82ce016a073c595061d037e0f98252810708341128a2a8013020c004820b0041033e0c9859b17fe0a4c0f081dd019e037c15482b501ce022c3d7883b10d2219440b884902f20b342bd84a7011a0444296840b10be093c0e1886681cf07bc3dc87b50f4a1eac244857b094e0d642a140df819e07740f08bff05260fc424e80df03de074c06a80e70f721ed43d284890af6129c1ac815683a72d7c3dc84890f69039e0f083f1093a08941118ad301be033c19f8abb073228d206fc3f11056039c06f81d316c220ec12f886683a7037c41583f1001e10bc1cb8169073603fc00982f5061a10e40d9c2f9087d037e1f88bff058607740f0859b0a4e149427d80ff0f5e20ec4348865102e0b342bd84a717ca037c33b852b17d621840d981d281cf136c292886909ba219a06ac1ef0f4d033e5ff808501ce033c1f881e113fa1274513835701aa27bc07f85251452146443340ff8bc607c206ac20913bd033e0428bff01ce07740f0800f0326166c14182ad093a289c00180cf03320f840b480d5120201ac0ba825701fe0cbc1b182de850702145ff80e707e20b0a073c1dd03c20a4c15482b5093a289c0738003019e08fc16f40e7811621a4141857b0f5e205c07384a7185d0a0e458888f0f7e04440468410836706cc23a42178912085a131cc150a1a228212dc7dd0796221a040c10b0101092611d84370051091626a82c5045900a625789d7005228c2080c50b020108de2608378846b0e5c068422d8692331c22d839901a1036e02780da81a30904215852501a108ae08b8d0f0442082c54841ff97fe125c0ff8057031e058c17e8cce83ff063c17285650b5607fa05cc04f0171081e1bd837d064e0db20ffcbff092e333a0fecccf01d2167206dc32501b507d607c894883e3063c0dd8057018507be03a808a835b06240a7880a82cb31c441040c181822f6c0ff8151084e331a09fc24905060ada063c22302c902c610f8241016220ca038c08d0156308462b402780e2031c4ea838f081e031c5558039069a2554544847315522a0c22f8197193a04fc2d281eb154e009c17780b3098e2a8c2e8864507460e1a063c07103d60d241cb838f198e04fc32b8441059227ec01381ac80e30e3c038840f03d607d419b8cc708b604fc0f78aa903e2031c18a8aa283df103c19b8cc703fa081c06381ee840f103c5aa82d516a507f6220807106320cf40f882d316b507d61cb81f483f7113c15041f5869207d409f81eb0a4a07ec5ac851510cd07ee2928cc708960bbc26382d51552098c541877508be0c5455180c717ae2a941ad84710bde049a0fac40f03d62d6c5af8397027e11141698aaa83e32aac552833d13a907be19b8cc7071e11040d68aa3062a2aa20d6c02f045a06a41648b4d062a2d6209fc34903d62ab45b08449081e2d8c1c78b5d016606b45008d05020a16dc09f8b3c835b2ab45b084491a4217542ec866d0ce207c40d681ee83e30c545b041ef96ae031c5a841eb83e2293c0f78a57098207d40f58397010507be0f88a4f069207bc4e28397010626c40f541ef83e2293c1a481ee83e30c5c52a4027869a009c66341ef94aa28b40f88443068e17542ec866d0ce206b452980c7062a29420f5c4db043e090426d8a550a4a32b20ecc2bd0589074643787d304da214a0e2c25b0f95070e28080de82c7058c2bb413d806e25cc466813d00ba099a0ddc18f18c906d61ff8c0482bf17144404159888e169a0a8c349073d002e0058013064a014a0a6c3b7187214da0a0c22105ed04de09b82b700360504060414980c2320a00bc1db002d051e2b88c388283075c0e1413783b211f200fc01f0ac1037e00f88ac81bb007c16540a1803e16a2049c01f0ccd02060238c7e80ff03e401a814680bf03e4103404b876a12b201dc85104b620ea018c00f098a00d4025401f80be024c00f806303d5007e049801f007600c418b89a5038a0a144db405f82b200ec18b899c807705640498081007633744c0404b81ee344c1f9832b06ed00ee0508093001e131401a801f0192247c4b6898f036a175433681bb02920f4c689401f812602040af801f19ba241200fc093003e05041d38084803f057c0e88093003e003c01d805f026e012c06f405f82be007c049803b074e30fa01dc0930102017402f83350bc60e541cb81bb13160ae44ad401f812600ec0a6809300c2018c040839504560e741028235046e262c4c3894f12b6007c4bb403b810201fc1ce8081072a00ec4c58205046a256c4b680b7099e054432385f303de09144a0403b812600ec0408395114611444c5895b0572052203fc1d10126052c03f80dc83a305640fe808082bf074418b890e82b30c44050835c8293024c19b8353068a265469689868127052418880928293024c0a48317047e26720a4c1fb07c20524049831d063e07ec049855f081210140ac815f0aae22f41b988c30f7a0c5c608431f87de07ee202840310f20f9c0fd840310c507ee0fd814908060eea18ec33b06710bee1dd886283f70fac0fd42b98c560542049c0a10102024c4ca834f0a92127404984c11329024e0a4891f012634842ea8621047e26041c48940847f0d0c069c3630092034a049c91f0126261a0fec39d130107461cd808082a3133c05b8cfe829307f4050c3970103))) (q (q (ReplayFast.packedGroup 6 0xc03180310861026e0908b6901ae2dd426080e701a6282419d8b7108ee026c06840e782422da406b80e7022d048606b8234823b045c1168b6901cf048455840d7967208b45b480e7066e222419b822d16d2282406b833b09822dc408a823708ee020411840e795622464111839b16ed035e5048ab116ea0a341cc8b6881a72dd42608337175211ea038c00b00b607840ac807102aa02a60ef808b015a02a41e2886681530f143db88591042162c04680a8815b1ecc2aa8855103a05ac43f407182aa056418081e100b6002c1b88071007a077c056819d10aa02fe2c2887e815b02b42a080bb878a1eda056c5af094218cc3078bdf015901c61b8894708ce05640f0805b001600f404580c1029a155404780ab078a128442c865d0195016e00580bb06e2016c03281e10316038c05f801918ca0f0a02dc3fd00ca038c013850300ca013c071800f00a2016c00583770032009c14d818b09820dac11f89f900e1016e0328019009e002c02d8cce817f23840058065031607f205dc3fd06ed02e61a4843e8167063c0b740a584fe04da038c2fd0549019600580650959019e1fe8bd080330194005859305ae0ddc00785a70a4a068428584470032015c1b680670212062c190839101ae0a74196803280cf019c1ec859303421494007806706520a72033c18308010196299800b80160e641ba800b198e01945fa845b084e078429283f308320fc41258139017e0912032c375001609c40ef83f3198e116c212837303c2003c1f083f102d20e64197824502c6015c23f807100dd002e03281df00160dd413880e706e60784033407182860902032c37504e2039c0f08599106e149c22383f300e216642938447087e0dd413882df06e6077c00580a5106e0fcc28281a10a4a039c0f0800f00a20644032804f00d60b4400d81c10216080c17c802109e21d4a052c1e106e60dd407382710982166403385270a4a13cc13a40678982019c091851b062a20844378859023a1eda033cd4310ce0c1c48a83bf10bd002e1ba827109820e840ef8373096602ec06980670a261494052800b04920e4416f843f126617542eb85a1017205cc5bd8aeb170a2be453682eb016502e626084b3062e0c445ca8afb067e145a052c83706ea034c1b9827101ce078400780a5066201ac1f280718a760b7c0f7854680cf0dd40698373063209c40ef80e703c2003c16f8067014a0cc41f2803d00d605940e880710a6d01ae02881910171019e033806b12a606441f98335011605146a140e786ea0dcc0f082710a06012407380d3098227e442e88510f5e06e4433419d90aa1ecc132886c830308cc446417b86de09c20b9c46d08ba117c574405b801e021444e805b04310156115805503d6089c1088a8e816702cc2bf417184a220ba0b3c0e500dd050e11e8619090a10ea09cc3f107e611fc16280b082671f441e588668247000c62940b7816e067208ac41906f9044e027810b021a00dc0f1810705fe0dea083c00f01460b440ed40ff97fe2ee207ac2b109cd03ce2c687e0819f0d141b640cb82f6194a060c83d0b7621ba041c3b10481013641983c5105d007e0f08bff048e166c1f980570376063c16c81dd019e007c17982ad009a0e5c01380c10012164401080ca809b2ffc16c818f0376166c12381e103ba0fcc067801f05e60f84026823f0106140a026c18f02c6043c02b82fd01ea0fcc2cd824703c2003c16c81bb17fe0774067801f05e60ab4028828b050e10ec18d80ed009a06cc1af40ed80420b7a00fc37902c6092c007805702e60fcc08780f5039201bc11f836504ee0fc408282c3040a08f41cb8503087e00a41d0811508d6007a026c1e10b36063c08781bb06f201342938107019e11ac00240cb820a0b64065835713c2273c28d802f0229032e06589c1041608944e981f113c5032e0dd81410442082407f89c281070fcc0c7810f180a166c0dd8901047e095c16f843f05f20082011ccd118fe04e40764005803e1f6400283c110e5007e00f8883000a0efc439401f8f6a032c1f9808b02f20fc4442800510e625bc1f083ef108221ec04180f30226008c00f885703ba207a065c87d000a0ee443940058f6a032c43e83f301160fc41f0888510f6001442b802307de020a002c0cb10fa0f8443d80050fb20fc444283f3011603ec0818883178a1ed40bc80c901d23444418410381f60e041c98bc48197032c1fd841306f9032e08180cb10ae170c61340cb800a1f6404588850afa1ed407d8bc5019203a40b3883110ca0a9c0c080ca820700143ec80d58316048a002c00502e1032e1f3887a800b0fcc045817701aa221406588570b86001442082610d3621f410b86970c161a2430886070b8e008c1098c4d0d56346c09984db067a0dfc064815110c9001606a88850116032c42b86970c22181c08180051106050c11d400581aa221404580cb10ae0f24136887d07c22ed4002887a842f0f8443d40cb8116085c41880cb01aa22140b88cbd108209740f583e110f60e6c2308305110508ee5da826910f5085e1e588830a1213d42cb852281ab0fc446385091931020e0f78864804303544154009804200241118082820f041c43341f383e61f42106c17900ea085a0fdc26304b107ce43287af102e17a443341d3867a07ea04dc5490135070e2278bc88343141c2934197832e) (ReplayFast.packedGroup 6 0x1ac02683f109aa0b140188021010a282a035c3f3009b159c0358829105e013408183b9105901ae417806b0f9208a434d8c7918b20ef4416406b8f4e0b6441789210d36017c149880f00d6004414a83c3187215c400a81f9006501ae16c806b0b720ff403f83c280d703cc08484bb184d01a619b8018805f0094006802e80cb054c13b400d8a4a13d40c9859b0a4a06840d58bff09c609341cb82e907e60e6c49d800d19fa03b400dc1b30a050036006801b19a2032400e810e80c71fac03981e51a19017e0e680248017002c031405d8016059a02dc00b0229016600581128087002c0f940058016001201fc00b023900c60058356805f002c137402d801604d2015c00b01c9009600581e28047002c1bd401980160df2009c0b50581004614980228017004c0ef81e10032002c02d806500e201ac045801110a620540128854802300ac2a085af094218cc32e860f0d2e00440c1829907490046065886d103a02b40088cbd10e100ae3d983b90f620a6405d40258f5a061c35485af0c660c54622401383c20dcc012801310b621540c1855a8027004c02d808a8027004c012837303be0784092814f0056162c61384150526094414b865d094200b403a892701ce208c018880e805b1ee43d387ab09ee03d2015c3730f6600941b9888106e6060c05f81e106e604940158293109605c427b812080570dc41b9812505f607840a785e4804b0094009c371002500961b8837303c200ac032805b00e2021401282de8057016c015853d03c20b14160802d06e20dcc0ef84bf08020e3c04e855300ca07dc019402d86e20dcc1b184aa8057078402d853d072e0e64058402581160bec62185348033009400c806500e202e2012c025098200ac5c5806500e20c445ca4025804a006419b84b308e2250c2598019066e009401780030752113c016822104462f4c33985df03da00fc51489cd073a284a01fc221003200fc1a68a6c807f08140a581b505b500b62278bd3005a19ca017c471089e2f4c4a18673043600b62ef81ed000d009600c84c1004a2e741a0802509822e2c00c83370395009600c8337096600940168345005e070c239867317b2177c0f68a12805f151400c833703962be2012c01906a20d245108025170500b61a0801880570d2400c402580320cdc26084b3004a072c5694025805a0a342e98ac8804703cc26a40198016078400c805b015232f46674013801600641634007804e2a845a28129038e2d1c0038023168200944fa814d15c2079c0f58013005e30dc0e685d5180a2f1c32180430cfa2cfc57984c503ae048c1a54013968a053423882ed025206540f58c370baa190c33284c3180a016c0f18429031a00d4009801b00ba01845798bed04e6080c1008cbd00be0e3415980fe804b008c01381c7174a2d1c5a08471000e2a840948b451266074c5ec807715c217540bc845f0bc219b4093822f0d52009462381ae8047001c013802315e6071c5a38473010e27d45508129168a08fc59f845d004b0bac015893315c2175402181970c8617846a081b109861f9405782430255008e0138aa1010e27d40158129168a066457081cd08be2f1c0218024800f009c0e38b4715422c0c02c808713ea001c01b81eb042a2f542ea85e100462bcc0cc8ae1039a06bc012c23f167d008e550808713ea071c5a38b03000e00dc0f5821517aa17540948b45032a11cc570845f00d204ba003c08713ea2c0c0e38b47154204a45a280790baa008c0a680690bc20654003802515e611cc0974025810e27d4015819900da2b840e68bc7035e00fc59f802506c633440ef806280d317b417784cf016e22bc139889715e5001e2f6808713ea065400381cd03322bcc239812f05de235a003c02b036e2bcc44b806d15c209cc5e380b7007e001c5a14023810e27d403c85d5168a053458181c7168e2a840948195040a083c10a83ab166a07ac1ca8b4305de133c33288af08de2bcc249806904ce008a03cc1c702b22d1a02cc02716062a840948b4100b227d40b08af300f2069401781eb03460814107813d166901e601389f50baa30140138b45038e2d1c02d8005096a12dc0a6847105da2a84094819512d2190c3328bed0cfa227c26684cb03d2073459a809303c616bc15980a70f4d016601381c7168e2d0423882ed16062a840948b45032a25a40158ba500b205642ea85dd0bb219b42d68671024e050c03c81a717a6123c047852b02f202ac25b84b5045e16bc049845d099619920accd21154104be11f8b3f05d6117433284c9025d053622f8ae082930de40058376828b081467e40278732009a0a1c33d064504e61ee8231066605d2085c179057500760858267001600741bc410b809e050c0058379021600dc0c88138828705b45ff800f01d20fc408c4139820e078a09bc93b08ce149a079c4ef038e03ca098c03718e9048e0de814881eb130407a41218982139a058c52501610476072820681ef05f40bc87b280d7053c0c4806b0359039e098815d0c69036e1168aae812302445ed406b830a1e8a007c00f00d500ce007803281af003c06d405f801e017a03dc00f00f50076007801c800f003c00340d3801e0a2a068c00f0511032600780f6804b003c012409b86aa0c4418b8a7280c70c2417a837a806303245ee40039672035c08e812116d20cdc04d833f1412)) (q (ReplayFast.packedGroup 6 0x2c4003812d0162152a005c0070a4a01540018145043a04040118039062e00aa003c027062e001a004c0090016007601a8c3902aa00cc2b8803e80173324005400380060c5c00e401b8036008200cc1cd003100be0cd802e80a7018c0104011840a0042009c013005d012e10281d8808707340214015802a00ba024c0d90041011e10280c2808b00bc04c80208083076c017403d839e00ba01bc20509bd0006000843e806b02540104031840a31e2016c205023100ae0008a30804f0004554402580022aaa011c0011469007600080da80372384256401983fe0092005c1510031000600d81e70002008400e803100aa01ac0f5800709a6089c0018313166e1314024815500160dac0fa8cfd0696234200ec4e300370004010801b01020074013839d0436031c11680bd005a00d406b801f00660434053807d023e017200ec01b006e0204000802d021a013c00e81ff004a041c0438022803b006c1cd8001003600b400e8001003600b4027803505c6043401b8081007a029c0cf80a5050200ac06b806e807b000401081cb00f100ae0cf801f005500d60718059058900b601b808100a604c4022813a80370004010801b004e0e5c0a0401b8002071c010801b006207ac113849b015d006e016803500ae058c0c782fd0036007c6674035805a071c00d803d0002008411083c302aa026a016c1c7003600b41718035007b001c05580ae806b33440008021044209ac04d8cbd0a1e119409f8254805b000426f803d015d006e0008021003600c40f582270866000a00dc03500820034034802d0b2e000401081f10036149a020c0350002060c0ec4035806a165c006803b82b6149a01ac52509de00040108025058a010444685e7006a02bc1fe803a8083076c039401d866e007400c403d838e01d419b89530002071c0108221061613fc04d403599a2000401080690b2a06ac2938067003500b6000802d004100c610d806c805b072c0a0800680030004074803507e200f40008c7f01020124470802d03ba2ffc159802f00620244021402d804a0524016868300b604e201ec3ef006b000463f80490102012a016c02d037e076a000c00107e2010401c8027006a127c13888e1008e0fcc17a801f08fe020c01281db0079011e020803511c2331c2138039093e009c668829117ea011c0a480650a961702032c12d01be00b201ec0c1000a0edc01e84a5011e08bc15d830310e90106000803500ca0104138801e80c302340854041800201940c883f3006a0fc401280510292028c0ed808300260154269804100c1019601a803100020fc4470806517fe0774159802f02660246002808b04b616cc1e587b680cb000401a88e107e211e4138813300ca04b403ac0ab000d0196470854a80c301540278051004a00cc030809304f215b400a4061804a03e40a3807d05cd00d61f78000805301fc0028739109a1f6c45a8c6b0141005e0c8834301a6043a000c01900020d340008039002e00a421b81dd178a07fc15480b30682034a014c39717ea254c668824105c2092c1f380cc802f00041cb80908003000400b8065031e00a427a81fc8053018405a40178002019401280350046005c03a8baa800301944708001031e07f2000c8e104fa0e8410280290352177430e8065020a0cdc01281cd012202dc2dc861d0b7a00a410284f705e2027c001811715ca000416e40b784663054149833705e2001c1db85551242156a048c0650012008c00b8619005a05540488150816b02d40044065895a13d40c18cd104820024011806507fa02da032c2a900c902de1d88016816b03141cf8cbd199102be0e5800681570c5c68340a1811a129c167857b053e02ac2d785b117d6180406e80a10d12075407886a701d502a627b802081130774017c0a907e2208c054802501120bcc01083f3016a02bc00287a5005e022a057c0af0151007e1f7801d003d02d60548025001a2082058c8e1004102a601280a9103a02c408183b9103502c640e83c70f8d02a640e83c501522242031c52d00c6136c606408981621f1c044800d0206206c1dc881c8113204c05880890152207400288230f4a0fcc045820d015d02263e383f10e3a0abc0458293103a00143d281110b0e02241fd8816816302c41e3881c816300341e58820815f0fbc40b40ad85660082054c3c51041029e0fd8c7c813b03a4010409783fa0082049c06b1a320152043c3ef0039021640c87ce80ff05e40bb879c80f715340c040798756055c298401b888e006a03bc2b1004101d61f98023003212c405180cf00f60caa039c02307ee0522038c2f3004101b6110811680ab08e402a8020801308f4004802080cb165c6578064806300c43e8406799fa0d82030c06105563012030cc050236025c2b1828f00c2019a035c21f009b09040104031800a00c4035804d0fae1f3c00687da809b01343ce806d07e201c2036c0310fad01ae018806b07e21f5a035c06d00d601343ce8071811617c43ee406d806212243eb83f10fb901ae2c0879d009a00c43e7806d0f8a1384035406d866e0134042879d03de0fc423c89ff0a36289a035c1dd0fbd013601883f30fad00c619b8413003100be15382bf09121a8426b4021809a0fbc010882900620774017804c806305240108829009a00740bd801e804300841f7804c804301341f8855905b2) (q (ReplayFast.packedGroup 4 0x2c3d980010175002e00180010112023400284a70016333c06a808b01ee03bc00282bb10fd002e25680018006002c00080f3092e057a005c003001e002c04480190959003e001800b092e165c01d400b8006002c00082e10a7a001c66780fb01a2167406b802d04f601f402e400b895a000600182e30016040c09b84370001002e00182e30075001e001800717fe0224056808b0016000c044800717fe138c00f8003000a129c5ff80ad01160a4c038807f002212f433f86770cf2171c300868900a61eac00787cc8023000c002800d0f6e2134014820d07c6010a007c08d02fd002e0018005094e00341f887b900c2221a004c003000a00341f887b9110e17a43ee4007800602c400d818f012d000e004800707e60fc415185210005001e0058009199e32f44dc8006801700240058525030625bc025839b0006015402b80110316011a004c00b0012013c02f804500a2003c04e8191009201146328013009a015404984d3007a15b400a401387e606441f880130082301400b81488013007400580a900b201ac03b8008803b02c4005801d0042022c06a8cce8043001c2aa83c510b2310c443400b8016008401b80068017001c1ed852500be008401285e701c200bc03d808101fa254c0054025810a00c40e24023804a12241f781328043) (ReplayFast.packedGroup 1 0xc0008bff09c6007c00180890002002400380030002071c00680230009001e0018001001a001c2a5826a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18355 : (runProg 6 (evenMask 217) (s18355,get4 s18355 0) p18355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h68 h84 h86 h88 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5085 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1286,(R Z6981 u92 92),Z1286,Z1286⟩,(R u110 Z2398 110),Z3589⟩,⟨⟨(R Z295 u72 72),(R (R Z5414 u22 22) u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1479,Z7172,Z1479,Z1479⟩,(R u113 Z2744 113),Z3832⟩,⟨⟨(R u79 Z555 79),Z6126,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z7567 u92 92),Z1765,Z1765⟩,(R u63 Z3025 63),Z4156⟩,⟨⟨(R u15 Z764 15),Z6535,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2099,Z7742,Z2099,Z2099⟩,(R u63 Z3269 63),Z4644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5325 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1302,(R Z7013 u116 116),Z1302,Z1302⟩,(R u49 Z2524 49),Z3642⟩,⟨⟨(R u79 Z344 79),Z5531,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1512,(R (R Z7228 u82 82) u92 92),Z1512,Z1512⟩,(R Z2805 u86 86),Z3878⟩,⟨⟨(R u79 Z660 79),(R Z6198 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,Z7599,Z1894,Z1894⟩,(R (R Z3119 u92 92) u116 116),(R (R Z4267 u22 22) u86 86)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z6607,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2189,(R Z7841 u116 116),Z2189,Z2189⟩,Z3320,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5349 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1340 u82 82) u92 92),Z7097,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,Z2541,Z3701⟩,⟨⟨(R u65 Z446 65),Z5807,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1550 u86 86),(R Z7257 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u104 (R u88 Z2901 88) 104),(R Z4020 u72 72)⟩,⟨⟨Z708,(R Z6255 u83 83),Z708,Z708⟩,⟨(R u104 Z1951 104),(R Z7644 u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z3200 u46 46),Z4348⟩,⟨⟨Z1069,(R Z6884 u82 82),Z1069,Z1069⟩,(R u44 (R u36 Z2251 36) 44),Z3451,(R Z4895 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5385 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,Z7122,Z1400,Z1400⟩,(R u49 Z2609 49),Z3763⟩,⟨⟨Z497,Z6070,Z497,Z497⟩,⟨(R u88 Z1646 88),(R (R Z7333 u83 83) u92 92),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2987,Z4086⟩,⟨⟨(R u15 Z741 15),Z6445,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),(R (R Z7686 u92 92) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3247 63),Z4508⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z6915 u82 82),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R u110 (R u106 Z2375 106) 110),Z3498,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5104,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1290,(R Z6989 u116 116),Z1290,Z1290⟩,(R u63 (R u15 Z2421 15) 63),Z3614⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z5419,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1494,(R (R Z7190 u82 82) u92 92),Z1494,Z1494⟩,Z2767,Z3847⟩,⟨⟨(R u44 Z581 44),Z6139,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1813 u100 100),(R (R Z7575 u92 92) u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3050 127),Z4174⟩,⟨⟨(R u15 Z768 15),Z6546,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2108 u42 42),Z7758,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3273 63),Z4688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5329 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1306,(R Z7035 u116 116),Z1306,Z1306⟩,(R u113 Z2528 113),Z3661⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5587,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1527,(R (R (R Z7235 u82 82) u92 92) u116 116),Z1527,Z1527⟩,(R u63 Z2826 63),Z3883⟩,⟨⟨Z682,(R Z6203 u82 82),Z682,Z682⟩,⟨Z1911,(R Z7609 u116 116),Z1911,Z1911⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R Z889 u22 22),Z6627,(R Z889 u22 22),(R Z889 u22 22)⟩,Z2215,Z3327,(R (R (R Z4786 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5354 u22 22) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1355,(R Z7104 u116 116),Z1355,Z1355⟩,(R u49 Z2545 49),Z3724⟩,⟨⟨Z459,Z5915,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7269 u82 82) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2921 49),(R Z4034 u72 72)⟩,⟨⟨(R u110 Z713 110),(R Z6290 u83 83),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z7651 u92 92),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,(R u110 Z3220 110),Z4388⟩,⟨⟨(R Z1074 u86 86),Z6891,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u44 Z2261 44),Z3458,(R (R Z4938 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5389 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1407,Z7128,Z1407,Z1407⟩,(R u36 Z2659 36),Z3773⟩,⟨⟨(R u106 Z501 106),(R Z6090 u116 116),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7353 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2991 u42 42),Z4100⟩,⟨⟨(R u79 Z745 79),(R Z6453 u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2009 104),(R Z7694 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3252 127),Z4600⟩,⟨⟨Z1242,Z6960,Z1242,Z1242⟩,(R u110 (R u106 Z2380 106) 110),Z3536,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5314 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1294,Z6995,Z1294,Z1294⟩,(R u127 (R u79 Z2447 79) 127),Z3618⟩,⟨⟨(R u15 Z314 15),Z5504,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1499,(R Z7216 u82 82),Z1499,Z1499⟩,Z2781,Z3860⟩,⟨⟨(R u15 Z621 15),Z6166,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7586,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z3068,Z4188⟩,⟨⟨(R u79 Z791 79),(R Z6560 u116 116),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7774,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R u127 Z3294 127),Z4704⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5337 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1320,(R Z7043 u82 82),Z1320,Z1320⟩,(R u113 Z2532 113),Z3670⟩,⟨⟨(R u1 Z414 1),Z5677,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1533,(R (R Z7245 u82 82) u116 116),Z1533,Z1533⟩,(R u127 Z2852 127),(R Z3976 u72 72)⟩,⟨⟨(R Z693 u46 46),(R (R Z6223 u82 82) u116 116),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1919,(R Z7631 u116 116),Z1919,Z1919⟩,(R u63 Z3140 63),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R Z941 u20 20),Z6670,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2237 u108 108),Z3393,(R (R (R Z4793 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z5364 u22 22) u86 86),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1364,(R Z7109 u92 92),Z1364,Z1364⟩,(R u49 Z2549 49),Z3738⟩,⟨⟨(R Z483 u42 42),(R Z6034 u82 82),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7282 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2935,Z4052⟩,⟨⟨(R u110 Z717 110),(R Z6338 u116 116),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z7659 u92 92),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,Z3225,Z4426⟩,⟨⟨Z1142,Z6900,Z1142,Z1142⟩,(R Z2316 u46 46),Z3465,(R (R Z4943 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5404 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1420 u20 20),Z7136,(R Z1420 u20 20),(R Z1420 u20 20)⟩,(R u49 Z2706 49),Z3813⟩,⟨⟨(R u15 Z517 15),Z6095,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3004,Z4114⟩,⟨⟨(R u79 Z751 79),(R Z6487 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2059 104),(R Z7709 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u127 Z3257 127),Z4610⟩,⟨⟨Z1260,Z6970,Z1260,Z1260⟩,(R u110 (R u106 Z2386 106) 110),Z3560,(R (R Z5075 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5319 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1298,(R Z7006 u116 116),Z1298,Z1298⟩,(R u110 (R u104 Z2495 104) 110),Z3635⟩,⟨⟨(R u15 Z320 15),Z5520,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R Z7221 u82 82),Z1504,Z1504⟩,(R Z2801 u86 86),Z3873⟩,⟨⟨(R u79 Z646 79),(R (R Z6186 u82 82) u92 92),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z7591,Z1871,Z1871⟩,(R u44 Z3087 44),(R (R Z4260 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6567,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7806,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R u127 Z3298 127),Z4722⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5341 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z7065 u83 83) u116 116),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,(R u113 Z2536 113),Z3686⟩,⟨⟨(R u65 Z434 65),Z5752,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1545,(R Z7251 u82 82),Z1545,Z1545⟩,(R Z2881 u24 24),(R Z4000 u72 72)⟩,⟨⟨Z703,(R Z6231 u82 82),Z703,Z703⟩,⟨Z1930,(R (R Z7640 u92 92) u116 116),Z1930,Z1930⟩,(R u127 Z3166 127),(R (R Z4307 u22 22) u86 86)⟩,⟨⟨(R Z1048 u22 22),(R Z6704 u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u44 (R u36 Z2247 36) 44),Z3412,(R (R (R Z4798 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5371 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z7117 u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R u113 Z2573 113),Z3758⟩,⟨⟨Z488,(R Z6054 u92 92),Z488,Z488⟩,⟨Z1606,(R Z7321 u83 83),Z1606,Z1606⟩,(R u113 Z2958 113),Z4068⟩,⟨⟨(R u15 Z730 15),Z6410,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u110 Z1970 110),(R (R Z7675 u92 92) u116 116),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u63 Z3237 63),Z4462⟩,⟨⟨(R u88 Z1159 88),(R Z6908 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u110 Z2326 110),Z3491,(R (R Z4949 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5408 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1465,Z7150,Z1465,Z1465⟩,(R u113 Z2733 113),Z3827⟩,⟨⟨(R u79 Z544 79),(R Z6103 u82 82),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,(R Z7450 u116 116),Z1712,Z1712⟩,Z3013,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6522 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z7733,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,(R u63 Z3265 63),Z4618⟩,⟨⟨Z1273,(R Z6974 u92 92),Z1273,Z1273⟩,(R u110 Z2390 110),Z3575,(R (R Z5080 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5086 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1287,Z6983,Z1287,Z1287⟩,(R u63 (R u15 Z2411 15) 63),Z3594⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5415 u22 22) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1480,(R (R (R Z7176 u82 82) u83 83) u92 92),Z1480,Z1480⟩,(R u113 Z2745 113),Z3837⟩,⟨⟨(R u79 Z557 79),Z6130,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1770 36),(R Z7568 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u63 Z3037 63),Z4160⟩,⟨⟨(R u15 Z765 15),Z6536,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),(R Z7745 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3270 63),Z4676⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5326 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1303,(R Z7024 u116 116),Z1303,Z1303⟩,(R u113 Z2525 113),Z3647⟩,⟨⟨(R u79 Z346 79),Z5538,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1513,(R (R Z7229 u82 82) u92 92),Z1513,Z1513⟩,(R u63 Z2811 63),Z3879⟩,⟨⟨Z669,(R Z6199 u82 82),Z669,Z669⟩,⟨Z1896,(R Z7602 u116 116),Z1896,Z1896⟩,(R (R Z3120 u92 92) u108 108),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z6618 u116 116),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,(R u44 Z2191 44),Z3324,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5350 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z7098,Z1341,Z1341⟩,(R u49 Z2542 49),Z3703⟩,⟨⟨(R u65 Z449 65),Z5808,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1551 u86 86),(R (R Z7262 u82 82) u116 116),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2912,(R Z4028 u72 72)⟩,⟨⟨Z709,(R Z6270 u83 83),Z709,Z709⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z7646 u92 92),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R Z3201 u46 46),Z4356⟩,⟨⟨(R Z1070 u86 86),Z6888,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u44 Z2252 44),Z3452,(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5386 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,(R Z7125 u116 116),Z1401,Z1401⟩,(R u49 Z2610 49),Z3764⟩,⟨⟨(R u106 Z498 106),Z6071,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u88 Z1647 88),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2988 u42 42),Z4088⟩,⟨⟨(R u79 Z742 79),Z6446,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),(R Z7687 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3248 127),Z4546⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z6916 u82 82),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,(R u110 Z2376 110),Z3506,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1291,Z6990,Z1291,Z1291⟩,(R u127 (R u79 Z2437 79) 127),Z3615⟩,⟨⟨(R u15 Z305 15),Z5420,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1495,(R Z7193 u82 82),Z1495,Z1495⟩,(R Z2775 u22 22),Z3848⟩,⟨⟨(R u68 Z593 68),Z6147,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1814 u100 100),(R Z7576 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3051 127),Z4176⟩,⟨⟨(R u79 Z785 79),Z6547,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2110 106),(R Z7766 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3274 63),Z4690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5331 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R Z7040 u82 82),Z1307,Z1307⟩,(R u113 Z2529 113),Z3665⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z5596,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1529,(R (R Z7236 u82 82) u92 92),Z1529,Z1529⟩,(R u127 Z2834 127),Z3884⟩,⟨⟨Z683,(R Z6210 u82 82),Z683,Z683⟩,⟨Z1912,Z7611,Z1912,Z1912⟩,(R u63 Z3127 63),(R (R Z4290 u22 22) u86 86)⟩,⟨⟨Z934,(R Z6662 u116 116),Z934,Z934⟩,Z2229,Z3328,(R (R (R Z4787 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5359 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,Z7106,Z1356,Z1356⟩,(R u49 Z2546 49),Z3726⟩,⟨⟨Z471,Z5951,Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7270 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2927 49),(R Z4042 u72 72)⟩,⟨⟨Z714,(R Z6291 u83 83),Z714,Z714⟩,⟨(R u104 Z1962 104),(R Z7652 u92 92),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3221,Z4400⟩,⟨⟨Z1075,Z6893,Z1075,Z1075⟩,(R u44 (R u36 Z2262 36) 44),Z3460,(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5392 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1410,Z7129,Z1410,Z1410⟩,(R u36 Z2664 36),Z3774⟩,⟨⟨(R u106 Z504 106),(R Z6091 u116 116),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7359 u83 83) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2992,Z4104⟩,⟨⟨(R u79 Z747 79),(R Z6454 u92 92),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),Z7697,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3253 127),Z4602⟩,⟨⟨Z1247,Z6961,Z1247,Z1247⟩,(R u110 (R u106 Z2381 106) 110),Z3542,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5315 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1295,(R Z6998 u116 116),Z1295,Z1295⟩,Z2454,Z3619⟩,⟨⟨(R u15 Z315 15),Z5509,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1500,(R Z7217 u82 82),Z1500,Z1500⟩,Z2790,Z3861⟩,⟨⟨(R u15 Z622 15),(R (R Z6170 u82 82) u83 83),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1821 36),Z7587,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3071,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u79 Z794 79),Z6562,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7775,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u127 Z3295 127),Z4708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5338 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,(R Z7044 u82 82),Z1321,Z1321⟩,(R u113 Z2533 113),Z3680⟩,⟨⟨(R u1 Z415 1),Z5697,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1538,(R Z7247 u82 82),Z1538,Z1538⟩,Z2859,(R Z3978 u72 72)⟩,⟨⟨(R Z694 u46 46),(R Z6226 u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1920,Z7632,Z1920,Z1920⟩,(R u127 Z3154 127),(R (R Z4300 u22 22) u86 86)⟩,⟨⟨Z1023,Z6671,Z1023,Z1023⟩,(R Z2238 u108 108),Z3395,(R (R (R Z4795 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),(R (R Z5365 u22 22) u86 86),(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z7110 u92 92),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,(R u49 Z2550 49),Z3739⟩,⟨⟨(R Z484 u42 42),(R Z6035 u82 82),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7290 u82 82) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2947 113),(R (R Z4058 u22 22) u86 86)⟩,⟨⟨Z718,Z6346,Z718,Z718⟩,⟨(R u104 Z1966 104),(R Z7661 u92 92),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u63 Z3232 63),Z4428⟩,⟨⟨(R Z1153 u24 24),(R Z6904 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2317 u46 46),Z3467,(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨Z256,(R (R Z5405 u22 22) u86 86),Z256,Z256⟩,⟨Z1447,(R Z7142 u116 116),Z1447,Z1447⟩,(R u49 Z2707 49),Z3817⟩,⟨⟨(R u15 Z531 15),Z6098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7424 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u106 Z3005 106),Z4116⟩,⟨⟨(R u79 Z752 79),(R Z6490 u92 92),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2064 104),(R Z7720 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3259 127),Z4612⟩,⟨⟨Z1262,(R Z6971 u92 92),Z1262,Z1262⟩,(R u110 (R u106 Z2387 106) 110),Z3561,(R (R Z5076 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5321 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1299,Z7007,Z1299,Z1299⟩,(R u49 Z2511 49),Z3637⟩,⟨⟨(R u79 Z340 79),Z5521,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1506,(R (R Z7224 u82 82) u116 116),Z1506,Z1506⟩,(R Z2802 u86 86),Z3874⟩,⟨⟨(R u79 Z647 79),(R Z6190 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,(R Z7594 u116 116),Z1873,Z1873⟩,(R u44 Z3091 44),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6579,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z7807,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u127 Z3300 127),Z4732⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5343 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z7081,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,(R u113 Z2537 113),Z3688⟩,⟨⟨(R u65 Z437 65),Z5790,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1547 u86 86),(R (R Z7254 u82 82) u116 116),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R (R Z2883 u24 24) u40 40),(R Z4014 u72 72)⟩,⟨⟨(R u110 Z704 110),(R Z6242 u83 83),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1931,(R Z7641 u92 92),Z1931,Z1931⟩,Z3175,(R (R Z4308 u22 22) u86 86)⟩,⟨⟨Z1049,(R Z6706 u116 116),Z1049,Z1049⟩,(R u44 Z2248 44),Z3417,(R Z4855 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5372 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,Z7118,Z1395,Z1395⟩,(R u113 Z2575 113),Z3759⟩,⟨⟨(R u106 Z489 106),Z6058,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1629,(R Z7322 u83 83),Z1629,Z1629⟩,Z2965,Z4072⟩,⟨⟨(R u15 Z731 15),Z6411,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R Z7676 u92 92),Z1977,Z1977⟩,(R u63 Z3238 63),Z4464⟩,⟨⟨(R Z1181 u83 83),(R Z6909 u82 82),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u110 Z2329 110),Z3493,(R (R Z4950 u22 22) u86 86)⟩⟩,⟨⟨⟨Z282,(R (R Z5409 u22 22) u86 86),Z282,Z282⟩,⟨Z1470,Z7151,Z1470,Z1470⟩,(R u113 Z2738 113),Z3829⟩,⟨⟨(R u79 Z545 79),(R Z6106 u83 83),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1737 u42 42),(R Z7458 u116 116),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z3018,Z4132⟩,⟨⟨(R u15 Z761 15),Z6530,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z7738 u116 116),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,(R u63 Z3266 63),Z4620⟩,⟨⟨Z1282,(R Z6976 u92 92),Z1282,Z1282⟩,(R u110 (R u106 Z2391 106) 110),Z3578,(R (R Z5082 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5087 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1288,Z6984,Z1288,Z1288⟩,(R u63 (R u15 Z2417 15) 63),Z3595⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z5416 u22 22) u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1481,(R (R Z7177 u82 82) u83 83),Z1481,Z1481⟩,Z2750,Z3842⟩,⟨⟨Z565,Z6131,Z565,Z565⟩,⟨Z1791,(R Z7569 u92 92),Z1791,Z1791⟩,(R u127 Z3045 127),Z4168⟩,⟨⟨(R u15 Z766 15),Z6538,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2105 u42 42),(R Z7756 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3271 63),Z4680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5327 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,Z7026,Z1304,Z1304⟩,(R u113 Z2526 113),Z3649⟩,⟨⟨(R Z349 u72 72),Z5540,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1516,(R (R Z7230 u82 82) u92 92),Z1516,Z1516⟩,(R u63 Z2814 63),Z3880⟩,⟨⟨Z671,(R Z6200 u82 82),Z671,Z671⟩,⟨Z1897,Z7604,Z1897,Z1897⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6619 u116 116),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u44 Z2192 44),Z3325,(R (R (R Z4784 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5351 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1343,Z7099,Z1343,Z1343⟩,(R u49 Z2543 49),Z3704⟩,⟨⟨(R u65 Z452 65),Z5863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1552 u86 86),(R Z7263 u82 82),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u49 Z2917 49),(R Z4030 u72 72)⟩,⟨⟨(R u110 Z710 110),(R Z6271 u83 83),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u104 Z1954 104),(R (R Z7649 u92 92) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z3202 u46 46),Z4364⟩,⟨⟨(R Z1071 u86 86),(R Z6889 u92 92),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u44 (R u36 Z2259 36) 44),Z3455,Z4917⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5387 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,Z7126,Z1404,Z1404⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨Z499,Z6078,Z499,Z499⟩,⟨(R Z1655 u92 92),(R Z7343 u83 83),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R Z2989 u42 42),Z4092⟩,⟨⟨(R u79 Z743 79),Z6447,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),Z7688,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3249 127),Z4548⟩,⟨⟨Z1235,(R Z6921 u83 83),Z1235,Z1235⟩,(R u110 Z2378 110),Z3517,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,Z6992,Z1292,Z1292⟩,(R u127 (R u79 Z2443 79) 127),Z3616⟩,⟨⟨(R u15 Z308 15),Z5463,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,(R Z7196 u82 82),Z1496,Z1496⟩,(R Z2776 u22 22),Z3849⟩,⟨⟨(R u68 Z602 68),(R Z6158 u116 116),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1815 u100 100),(R Z7577 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3057 127),Z4180⟩,⟨⟨(R u79 Z787 79),(R Z6558 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,(R Z7767 u116 116),Z2135,Z2135⟩,(R u127 Z3291 127),Z4692⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5334 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1308,(R (R Z7041 u82 82) u92 92),Z1308,Z1308⟩,(R u113 Z2530 113),Z3666⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z5606,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1530,(R (R Z7237 u82 82) u92 92),Z1530,Z1530⟩,(R u127 Z2837 127),Z3885⟩,⟨⟨Z688,(R Z6211 u82 82),Z688,Z688⟩,⟨Z1913,(R Z7620 u116 116),Z1913,Z1913⟩,(R u63 Z3128 63),(R (R Z4292 u22 22) u86 86)⟩,⟨⟨Z935,(R Z6663 u116 116),Z935,Z935⟩,Z2235,Z3378,(R (R (R Z4788 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5361 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,(R Z7107 u92 92),Z1357,Z1357⟩,(R u49 Z2547 49),Z3733⟩,⟨⟨Z480,Z6030,Z480,Z480⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7280 u82 82) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2930 49),(R Z4044 u72 72)⟩,⟨⟨(R u110 Z715 110),Z6310,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u104 Z1963 104),(R Z7654 u92 92),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u110 Z3222 110),Z4408⟩,⟨⟨Z1129,(R Z6898 u116 116),Z1129,Z1129⟩,(R u44 (R Z2265 u42 42) 44),Z3462,(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5393 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,(R Z7134 u116 116),Z1413,Z1413⟩,(R Z2669 u20 20),Z3794⟩,⟨⟨Z506,(R Z6092 u116 116),Z506,Z506⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7411 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u106 Z2994 106),Z4108⟩,⟨⟨(R u79 Z748 79),(R Z6455 u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R Z7702 u116 116),Z2029,Z2029⟩,(R u127 Z3254 127),Z4604⟩,⟨⟨Z1248,Z6962,Z1248,Z1248⟩,(R u110 Z2384 110),Z3553,(R (R Z5073 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5316 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,Z7001,Z1296,Z1296⟩,(R (R Z2478 u40 40) u46 46),Z3620⟩,⟨⟨(R u15 Z317 15),Z5510,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1501,(R Z7218 u82 82),Z1501,Z1501⟩,Z2793,Z3866⟩,⟨⟨(R u15 Z634 15),(R Z6174 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7588,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u44 Z3085 44),(R (R Z4258 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6563,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2172 106),(R Z7794 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3296 127),Z4710⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5339 u22 22) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1324,(R (R Z7050 u82 82) u116 116),Z1324,Z1324⟩,(R u113 Z2534 113),Z3682⟩,⟨⟨(R u1 Z420 1),Z5700,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1539,(R Z7248 u82 82),Z1539,Z1539⟩,Z2860,(R (R (R Z3986 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z695 u46 46),(R Z6227 u82 82),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1922,(R Z7633 u92 92),Z1922,Z1922⟩,(R u127 Z3164 127),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨Z1038,(R Z6702 u116 116),Z1038,Z1038⟩,(R Z2240 u108 108),Z3397,(R (R (R Z4796 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5369 u22 22) u86 86),Z194,Z194⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z7115 u92 92) u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R u49 Z2551 49),Z3741⟩,⟨⟨(R Z485 u42 42),Z6042,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7291 u82 82) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2953 113),(R (R Z4060 u22 22) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z6402 u92 92),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u110 Z1968 110),(R Z7665 u92 92),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u63 Z3234 63),Z4436⟩,⟨⟨(R Z1154 u24 24),(R (R Z6905 u82 82) u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2318 u46 46),Z3488,(R (R Z4946 u22 22) u86 86)⟩⟩,⟨⟨⟨Z262,(R (R Z5406 u22 22) u86 86),Z262,Z262⟩,⟨Z1452,Z7144,Z1452,Z1452⟩,(R u49 Z2719 49),Z3823⟩,⟨⟨(R u79 Z539 79),Z6099,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7425 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u106 Z3007 106),Z4120⟩,⟨⟨(R u79 Z757 79),Z6494,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2070 104),(R Z7730 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u127 Z3263 127),Z4613⟩,⟨⟨Z1264,(R Z6972 u92 92),Z1264,Z1264⟩,(R u110 Z2388 110),Z3566,(R (R Z5077 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5323 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1300,Z7008,Z1300,Z1300⟩,(R u49 Z2514 49),Z3639⟩,⟨⟨(R u79 Z341 79),Z5526,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1507,(R Z7226 u82 82),Z1507,Z1507⟩,(R Z2803 u86 86),Z3875⟩,⟨⟨(R u79 Z657 79),(R Z6194 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1892,Z7596,Z1892,Z1892⟩,Z3093,(R (R Z4263 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6591 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2182 106),(R Z7815 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3317,(R (R (R Z4735 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5344 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z7095 u92 92),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,(R u113 Z2538 113),Z3697⟩,⟨⟨(R u65 Z440 65),Z5791,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1548 u86 86),(R Z7255 u82 82),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R (R Z2884 u24 24) u40 40),(R Z4016 u72 72)⟩,⟨⟨Z705,(R (R Z6246 u83 83) u92 92),Z705,Z705⟩,⟨Z1934,(R Z7642 u92 92),Z1934,Z1934⟩,Z3177,(R (R Z4310 u22 22) u86 86)⟩,⟨⟨Z1063,(R Z6707 u116 116),Z1063,Z1063⟩,(R u44 Z2249 44),Z3418,(R Z4871 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5382 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1397,Z7119,Z1397,Z1397⟩,(R u49 Z2597 49),Z3761⟩,⟨⟨(R u106 Z492 106),Z6062,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1630 u24 24),(R Z7331 u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2978,Z4078⟩,⟨⟨(R u15 Z732 15),Z6412,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1999 u40 40),(R Z7677 u92 92),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3241 63),Z4480⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z6911 u82 82),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u110 Z2330 110),Z3495,(R (R Z4951 u22 22) u86 86)⟩⟩,⟨⟨⟨Z291,(R (R Z5412 u22 22) u86 86),Z291,Z291⟩,⟨Z1471,(R Z7160 u116 116),Z1471,Z1471⟩,(R u113 Z2739 113),Z3830⟩,⟨⟨(R u79 Z550 79),Z6118,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1758 106),Z7460,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 Z3019 63),Z4136⟩,⟨⟨(R u15 Z762 15),Z6531,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z7739,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,(R u63 Z3267 63),Z4628⟩,⟨⟨Z1283,(R (R Z6979 u92 92) u116 116),Z1283,Z1283⟩,(R u110 (R u106 Z2392 106) 110),Z3582,(R (R Z5083 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1289,Z6986,Z1289,Z1289⟩,(R u63 (R u15 Z2420 15) 63),Z3613⟩,⟨⟨(R Z298 u86 86),(R (R Z5417 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1482,(R Z7189 u82 82),Z1482,Z1482⟩,Z2753,Z3845⟩,⟨⟨Z577,Z6135,Z577,Z577⟩,⟨(R Z1812 u100 100),(R Z7572 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z3049 127),Z4172⟩,⟨⟨(R u15 Z767 15),Z6539,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2107 u42 42),Z7757,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3272 63),Z4684⟩⟩,⟨⟨⟨Z35,(R (R Z5328 u22 22) u86 86),Z35,Z35⟩,⟨Z1305,(R Z7034 u116 116),Z1305,Z1305⟩,(R u113 Z2527 113),Z3651⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z5541,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1519,(R (R Z7232 u82 82) u92 92),Z1519,Z1519⟩,(R u63 Z2815 63),Z3881⟩,⟨⟨Z677,(R Z6202 u82 82),Z677,Z677⟩,⟨Z1901,Z7606,Z1901,Z1901⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z4278 u22 22) u86 86)⟩,⟨⟨(R Z888 u20 20),(R Z6620 u116 116),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u44 Z2193 44),Z3326,(R (R (R Z4785 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5352 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1349,Z7101,Z1349,Z1349⟩,(R u49 Z2544 49),Z3706⟩,⟨⟨Z455,Z5869,Z455,Z455⟩,⟨Z1553,(R Z7264 u82 82),Z1553,Z1553⟩,(R u49 Z2920 49),(R Z4032 u72 72)⟩,⟨⟨(R u110 Z712 110),(R (R Z6282 u83 83) u116 116),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1960,(R Z7650 u92 92),Z1960,Z1960⟩,(R Z3203 u46 46),Z4376⟩,⟨⟨(R Z1072 u86 86),Z6890,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u44 (R u36 Z2260 36) 44),Z3456,(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5388 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z7127,Z1406,Z1406⟩,(R u113 Z2634 113),Z3771⟩,⟨⟨(R u106 Z500 106),Z6079,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1659,(R Z7351 u83 83),Z1659,Z1659⟩,(R Z2990 u42 42),Z4098⟩,⟨⟨(R u79 Z744 79),(R Z6450 u92 92),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),Z7691,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3250 127),Z4592⟩,⟨⟨Z1236,(R Z6959 u92 92),Z1236,Z1236⟩,(R u110 (R u106 Z2379 106) 110),Z3521,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5313 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1293,Z6993,Z1293,Z1293⟩,(R u127 (R u79 Z2446 79) 127),Z3617⟩,⟨⟨(R u15 Z309 15),Z5478,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,(R (R Z7215 u82 82) u92 92),Z1497,Z1497⟩,(R Z2778 u22 22),Z3854⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z6159 u116 116),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1817,Z7580,Z1817,Z1817⟩,(R u127 Z3063 127),Z4184⟩,⟨⟨(R u79 Z790 79),(R Z6559 u116 116),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7773 u116 116),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R u127 Z3292 127),Z4696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5336 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1311,(R Z7042 u82 82),Z1311,Z1311⟩,(R u113 Z2531 113),Z3668⟩,⟨⟨Z406,Z5607,Z406,Z406⟩,⟨Z1532,(R Z7238 u82 82),Z1532,Z1532⟩,(R u127 Z2846 127),Z3886⟩,⟨⟨Z692,(R (R Z6222 u82 82) u116 116),Z692,Z692⟩,⟨Z1918,Z7622,Z1918,Z1918⟩,(R u63 Z3137 63),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨(R Z940 u20 20),Z6667,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2236 u108 108),Z3392,(R (R (R Z4790 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z5362 u22 22) u86 86),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1361,(R Z7108 u92 92),Z1361,Z1361⟩,(R u49 Z2548 49),Z3735⟩,⟨⟨(R Z482 u42 42),Z6031,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7281 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2932 49),(R Z4046 u72 72)⟩,⟨⟨(R u110 Z716 110),Z6311,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R Z7657 u92 92) u116 116),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,(R u110 Z3223 110),Z4420⟩,⟨⟨Z1141,Z6899,Z1141,Z1141⟩,Z2295,Z3464,(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z5395 u22 22) u86 86),Z244,Z244⟩,⟨(R Z1418 u20 20),Z7135,(R Z1418 u20 20),(R Z1418 u20 20)⟩,Z2700,Z3810⟩,⟨⟨Z512,Z6094,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7413,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u106 Z3003 106),Z4112⟩,⟨⟨(R u79 Z749 79),(R (R Z6482 u92 92) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2058 104),Z7706,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u127 Z3256 127),Z4608⟩,⟨⟨Z1259,(R Z6968 u116 116),Z1259,Z1259⟩,(R u110 (R u106 Z2385 106) 110),Z3557,(R (R Z5074 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5318 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1297,Z7003,Z1297,Z1297⟩,(R u110 (R u104 Z2494 104) 110),Z3632⟩,⟨⟨(R u15 Z318 15),Z5519,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1503,(R Z7219 u82 82),Z1503,Z1503⟩,Z2800,Z3868⟩,⟨⟨(R u79 Z645 79),(R Z6182 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7589,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z3086,(R (R Z4259 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6566,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z7805 u116 116),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R u127 Z3297 127),Z4716⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5340 u22 22) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1333,(R Z7052 u82 82),Z1333,Z1333⟩,(R u113 Z2535 113),Z3684⟩,⟨⟨(R u1 Z426 1),Z5742,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1542,(R Z7249 u82 82),Z1542,Z1542⟩,Z2870,(R Z3992 u72 72)⟩,⟨⟨Z702,(R Z6230 u82 82),Z702,Z702⟩,⟨Z1924,(R Z7634 u92 92),Z1924,Z1924⟩,(R u127 Z3165 127),(R (R Z4306 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z6703 u116 116),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2241,Z3399,(R (R (R Z4797 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5370 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1390 u92 92),(R Z7116 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2572 113),Z3756⟩,⟨⟨Z486,Z6050,Z486,Z486⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7292 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2956 113),Z4064⟩,⟨⟨(R u15 Z728 15),Z6406,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1969,(R Z7666 u92 92),Z1969,Z1969⟩,(R u63 Z3235 63),Z4448⟩,⟨⟨(R u88 Z1158 88),(R Z6907 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2319 u46 46),Z3489,(R (R Z4948 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5407 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1464,(R Z7149 u116 116),Z1464,Z1464⟩,(R u113 Z2732 113),Z3826⟩,⟨⟨(R u79 Z543 79),(R Z6102 u82 82),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7433 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u106 Z3010 106),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),Z6495,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z7731 u116 116),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,Z3264,Z4616⟩,⟨⟨Z1267,(R Z6973 u92 92),Z1267,Z1267⟩,(R u110 Z2389 110),Z3572,(R (R Z5079 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5324 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1301,Z7010,Z1301,Z1301⟩,(R u49 Z2515 49),Z3641⟩,⟨⟨(R u79 Z343 79),Z5528,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1510,(R (R Z7227 u82 82) u92 92),Z1510,Z1510⟩,(R Z2804 u86 86),Z3876⟩,⟨⟨(R u79 Z658 79),(R Z6195 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1893,Z7597,Z1893,Z1893⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6599,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7816 u116 116),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3318,(R (R (R Z4752 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5348 u22 22) u86 86),Z88,Z88⟩,⟨(R Z1339 u82 82),Z7096,(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u113 Z2540 113),Z3699⟩,⟨⟨(R u65 Z441 65),Z5803,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1549,(R Z7256 u82 82),Z1549,Z1549⟩,(R u104 (R u88 Z2895 88) 104),(R Z4018 u72 72)⟩,⟨⟨(R u110 Z706 110),(R Z6254 u83 83),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1943,(R Z7643 u92 92),Z1943,Z1943⟩,Z3195,Z4336⟩,⟨⟨Z1064,Z6711,Z1064,Z1064⟩,(R u44 (R u36 Z2250 36) 44),Z3420,(R Z4873 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5384 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1398,Z7120,Z1398,Z1398⟩,(R u49 Z2598 49),Z3762⟩,⟨⟨Z496,Z6063,Z496,Z496⟩,⟨(R Z1631 u24 24),(R (R Z7332 u83 83) u92 92),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2980,Z4080⟩,⟨⟨(R u15 Z739 15),Z6426,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2001 u40 40),(R (R Z7685 u92 92) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3244 63),Z4492⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6914 u82 82) u116 116),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2347,Z3496,Z4962⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5413 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1478,(R Z7171 u116 116),Z1478,Z1478⟩,(R u113 Z2743 113),Z3831⟩,⟨⟨(R u79 Z551 79),(R Z6122 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1761 u100 100),Z7478,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z3024 63),Z4154⟩,⟨⟨(R u15 Z763 15),Z6534,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,Z7740,Z2083,Z2083⟩,(R u63 Z3268 63),Z4636⟩,⟨⟨Z1285,(R Z6980 u92 92),Z1285,Z1285⟩,(R u110 (R u106 Z2393 106) 110),Z3585,(R (R Z5084 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18355 ok18355)
