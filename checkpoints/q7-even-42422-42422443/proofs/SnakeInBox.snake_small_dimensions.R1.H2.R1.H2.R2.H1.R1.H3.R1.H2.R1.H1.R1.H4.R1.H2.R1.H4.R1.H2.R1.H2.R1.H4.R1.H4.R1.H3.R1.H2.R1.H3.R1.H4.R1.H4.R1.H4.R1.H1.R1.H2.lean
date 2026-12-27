import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s37355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7305658327697637818380) (lf 57349)) (node (lf 221199) (lf 113260637323342) (lf 7453367414664683094076) (lf 221199)) (node (lf 7047028745) (lf 9150593952646429409308) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 990868890211549196) (lf 16846250155) (lf 16846250155))) (node (node (lf 40133852274697) (lf 3539313) (lf 6789203541226405904404) (lf 40133852274697)) (node (lf 1400875) (lf 136347495284752) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 900819985864589366) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 990896932522786854) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 89620398833688) (lf 945857082320945188) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 900803493190025240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1008919572671742016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 945864786217418822) (lf 1056863) (lf 1056863))) (node (node (lf 720660063086346376) (lf 100066497495094) (lf 7453313361573549899818) (lf 720660063086346376)) (node (lf 139100906021021) (lf 1116976278525575192) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 9298140911126400680014) (lf 1990891) (lf 1990891)) (node (lf 3277083) (lf 6936741458422261956616) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3490125) (lf 7231970430594467725324) (lf 1335431)) (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8707854098070271393852) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 927843783054671918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 882810540257738772) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1006739467) (lf 3441023) (lf 8707691946493453205524) (lf 1006739467)) (node (lf 15906201741) (lf 123151745286160) (lf 15906201741) (lf 15906201741)) (node (lf 5839151175) (lf 8265069186607118663734) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 860288695843356722) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677893651) (lf 819744752848519196) (lf 1062957271447273508) (lf 1677893651)) (node (lf 1405158271937331224) (lf 9297978751853001097240) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725987057741) (lf 981894675969966152) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958079) (lf 1062964973599031378) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 7231970451485188653106) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 7379517370382741323804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941733) (lf 107764958093380) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 7748461248061741924360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 7748542315054057996300) (lf 2483200005)) (node (lf 1335331) (lf 1135043458626453624) (lf 7748542346939895201862) (lf 1335331)) (node (lf 59928551710733) (lf 1117002666804314158) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 93464864047140) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 100066497314832) (lf 8117459186528457113620) (lf 1155085)) (node (lf 63225878437907) (lf 138546787221520) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120967255) (lf 9150485882748046737466) (lf 8120967255) (lf 8120967255)) (node (lf 16980599027) (lf 882806688410271800) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 7453250308979743342630) (lf 3691175955)) (node (lf 33539064487963) (lf 1116976278525181976) (lf 33539064487963) (lf 33539064487963)) (node (lf 138553297944732) (lf 9298140907827865796680) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304157634784) (lf 8117197971152999383048) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 51131384569877) (lf 119857706909760) (lf 8560199075189475590194) (lf 51131384569877)) (node (lf 109964384813188) (lf 85769423683612) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 882780300131205128) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 8707745983091911983112) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 945837291111481364) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 819740897712504848) (lf 8707908153360427843666) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 1008926169741606958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 120952655151140) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 10939662352) (lf 945847186716147748) (lf 5301739535)) (node (lf 1548473) (lf 138546787516432) (lf 1548473) (lf 1548473)) (node (lf 51133398278219) (lf 9298276008120105762874) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 1044940129527726140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 10939367470) (lf 7748515307749944885286) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 1134990677303197720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1135024762163740748) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 801715503818375176) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 109964249923656) (lf 8560172056890246201400) (lf 121506840682645)) (node (lf 118211393151111) (lf 1116978477548535836) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 76972189581324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 7453151215494289850380) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7231889365801174908940) (lf 548869)) (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 8707746011679214305340) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 9298275991627431346204) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 1062954524816015372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205143286557491204) (lf 3539321) (lf 7453286327881157722132) (lf 9740205143286557491204)) (node (lf 10994520702000933650442) (lf 900819985864507408) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 100063074844726) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1062940778773078054) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 963859940656201752) (lf 882808885621522468) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 981868287690653720) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 1008923970718318656) (lf 53332555817037) (lf 53332555817037)) (node (lf 909407) (lf 1044943978019749958) (lf 909407) (lf 909407))) (node (node (lf 828750302635262088) (lf 100066497790006) (lf 7453331375972059414570) (lf 828750302635262088)) (node (lf 16980091037) (lf 837755296490569756) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 1008923971792142422) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 8707628889501600137224) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490127) (lf 8560136003903971360780) (lf 1597579)) (node (lf 4362346525) (lf 1135026963804553306) (lf 8560181070686570725444) (lf 4362346525)) (node (lf 120410416439435) (lf 1135009369000722478) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 909832138022010900) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 10939293712) (lf 7748479269057321205780) (lf 5033517067)) (node (lf 15906349197) (lf 109956263641104) (lf 15906349197) (lf 15906349197)) (node (lf 118211661586583) (lf 9298276005921082507318) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018089) (lf 882803389875388466) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182728842672787832836) (lf 85766403784732) (lf 945866977925742628) (lf 10182728842672787832836)) (node (lf 1515703) (lf 7600896311467144855576) (lf 1515703) (lf 1515703)) (node (lf 6241755165) (lf 1135017065582264392) (lf 6241755165) (lf 6241755165)) (node (lf 8658067569) (lf 1062970465587028060) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 8707709977384637136946) (lf 12550627467)) (node (lf 614467) (lf 9150404801462079504412) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 860268901815189512) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 7231970428395444469768) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 8560235083095773691916) (lf 10000343173)) (node (lf 417827) (lf 837753097467133968) (lf 8560235114981610897478) (lf 417827)) (node (lf 59929625468941) (lf 119852807847982) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 105015977410596) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 109962102112272) (lf 8117477200926966628372) (lf 42333143965709)) (node (lf 11289920815357025861650) (lf 113257214492688) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120885273) (lf 1008908577555447866) (lf 8120885273) (lf 8120885273)) (node (lf 16846315739) (lf 945860937456959544) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 89620667564060) (lf 8707664934791293583398) (lf 10268893319)) (node (lf 32439015923739) (lf 7896107267041817853976) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1117002666804641864) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 6567707497755597504520) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 10939662400) (lf 8707908135768241799218) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 7600959364060951412764) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 909801897895477256) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 8560199052099731406856) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 6789149498030877360148) (lf 11208302727)) (node (lf 12282290311) (lf 85767007469584) (lf 12282290311) (lf 12282290311)) (node (lf 1687752) (lf 1117015860944044078) (lf 1687752) (lf 1687752)) (node (lf 16980582629) (lf 860280998456541222) (lf 16980582629) (lf 16980582629))) (node (node (lf 13892706439) (lf 878287699444989976) (lf 891806189405683748) (lf 13892706439)) (node (lf 1499191) (lf 702645109048705048) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 1008916274136809536) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599005) (lf 891820484734795844) (lf 16980599005) (lf 16980599005))) (node (node (lf 2214797321) (lf 123151745138723) (lf 7748524314949199642662) (lf 2214797321)) (node (lf 68723839311931) (lf 9298086838244058185752) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 123152819290188) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 891787497707962376) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730837) (lf 117660831105100) (lf 8560181064089500958776) (lf 121508719730837)) (node (lf 8486466154191170060422) (lf 8265069172313467502620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 860285394758287372) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 747674506507878412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 6936804511016068513804) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 1008923970718318659) (lf 7748542341442337062972) (lf 1564833)) (node (lf 15638012041) (lf 100060658843694) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 860278798225293332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370119) (lf 3391869) (lf 8707664924895688933396) (lf 110511187370119)) (node (lf 12550758539) (lf 102258876825616) (lf 12550758539) (lf 12550758539)) (node (lf 6241804357) (lf 8265042165009354391606) (lf 6241804357) (lf 6241804357)) (node (lf 16577650871) (lf 882798991828877354) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 990895278289027108) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1134990677302951960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 123152819290176) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 990902975072010314) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 102265520652346) (lf 7453367404769078444074) (lf 3959660571)) (node (lf 516151) (lf 927827290380156956) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 9298276023513268551766) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 7748434226463977652232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3342675) (lf 7748515293456293724172) (lf 1089541)) (node (lf 6509830169) (lf 1117015863829921888) (lf 8560199085085080240196) (lf 6509830169)) (node (lf 1053955576127045770) (lf 123151745286190) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 990896931314827284) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 113260637044803) (lf 7305793440084505690132) (lf 11476770955)) (node (lf 61026049810447) (lf 1008916274136809488) (lf 61026049810447) (lf 61026049810447)) (node (lf 999917328870719638) (lf 963872580610555962) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615731) (lf 909832140035276850) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657349) (lf 85767007526940) (lf 990907372917112868) (lf 86321931657349)) (node (lf 16711622839) (lf 9297996766251510611992) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 8043744296414825070664) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034785) (lf 6124949611188743929864) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 5100797987) (lf 8117450195821876772914) (lf 1286173)) (node (lf 1663171) (lf 8264979100320919928860) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 860278797419986952) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 8117414143935113560072) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8707908114877520871436) (lf 13221666949)) (node (lf 160531180961796) (lf 927825091356721168) (lf 8707908146763358076998) (lf 160531180961796)) (node (lf 1695823) (lf 138546787221550) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 122608700391460) (lf 2023667) (lf 2023667))) (node (node (lf 9887797112474236461060) (lf 113260637044752) (lf 8560235087493820203028) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 1117010363385823248) (lf 16308953267) (lf 16308953267)) (node (lf 991305) (lf 7896134307331279798330) (lf 991305) (lf 991305)) (node (lf 16846119099) (lf 1044940129259290680) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 7748461264554416341030) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9150485864056349065240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 981897974504865868) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 138551552344128) (lf 7748479288848530505784) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 900805694897848348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 990866691188293640) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 8560280116893024223240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 7453232284685629177876) (lf 11208417415)) (node (lf 1515687) (lf 102258474074128) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 1135043453861691438) (lf 1728595) (lf 1728595)) (node (lf 138555110080740) (lf 882796790993641510) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10035172900632860393480) (lf 837759151089598488) (lf 882803388063301668) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 8043483061248158040088) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 113254932774976) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050813) (lf 945863680263340100) (lf 17249050813) (lf 17249050813))) (node (node (lf 84122774184073) (lf 10939662382) (lf 8560199068592405823526) (lf 84122774184073)) (node (lf 1423205656265465914) (lf 9150548914451132366872) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925349) (lf 138546787516492) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 1044909887320260616) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939732) (lf 10939662412) (lf 8707773031077955321912) (lf 8117414157133615939732)) (node (lf 57729259987013) (lf 8043744272225569259548) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 882782499154460684) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473729) (lf 891789696731217932) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 7748461250260765179916) (lf 1335429)) (node (lf 1826971) (lf 1117010366271782998) (lf 8117513251714218213436) (lf 1826971)) (node (lf 43435877294091) (lf 1116992771199516718) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429788191944845590604) (lf 801722103908155412) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13490004101) (lf 3539325) (lf 7453313349478921994260) (lf 13490004101)) (node (lf 1548459) (lf 1116994970222805008) (lf 1548459) (lf 1548459)) (node (lf 761877) (lf 963870381587398710) (lf 761877) (lf 761877)) (node (lf 66528440295481) (lf 909820589593149482) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 909834881834975268) (lf 14161240211)) (node (lf 35737953558553) (lf 819738700165857304) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 138546787516480) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 1062960569982378058) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 102265520750650) (lf 6936804531906789441586) (lf 6107389979)) (node (lf 35738222010401) (lf 1116978477548290076) (lf 35738222010401) (lf 35738222010401)) (node (lf 6778560549) (lf 9298276029010826690656) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 6936804508817045258248) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 7453376395475658784780) (lf 4630585349)) (node (lf 10805813401) (lf 136350381572208) (lf 8707809066472044118084) (lf 10805813401)) (node (lf 59928551710789) (lf 109956263641134) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 1062954525352886292) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 107212584452112) (lf 8560172037099036901396) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 117653516156944) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794711) (lf 1135009369000771642) (lf 794711) (lf 794711)) (node (lf 8255332443) (lf 1062954527366152242) (lf 8255332443) (lf 8255332443))) (node (node (lf 702645114753925252) (lf 927831143905607708) (lf 1062970465587003428) (lf 702645114753925252)) (node (lf 16711622809) (lf 963853888912883736) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 9298122893429356281928) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657838145) (lf 7231754255613330292744) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143888187405) (lf 113260637044800) (lf 7748524321546269409330) (lf 18143888187405)) (node (lf 6778593349) (lf 85767007764508) (lf 6778593349) (lf 6778593349)) (node (lf 15638257863) (lf 860290892048072712) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7453367386077380771848) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 828743699055018004) (lf 1543577607)) (node (lf 1315106069256880132) (lf 83570400100368) (lf 8707854105766852788298) (lf 1315106069256880132)) (node (lf 16040714443) (lf 1008923970718318638) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 111057050353700) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 119857706909712) (lf 828753594659684388) (lf 1171471)) (node (lf 1515699) (lf 123152819290128) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 9150566947541339553850) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 891817742196850748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 10939269166) (lf 8117414160427787976742) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 981868287690899480) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821469) (lf 981902372551442508) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 8559955857719852957704) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 981894683016511560) (lf 7305793459875714990136) (lf 121506572230797)) (node (lf 127007486189767) (lf 963856087936237596) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 1062924286098661384) (lf 15638257865) (lf 15638257865)) (node (lf 3359035) (lf 6789068428839538032652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3441009) (lf 7231889370199221420052) (lf 1122313)) (node (lf 1515657) (lf 117653515911184) (lf 1515657) (lf 1515657)) (node (lf 63227757748243) (lf 7600896327959819272246) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 909832139229970470) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971768328) (lf 83567380529176) (lf 846777889042399268) (lf 1224996691971768328)) (node (lf 65424633258023) (lf 9297861658262689251352) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 7516815424) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980353213) (lf 1062957277017636932) (lf 16980353213) (lf 16980353213))) (node (node (lf 101715631349909) (lf 138549404860462) (lf 6936777505910978658346) (lf 101715631349909)) (node (lf 12685107357) (lf 9150566928849641881624) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 9150548944137946316878) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 7305658325498614562824) (lf 3391763) (lf 3391763))) (node (node (lf 270363) (lf 138549404860492) (lf 8560280143281303289912) (lf 270363)) (node (lf 57729259986953) (lf 8265123215508996046876) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 909832137485139980) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1044912086343516172) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7453232280287582666764) (lf 90117)) (node (lf 778267) (lf 113262784806990) (lf 7748515319844572790844) (lf 778267)) (node (lf 13490512069) (lf 9298167905236374257692) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 1044940126306500620) (lf 15772246187) (lf 15772246187))) (node (node (lf 9739988966106397196292) (lf 3252619) (lf 6936777493816350752788) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 138546786975760) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 100060658925622) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 990883183862710310) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 83567984533528) (lf 990893079265738788) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 83567984361496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1117005965339246656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 945864779774967878) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278484) (lf 107214598144054) (lf 8117396148228301717546) (lf 828750302635278484)) (node (lf 1548445) (lf 1134990677303492632) (lf 1548445) (lf 1548445)) (node (lf 1925315) (lf 9150593980134220103758) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 7231889363602151653384) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3359055) (lf 7305757406889440149516) (lf 1597575)) (node (lf 1318945) (lf 119857707090010) (lf 8707908141265799938108) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 1008908577555300398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 882786897200971796) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3473791) (lf 7231970434992514236436) (lf 2885787659)) (node (lf 1548429) (lf 7516717072) (lf 1548429) (lf 1548429)) (node (lf 7986667591) (lf 9150512902146787754038) (lf 7986667591) (lf 7986667591)) (node (lf 13872528070710259417144) (lf 828760194346844210) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946329107) (lf 837759151358033948) (lf 909835981346619428) (lf 1946329107)) (node (lf 1405189058732695606) (lf 837753097870065688) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332555702301) (lf 1008916274136842312) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445859000902036996286) (lf 1062964968028889170) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 7748479285549995622450) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 819740899189112860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 127556167467103) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 8117396129536604045320) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8117477196528920117260) (lf 4630683653)) (node (lf 303139) (lf 702645106632753168) (lf 8560199086184591867974) (lf 303139)) (node (lf 59929625468997) (lf 1135017065582231598) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 105015306240036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559947) (lf 102265520603152) (lf 8560181044298291658772) (lf 15944059559947)) (node (lf 11289668611578869858322) (lf 963883575726948368) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510272537) (lf 9298059835337991585850) (lf 6510272537) (lf 6510272537)) (node (lf 16980599019) (lf 891817741928415288) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 981891931620196380) (lf 6936777503711955402790) (lf 5838659603)) (node (lf 67624059232307) (lf 1134990677303099416) (lf 67624059232307) (lf 67624059232307)) (node (lf 138553499295900) (lf 1008916275210747976) (lf 138553499295900) (lf 138553499295900)) (node (lf 3162371) (lf 8559919828922833928200) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 119859854393408) (lf 8707773027779420438578) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 1116978477548437532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 891817738707189768) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 8560181037701221892104) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 990873288056274964) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 837755296490422288) (lf 8707908158857985982556) (lf 10847144912193109418018)) (node (lf 15101190345) (lf 119854284357678) (lf 15101190345) (lf 15101190345)) (node (lf 16980582643) (lf 127556167467044) (lf 16980582643) (lf 16980582643))) (node (node (lf 3154239495) (lf 136350381572112) (lf 1062940778772611108) (lf 3154239495)) (node (lf 1515669) (lf 702645107840745496) (lf 1515669) (lf 1515669)) (node (lf 104576584825608357357961290) (lf 109956263641152) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050138345532) (lf 1062954528037240892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677893641) (lf 13086851118) (lf 8117450189224807006246) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 7896134288639582126104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 1008926169741606988) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 828737101985251336) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 1117002671837872200) (lf 8707746009480191049784) (lf 121506840682637)) (node (lf 8486466157489772093634) (lf 1134992876326453276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 860278797688422412) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 7748299120674179547148) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 6936777489418304241676) (lf 90119)) (node (lf 1319067) (lf 981902377450422358) (lf 7453376421863937851452) (lf 1319067)) (node (lf 15638012101) (lf 837769590141796398) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 1062926485121916940) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9740205143287027277830) (lf 3187075) (lf 7748434233061047418900) (lf 9740205143287027277830)) (node (lf 10994736881380318601250) (lf 100060658843664) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 761939) (lf 1116992771199598646) (lf 761939) (lf 761939)) (node (lf 16577880247) (lf 860288695306485802) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 891816085010481188) (lf 10134659219)) (node (lf 135801968418967) (lf 1008889885857529880) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 1117010363385823296) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1044943972181205062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 8560136020396645777450) (lf 1269787)) (node (lf 1564735) (lf 85766202310684) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 9150593984532266614870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 6936777487219280986120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3539279) (lf 8707709956493916209164) (lf 1335443)) (node (lf 6509830173) (lf 1135026965952036954) (lf 8707755023276515573828) (lf 6509830173)) (node (lf 129206509461643) (lf 109955995140142) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 909808494965243924) (lf 7584210991) (lf 7584210991))) (node (node (lf 80396297311661228071944203) (lf 10939293742) (lf 8117414150532183326740) (lf 80396297311661228071944203)) (node (lf 129754989936780) (lf 927851479636181008) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804116164759) (lf 900822184887844922) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249018041) (lf 1004410480989077554) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657363) (lf 107212853215260) (lf 990902974870536228) (lf 86321931657363)) (node (lf 12416639129) (lf 8043618169236979400728) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 7896134315027861192776) (lf 8389369885) (lf 8389369885)) (node (lf 8658067553) (lf 1062977068226936936) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 7305793456577180106802) (lf 14698111115)) (node (lf 680003) (lf 837755296893321244) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 666607518017028104) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 7305757404690416893960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8707809035685718540300) (lf 13221568645)) (node (lf 1368227) (lf 83567178874896) (lf 8707809067571555745862) (lf 1368227)) (node (lf 12249124504285601153092) (lf 123151745384494) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332435) (lf 103360468844580) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887797105876965343236) (lf 109964249595920) (lf 8560199058696801173524) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 1135020364117164048) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 794697) (lf 102262098198586) (lf 794697) (lf 794697)) (node (lf 16846315707) (lf 945857083193573432) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 107212853608476) (lf 6936804525309719674918) (lf 12282175639)) (node (lf 67623924949035) (lf 8043681219631762702360) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1135017065582559304) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 6789068426640514777096) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 13087146048) (lf 7231970454783723536440) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 7896107269240841109532) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 945860934235734024) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 8707773004689676255240) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3539307) (lf 6936723450620822208532) (lf 13355786375)) (node (lf 15503646887) (lf 1008892084880637968) (lf 15503646887) (lf 15503646887)) (node (lf 1835214) (lf 1135030259721961518) (lf 1835214) (lf 1835214)) (node (lf 2072825) (lf 860285396503117862) (lf 2072825) (lf 2072825))) (node (node (lf 113259295359110) (lf 89620398587928) (lf 1044928579017981988) (lf 113259295359110)) (node (lf 31339772796967) (lf 7379400274593406222360) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 109958679560256) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 909834889686761540) (lf 16980598973) (lf 16980598973))) (node (node (lf 3825475609) (lf 123156241842222) (lf 8117459196424061763622) (lf 3825475609)) (node (lf 68723570860061) (lf 8043744270026546003992) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 1117015860944044108) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 909801896485879816) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 119859854393420) (lf 8707755016679445807160) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 927827292662120476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 860288693293219852) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 828739301008506892) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 7231952416195958210572) (lf 1106053)) (node (lf 1269911) (lf 1008923977362178134) (lf 8117477222917199183932) (lf 1269911)) (node (lf 1044945627757707400) (lf 963870381587218478) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408036) (lf 860280997248581652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490004103) (lf 3416479) (lf 6936804515414115024916) (lf 13490004103)) (node (lf 15772115115) (lf 900822184887795728) (lf 15772115115) (lf 15772115115)) (node (lf 6241804309) (lf 900819988549009462) (lf 6241804309) (lf 6241804309)) (node (lf 9150697582724241866934) (lf 891817740988891178) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 89620399128600) (lf 1044938474622779428) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 6863008534118911098904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1117015860944044096) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 1044946177043005514) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 107214866481210) (lf 8560172049193664806954) (lf 6107144219)) (node (lf 516143) (lf 963856087935991836) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 9150593986731289870426) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 8117369107938839773192) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8117450174931155845132) (lf 872488965)) (node (lf 4362346513) (lf 1117015865977405536) (lf 8707773037675025088580) (lf 4362346513)) (node (lf 1053962173196812426) (lf 7516717102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 990873288258060308) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 10939662403) (lf 7453367392674450538516) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 109958679560208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553951382) (lf 1008908577555349562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 909824987639660594) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537345173) (lf 89620667269148) (lf 1044950569250865188) (lf 10537345173)) (node (lf 136901614297241) (lf 900803493190172696) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890977949) (lf 8265105225299742343240) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 6567671468958578475016) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 10939367488) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 1728707) (lf 837755300114546716) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 860280996443275272) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 8560136001704948105224) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 747678904554389524) (lf 882786900221427845)) (node (lf 160535408844834) (lf 963853888912556048) (lf 8560235117180634153034) (lf 160535408844834)) (node (lf 12322920488879339945998) (lf 963883575726948398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056435) (lf 108864469516324) (lf 2056435) (lf 2056435))) (node (node (lf 10537246859) (lf 113262784528400) (lf 8707809040083765051412) (lf 10537246859)) (node (lf 12550824083) (lf 1135024762163740688) (lf 12550824083) (lf 12550824083)) (node (lf 598041) (lf 927843785336537146) (lf 598041) (lf 598041)) (node (lf 2072701) (lf 1062954527768805432) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 7231970444888118886438) (lf 12282159239)) (node (lf 103916399648923) (lf 9298059816646293913624) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1008919572671742028) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7453151213295266594824) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 109962102145096) (lf 8117414170323392626744) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 9150485866255372320796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 1044940126038065160) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 8707908112678497615880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8707610881700160389140) (lf 13355901063)) (node (lf 1368201) (lf 4295344144) (lf 1368201) (lf 1368201)) (node (lf 6107619411) (lf 837769590544482358) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 882810541465698342) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 878304192119652376) (lf 909824986230177828) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 8264843990133075312664) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733373595) (lf 117653516156992) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 990899676537126980) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715094462613) (lf 136347495284771) (lf 8707773021182350671910) (lf 101715094462613)) (node (lf 1423205656064114716) (lf 9298122867041077215256) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990885) (lf 1135043453861691468) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1062924286098178056) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 13087146060) (lf 8117513249515194957880) (lf 8117414157133615939724)) (node (lf 40136939708425) (lf 8265105201110486532124) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 891817738975625228) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 909804095509135372) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 8117396131735627300876) (lf 1597573)) (node (lf 1237135) (lf 1117010368419266646) (lf 8560235109484052758588) (lf 1237135)) (node (lf 58829174300683) (lf 102258876825646) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788193594314358860) (lf 828743701672427540) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13490135177) (lf 3359103) (lf 7748461254658811691028) (lf 13490135177)) (node (lf 1400973) (lf 1135009369000722448) (lf 1400973) (lf 1400973)) (node (lf 565269) (lf 1008906378532192310) (lf 565269) (lf 565269)) (node (lf 8121147449) (lf 945860936517435434) (lf 8121147449) (lf 8121147449))) (node (node (lf 14161436819) (lf 1134996726496591896) (lf 945863679390810148) (lf 14161436819)) (node (lf 66524816023607) (lf 7600878297068635340824) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 1135043453861691456) (lf 6510321741) (lf 6510321741)) (node (lf 2023663) (lf 990907373118521426) (lf 2023663) (lf 2023663))) (node (node (lf 85232590957988797898440714) (lf 107214866579514) (lf 7231952437086679138354) (lf 85232590957988797898440714)) (node (lf 70922862567481) (lf 1134992876326207516) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906709733) (lf 1135043453861691504) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 7231952413996934955016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8117459182130410602508) (lf 1409392645)) (node (lf 15100813469) (lf 136352529055856) (lf 8560280149878373056580) (lf 15100813469)) (node (lf 42336231399437) (lf 963880277192015918) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 1062930883168428052) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 89620666875920) (lf 8707745989688981749780) (lf 13624369291)) (node (lf 1466419) (lf 123151745384464) (lf 1466419) (lf 1466419)) (node (lf 712777) (lf 900822185156345914) (lf 712777) (lf 712777)) (node (lf 8255332411) (lf 860290895269298232) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 927848736091652124) (lf 1062977062656868388) (lf 1237015)) (node (lf 16711622809) (lf 981868287690801176) (lf 16711622809) (lf 16711622809)) (node (lf 123160135155868) (lf 8265123239698251857992) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050873) (lf 7305541231908302716936) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477269) (lf 113262784528448) (lf 8117459203021131530290) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 927827290380304412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 846751503112175624) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7748515291257270468616) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 846758097832935444) (lf 2617319431)) (node (lf 1368103) (lf 1116976278524854288) (lf 8707908148962381332554) (lf 1368103)) (node (lf 13893197967) (lf 117655261069358) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 115461539381284) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 119859854393360) (lf 846767993437601828) (lf 1140973579)) (node (lf 1548467) (lf 1117015860944044048) (lf 1548467) (lf 1548467)) (node (lf 8120770585) (lf 9150593969139103825978) (lf 8120770585) (lf 8120770585)) (node (lf 14020102025499227553884) (lf 891816086688284732) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 4496818222) (lf 8707709970787567370278) (lf 1253401)) (node (lf 7010609527555859234970) (lf 1008889885857775640) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 1008923970718318668) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 8707529810309797806088) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730843) (lf 1008916278633300040) (lf 7453367412465659838520) (lf 121508719730843)) (node (lf 113812943986823) (lf 981870486714155036) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016101) (lf 860268902083624972) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 6936642381429482881036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 7305676346494193844244) (lf 13745036271623)) (node (lf 1908921) (lf 119852807602192) (lf 1908921) (lf 1908921)) (node (lf 102158438020456222074355730) (lf 8043618185729653817398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 909818390569893926) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 107212584779800) (lf 882806686598234148) (lf 1204243)) (node (lf 65424633258007) (lf 819738698689396760) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 136347495530560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 1062957271447494724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094446217) (lf 837769597188259894) (lf 7231925411090868355114) (lf 101715094446217)) (node (lf 16980091067) (lf 1008889886931681304) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9298122896727891165262) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7453232278088559411208) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 138551552344140) (lf 8707854095871248138296) (lf 270351)) (node (lf 7047028805) (lf 9150566931048665137180) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 909804096918732812) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 1062926485121433612) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7748380185467472363532) (lf 155653)) (node (lf 516111) (lf 1117005970372755534) (lf 8117450201319434911804) (lf 516111)) (node (lf 128106595147973) (lf 1116978477548830748) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1044912086343999500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 7231925398996240449556) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 837769590141796368) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 927841584031465526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 1044940128051331110) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 107212584878104) (lf 1044936275599491108) (lf 3422773267)) (node (lf 135802102669463) (lf 927825091356901400) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1135020364117164096) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 990900782491205702) (lf 1007711) (lf 1007711))) (node (node (lf 828746454143238280) (lf 927841589735833654) (lf 8560118005998136262698) (lf 828746454143238280)) (node (lf 2072765) (lf 9298275989428408090648) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 9298167932724164952142) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 8117333079141820743688) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3408207) (lf 7453331359479384997900) (lf 1204363)) (node (lf 2214830105) (lf 119859854573658) (lf 7453376426261984362564) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 102262098051118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 891817739512496148) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 3506559) (lf 7305757411287486660628) (lf 5033271307)) (node (lf 1941693) (lf 136347495432208) (lf 1941693) (lf 1941693)) (node (lf 103367511432038389123694614) (lf 9150593966940080570422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130793) (lf 882803388063408178) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946361877) (lf 878304192388087836) (lf 990900775847247908) (lf 1946361877)) (node (lf 1405189058262908952) (lf 7379535382582227583000) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725987057693) (lf 109958679593032) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 1044956072647655516) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 102265521045562) (lf 8117414167024857743410) (lf 12550627475)) (node (lf 565315) (lf 7600878299267658596380) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 860264503768612872) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 8560117987306438590472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 8560199054298754662412) (lf 4630814725)) (node (lf 319523) (lf 83565970915344) (lf 8707773038774536716358) (lf 319523)) (node (lf 51132458639373) (lf 113254932774958) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 97862910623780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42332338626571) (lf 10939269136) (lf 8707754996888236507156) (lf 42332338626571)) (node (lf 11289920815357227327522) (lf 981897974504865808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120885321) (lf 927843783054819386) (lf 8120885321) (lf 8120885321)) (node (lf 16980599003) (lf 909832140437930040) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1008895937198424092) (lf 7231925408891845099558) (lf 5838921751)) (node (lf 33539064422427) (lf 900803493458673688) (lf 33539064422427) (lf 33539064422427)) (node (lf 794719) (lf 9150593976835685220424) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 8707493781512778776584) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 123156241842240) (lf 8560235103986494619698) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 1134992876326354972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 891787499385962504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 8707754990291166740488) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 1044916484390027284) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 85766202163216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15034073288) (lf 1117012562409111598) (lf 15034073288) (lf 15034073288)) (node (lf 2040051) (lf 129755190755364) (lf 2040051) (lf 2040051))) (node (node (lf 5301985295) (lf 136352529055760) (lf 846770192460890148) (lf 5301985295)) (node (lf 1548437) (lf 6715317487938654404632) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357961242) (lf 963880277192015936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498287898684) (lf 1062952873400983612) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 3825410069) (lf 117660831105070) (lf 8560172046994641551398) (lf 3825410069)) (node (lf 1548349) (lf 927825093638864920) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1117012562409111628) (lf 876647) (lf 876647)) (node (lf 3522827) (lf 846751500763168776) (lf 3522827) (lf 3522827))) (node (node (lf 103914386137229) (lf 1135017070347386952) (lf 7748524324844804292664) (lf 103914386137229)) (node (lf 7896134315035445444742) (lf 7896134290838605381660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 860280996711710732) (lf 8255283307) (lf 8255283307)) (node (lf 3244349) (lf 8559955859918876213260) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 7231925394598193938444) (lf 155655)) (node (lf 1319063) (lf 981902379597906006) (lf 8117459208518689669180) (lf 1319063)) (node (lf 13490495625) (lf 100059853537326) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 105013292859412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9740205143287027277828) (lf 3219847) (lf 8117369114535909539860) (lf 9740205143287027277828)) (node (lf 10994736874783047434250) (lf 100063074762768) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 680005) (lf 1135007169977516086) (lf 680005) (lf 680005)) (node (lf 16577781975) (lf 846770194809847850) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 981891931351760920) (lf 909830483788398628) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 83570400280600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1135024762163740736) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1062958376529264710) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 1116999922186387510) (lf 8707709972986590625834) (lf 1946378259)) (node (lf 532543) (lf 900805692213280796) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 9298167937122211463254) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7231925392399170682888) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3195219) (lf 7305793435686459179020) (lf 1597587)) (node (lf 2214797329) (lf 123156241973344) (lf 7748542345840383574084) (lf 2214797329)) (node (lf 1053962173398212802) (lf 5100797998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 945860935041040404) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 10939293760) (lf 8560136008302017871892) (lf 9597722763)) (node (lf 25841409253391) (lf 963880277192015888) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 102259682181178) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 891817741525762098) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268876947) (lf 900809546141335580) (lf 1044946171204288548) (lf 10268876947)) (node (lf 16711622839) (lf 837753101091291160) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 8043708267617806041160) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 5460866824533992112136) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 109962102112320) (lf 7453367409167124955186) (lf 14698373275)) (node (lf 1614019) (lf 7379535384781250838556) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 105012487553032) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 7453331357280361742344) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 8560280119092047478796) (lf 10000375941)) (node (lf 1400995) (lf 900803493189845008) (lf 8560280150977884684358) (lf 1400995)) (node (lf 12249052438445024641036) (lf 7516815406) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 107764957872164) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474236461066) (lf 10939367440) (lf 8707773011286746021908) (lf 9887797112474236461066)) (node (lf 12550856883) (lf 981902372551442448) (lf 12550856883) (lf 12550856883)) (node (lf 991329) (lf 1116994970222952506) (lf 991329) (lf 991329)) (node (lf 16846250203) (lf 990896933730746424) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 1116982328255512604) (lf 7231952430489609371686) (lf 14429659287)) (node (lf 67623924883483) (lf 8265042148516679974936) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 9298276015816687157320) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 6936642379230459625480) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 136350381572160) (lf 7305757431078695960632) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848834) (lf 8043681221830785957916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 945830694914506760) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 8117513223126915891208) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 7231871355800711905300) (lf 11208351879)) (node (lf 15503515783) (lf 1116978477548142608) (lf 15503515783) (lf 15503515783)) (node (lf 15034073288) (lf 136347495825454) (lf 15034073288) (lf 15034073288)) (node (lf 2040037) (lf 860288695038050342) (lf 2040037) (lf 2040037))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 828760191729549348) (lf 9346855575561)) (node (lf 31339772796951) (lf 702645109854011416) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139091) (lf 1117002666804314176) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050861) (lf 909834883244310596) (lf 17249050861) (lf 17249050861))) (node (node (lf 3825410057) (lf 123151745310766) (lf 8707755006783841157158) (lf 3825410057)) (node (lf 68723839311901) (lf 8265105198911463276568) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 1135030259721961548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 945830694041714696) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 123156241842252) (lf 8117477220718175928376) (lf 6936696433977169445004)) (node (lf 1646665) (lf 9150512887853136592924) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 860290892316508172) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 846753699786424332) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 7305739392490930634764) (lf 1138821)) (node (lf 1269903) (lf 117658683834454) (lf 8560199080687033729084) (lf 1269903)) (node (lf 1663051) (lf 1008906378532012078) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 801722101760671764) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268778629) (lf 3473789) (lf 7231952420594004721684) (lf 10268778629)) (node (lf 15771984011) (lf 102259682131984) (lf 15771984011) (lf 15771984011)) (node (lf 5570600981) (lf 9150485880549023481910) (lf 5570600981) (lf 5570600981)) (node (lf 2039929) (lf 891806191083634730) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 107212585173016) (lf 1062952873400696868) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 819738699360550936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 1135030259721961536) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 1044946171204460618) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 900822190994817082) (lf 8560280135584721895466) (lf 3959644179)) (node (lf 1564859) (lf 1008892084880785436) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 9298167939321234718810) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 8560090965708674318344) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 8560172032700990390284) (lf 1409359877)) (node (lf 6509830161) (lf 1135030262339436640) (lf 8117513256112264724548) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 136347495432238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 1044940126843371540) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476787339) (lf 138549404860483) (lf 7748515297854340235284) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1117002666804314128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 102262098100282) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 945860937054306354) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876933) (lf 85767007789084) (lf 1062964968028782628) (lf 10268876933)) (node (lf 1515673) (lf 83567984508952) (lf 1515673) (lf 1515673)) (node (lf 139103053766813) (lf 963880278936961096) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 6789032397843495747592) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537051025429) (lf 5100822592) (lf 8707746006181656166450) (lf 33537051025429)) (node (lf 1613893) (lf 9150422815860589019164) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 860285394489851912) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 8707709954294892953608) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3514795) (lf 765693303332306964) (lf 1105927)) (node (lf 1315106069256880132) (lf 981868287690473488) (lf 8707809069770579001418) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 1117005965339246638) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990867) (lf 108858027065380) (lf 1990867) (lf 1990867))) (node (node (lf 10537246853) (lf 117658683621392) (lf 8560280123490093989908) (lf 10537246853)) (node (lf 16308986035) (lf 1008926169741606928) (lf 16308986035) (lf 16308986035)) (node (lf 991257) (lf 9150512904345811009594) (lf 991257) (lf 991257)) (node (lf 68727732019261) (lf 882810542942093372) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642887) (lf 100066497314862) (lf 7305757421183091310630) (lf 14429642887)) (node (lf 102816351084699) (lf 927825091357147160) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1117005965339246668) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7748299118475156291592) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 109964249628744) (lf 8560136028093227171896) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 9298059818845317169180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 1044909887320743944) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211577) (lf 666609713080860684) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 6567806583544469602324) (lf 13356032135)) (node (lf 1908903) (lf 109955994992656) (lf 1908903) (lf 1908903)) (node (lf 7718232147) (lf 7379535399074901999670) (lf 7718232147) (lf 7718232147)) (node (lf 8121147479) (lf 882796792805621798) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 83567178965016) (lf 945853783786012708) (lf 1224996691971784716)) (node (lf 65424767508503) (lf 702645112269930520) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003407855819) (lf 119852807848000) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980484317) (lf 1044942878508122180) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462601) (lf 136350381572142) (lf 8560280133385698639910) (lf 101715094462601)) (node (lf 1423205656265465884) (lf 8265123213309972791320) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1876163) (lf 8043744299713359953998) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 6789149491433807593480) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 136350381572172) (lf 8560235107285029503032) (lf 8117414155484147122316)) (node (lf 7047028807) (lf 963856089681149980) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 945832893064970252) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 8560117989505461846028) (lf 1138823)) (node (lf 1564823) (lf 1135024764781297750) (lf 8707809062073997606972) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 900822184887795758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980484331) (lf 860290892853379092) (lf 16980484331) (lf 16980484331))) (node (node (lf 900803497552822404) (lf 3383707) (lf 8117396136133673811988) (lf 900803497552822404)) (node (lf 1941675) (lf 109955995140112) (lf 1941675) (lf 1941675)) (node (lf 6241689621) (lf 1116992771199696950) (lf 6241689621) (lf 6241689621)) (node (lf 8658034793) (lf 990885382885965866) (lf 8658034793) (lf 8658034793))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 990899676335603748) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8264961083723387158552) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 927851479636213832) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 1044950575089516626) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 8560118010396182773810) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 6863008536317934354460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908965) (lf 105013293342740) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 7305739390291907379208) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8560181039900245147660) (lf 2483134469)) (node (lf 15100813465) (lf 138549404860528) (lf 8707854102468317904964) (lf 15100813465)) (node (lf 59929625469003) (lf 1008916274136809518) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 105014500835364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 107212852920336) (lf 7453376399873705295892) (lf 13624500363)) (node (lf 32439284424723) (lf 7516815376) (lf 32439284424723) (lf 32439284424723)) (node (lf 991319) (lf 7896107285733515526202) (lf 991319) (lf 991319)) (node (lf 8255266875) (lf 882806686598291512) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691192343) (lf 963859940924637212) (lf 6936741474914936373286) (lf 3691192343)) (node (lf 1531963) (lf 1008889885857677336) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 981894677446475848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 7453115184498247565320) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537050976269) (lf 117658683621440) (lf 8707755013380910923826) (lf 33537050976269)) (node (lf 125907571875973) (lf 963856087936139292) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 882780298319224840) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 8117450172732132589576) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 882786895388770324) (lf 4764803079)) (node (lf 30239724199943) (lf 1134990677302771728) (lf 8560280157574954451026) (lf 30239724199943)) (node (lf 16040714439) (lf 1117010363385823278) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 115455096930340) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 123156241842192) (lf 882796790993436708) (lf 1140973575)) (node (lf 1466517) (lf 1135030259721961488) (lf 1466517) (lf 1466517)) (node (lf 12691900407449786056728) (lf 9298167921729048674362) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 14020102025499227553852) (lf 909832140706365500) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31337759301641) (lf 13086752814) (lf 7305793449980110340134) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 83570400526360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 117655261069388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 747672307484622856) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1008916280780783688) (lf 7748515317645549535288) (lf 88521223348365)) (node (lf 127008023060679) (lf 1008892084881031196) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 666609717040283660) (lf 15638241481) (lf 15638241481)) (node (lf 3473723) (lf 7231790286609372577804) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 7453250299084138692628) (lf 13745036271621)) (node (lf 1908873) (lf 123151745138704) (lf 1908873) (lf 1908873)) (node (lf 133605361377491) (lf 9150422830154240180278) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 945860936248999974) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 900827138058944536) (lf 891813885987192868) (lf 1543675923)) (node (lf 65424633159703) (lf 837753097467314200) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 138546787221568) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 909835989198389318) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349897) (lf 100066497396790) (lf 6936804527508742930474) (lf 101715631349897)) (node (lf 12685107357) (lf 9150593950447406153752) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 8265123242996786741326) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 8707610875103090622472) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 963883583041880142) (lf 8707908139066776682552) (lf 778273)) (node (lf 4899512329) (lf 9298140883638609985564) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 945860934504169484) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 6936723446222775697420) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 8707610877302113878028) (lf 286725)) (node (lf 778255) (lf 1135020366734786638) (lf 8560172059089269456956) (lf 778255)) (node (lf 15638012103) (lf 1134992876326748188) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1062926485121654796) (lf 1941613) (lf 1941613))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 7305712375291212873748) (lf 9740205138888510980100)) (node (lf 58827831861259) (lf 100059853537296) (lf 58827831861259) (lf 58827831861259)) (node (lf 1089990970752647314) (lf 1008906378532094006) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 1062954526560845862) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 1062950674377408548) (lf 5570453523)) (node (lf 100617327796375) (lf 963853888912736280) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 981902372551442496) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 990900776048754758) (lf 974959) (lf 974959))) (node (node (lf 828750302635278472) (lf 1008906383028650038) (lf 8707691958588081111082) (lf 828750302635278472)) (node (lf 16980091037) (lf 819740897712652316) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 8265123247394833252438) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 8560054936911655288840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3457359) (lf 7748479264659274694668) (lf 1335435)) (node (lf 2214830097) (lf 1117012567442522202) (lf 8117459212916736180292) (lf 2214830097)) (node (lf 129207314800843) (lf 1116994970222805038) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 891794096455729172) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 3539327) (lf 7453331363877431509012) (lf 2885902347)) (node (lf 1941645) (lf 138546787123216) (lf 1941645) (lf 1941645)) (node (lf 135804116164807) (lf 1116992771199991862) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 882810542271004722) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946329093) (lf 89620667170844) (lf 1044943972181000228) (lf 1946329093)) (node (lf 1405189058732695576) (lf 837753098675372056) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8389369933) (lf 1117002666804346952) (lf 8389369933) (lf 8389369933)) (node (lf 8658067577) (lf 1044956066809110620) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1116994973108994106) (lf 8560136024794692288562) (lf 14698111123)) (node (lf 581699) (lf 819740901605031964) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 630578720997998600) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 8707691939896383438856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 8707773006888699510796) (lf 9463472261)) (node (lf 352291) (lf 819738698689216528) (lf 8117513257211776352326) (lf 352291)) (node (lf 59928551661581) (lf 117653516156974) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 105015708942372) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 13086752784) (lf 7748542319452104507412) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 1008919572671741968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839069209) (lf 963872580610654266) (lf 5839069209) (lf 5839069209)) (node (lf 16980598971) (lf 909828286174543928) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 1008913529384468508) (lf 7453286337776762372134) (lf 10268893331)) (node (lf 67624059232299) (lf 7600959361861928157208) (lf 67624059232299) (lf 67624059232299)) (node (lf 778331) (lf 9298167929425630068808) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 666607514057605128) (lf 3195139) (lf 3195139))) (node (node (lf 85837127537679366701088780) (lf 123158389325888) (lf 8560280139982768406578) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 900805692481929244) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 909832137216704520) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 8117477194329896861704) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1062930883167944724) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 900805692213133328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15034073288) (lf 123152819290158) (lf 15034073288) (lf 15034073288)) (node (lf 2072819) (lf 129749620613156) (lf 2072819) (lf 2072819))) (node (node (lf 13892706443) (lf 138549404860432) (lf 882798990016725028) (lf 13892706443)) (node (lf 103366442500244) (lf 6862891440528599253016) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357895706) (lf 981894675969933376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599021) (lf 891820491177246788) (lf 16980599021) (lf 16980599021))) (node (node (lf 31338296188937) (lf 119857706909742) (lf 8707745999584586399782) (lf 31338296188937)) (node (lf 35738222026781) (lf 9150512885654113337368) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1135026961187029068) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 882780298319003656) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 113262784528460) (lf 8117459206319666413624) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 8043708243428550230044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 765688908842614796) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 8707529812508821061644) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8707664920497642422284) (lf 155659)) (node (lf 1319055) (lf 1008923975214694486) (lf 8560181066288524214332) (lf 1319055)) (node (lf 128106595131529) (lf 900819985864507438) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 81370236092436) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268778631) (lf 3375485) (lf 8560090972305744085012) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 1116992771199516688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 679957) (lf 900819986133090358) (lf 679957) (lf 679957)) (node (lf 16577781943) (lf 882810541734133802) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 945859281344233508) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1116976278525034520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1117012562409111616) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 945866978798223434) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 1135007172595253302) (lf 7305793452179133595690) (lf 1946378251)) (node (lf 516155) (lf 85767007617052) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1117010363386036310) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 7453286321284087955464) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7453367388276404027404) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 123158389456992) (lf 8117477227315245695044) (lf 4362346521)) (node (lf 981897982089117834) (lf 117653516058670) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 945837291984273428) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 10939367491) (lf 8707709960891962720276) (lf 10403029131)) (node (lf 61026049810471) (lf 981894675969933328) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 927843783054721082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 891810589130145842) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 1062960569982205988) (lf 10537312403)) (node (lf 12416639129) (lf 9150422813661565763608) (lf 12416639129) (lf 12416639129)) (node (lf 105181121531399715726917660) (lf 8265069196502723313736) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034801) (lf 630578717038575624) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 109964249595968) (lf 7748515314347014651954) (lf 8043618171440365453450)) (node (lf 1630403) (lf 837755297698627612) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 74773166325768) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7748479262460251439112) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8707854071681992327180) (lf 13221601413)) (node (lf 1466531) (lf 83567984181264) (lf 8707854103567829532742) (lf 1466531)) (node (lf 12249124504285601103884) (lf 136347495530542) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 107758515421220) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474035109892) (lf 13086851088) (lf 8117513229723985657876) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1008923970718318608) (lf 12282388627) (lf 12282388627)) (node (lf 794649) (lf 1135009369000869946) (lf 794649) (lf 794649)) (node (lf 16846250171) (lf 990893079467360312) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 7305739406784581795878) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 900803495874592792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 963883575726948428) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 138549404860480) (lf 7453331383668640809016) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 8265042150715703230492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 990896930509520904) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 8707809033486695284744) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7305658332095684329492) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1134992876326060048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1835208) (lf 138546787516462) (lf 1835208) (lf 1835208)) (node (lf 2072805) (lf 860290894061338662) (lf 2072805) (lf 2072805))) (node (node (lf 18143082815497) (lf 878301993096364056) (lf 846774590507466788) (lf 18143082815497)) (node (lf 65424767508531) (lf 7600761203478323494936) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439131) (lf 1135017065582231616) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050845) (lf 945863686705791044) (lf 17249050845) (lf 17249050845))) (node (node (lf 84626873552489231146975240) (lf 123158389325870) (lf 7748542329347709157414) (lf 84626873552489231146975240)) (node (lf 1423172670715281436) (lf 963853890657894424) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1892581) (lf 136347495825484) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 990866690986508296) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 123158389325900) (lf 8560199078488010473528) (lf 8117288054694580748428)) (node (lf 4899528773) (lf 9298086840443081441308) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 882810539720867852) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 882782497342259212) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 7453313345080875483148) (lf 1204357)) (node (lf 1564827) (lf 117660831318102) (lf 8707773033276978577468) (lf 1564827)) (node (lf 50033081294923) (lf 100063074762798) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 860285395295158292) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 110511187370117) (lf 3506557) (lf 7305739396888977145876) (lf 110511187370117)) (node (lf 1053944578863022218) (lf 981886979388424208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 761925) (lf 9298059833138968330294) (lf 761925) (lf 761925)) (node (lf 8121147497) (lf 909832139498405930) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013756563) (lf 1116982327987077144) (lf 891820483057057828) (lf 12013756563)) (node (lf 1515577) (lf 7379517368183718068248) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 136347495825472) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 1062960575552520266) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 900827140340645946) (lf 8707908131370195288106) (lf 3959644171)) (node (lf 1564855) (lf 85769423536156) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1117015860944175200) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8707664918298619166728) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3293529) (lf 8707745985290935238668) (lf 2483101701)) (node (lf 6510092321) (lf 1135030264486920288) (lf 8560235113882099269700) (lf 6510092321)) (node (lf 51132458688581) (lf 138546787123246) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 1044916484390510612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 89620398407696) (lf 8117450179329202356244) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1135017065582231568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1116994970222854202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 1044940128856637490) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 107212853313564) (lf 1044956066809085988) (lf 10537312389)) (node (lf 2039993) (lf 927825091357048856) (lf 2039993) (lf 2039993)) (node (lf 139103322218653) (lf 9150548940839411433544) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 6936606350433440595976) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537051025421) (lf 13086851136) (lf 7453376416366379712562) (lf 33537051025421)) (node (lf 5167980613) (lf 900805692213428252) (lf 5167980613) (lf 5167980613)) (node (lf 16577798375) (lf 860288693024784392) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 7305793433487435923464) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 801722100888141844) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1008889885857349648) (lf 8560280153176907939914) (lf 1315106069256880132)) (node (lf 13893198023) (lf 1135020364117164078) (lf 13893198023) (lf 13893198023)) (node (lf 1990835) (lf 111063492804644) (lf 1990835) (lf 1990835))) (node (node (lf 85771370446980) (lf 117660831105040) (lf 8707908119275567382548) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 1135026961187029008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967241) (lf 963872582355566650) (lf 8120967241) (lf 8120967241)) (node (lf 70926889492541) (lf 882808887433527356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429905047) (lf 102265520603182) (lf 7748479278952925855782) (lf 14429905047)) (node (lf 138001260109995) (lf 963853888912982040) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 1135020364117164108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 8117233999950018412552) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 963880284506996808) (lf 8707709980683172020280) (lf 103914386186381)) (node (lf 118211393167559) (lf 927827290380402716) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 1062954524547579912) (lf 16712016103) (lf 16712016103)) (node (lf 3277113) (lf 6124985642184786214924) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 6936741465019331723284) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 5100650512) (lf 15637733513) (lf 15637733513)) (node (lf 7718264915) (lf 837769591349788726) (lf 7718264915) (lf 7718264915)) (node (lf 8121147447) (lf 891817740720455718) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784712) (lf 89620398735384) (lf 990889780730806308) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 9150287705672744402968) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 123151745384512) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484285) (lf 1044942872669577284) (lf 16980484285) (lf 16980484285))) (node (node (lf 88520954912905) (lf 136347495456814) (lf 8707908129171172032550) (lf 88520954912905)) (node (lf 1548475) (lf 981868289167409176) (lf 1548475) (lf 1548475)) (node (lf 1876131) (lf 8265105228598277226574) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7231871349203642138632) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615890572) (lf 136352529055820) (lf 8707809059874974351416) (lf 8117414157133615890572)) (node (lf 4899528713) (lf 9150548916650155622428) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 909804095509356556) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 990868890009763852) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 8707691942095406694412) (lf 1204359)) (node (lf 1564815) (lf 1135024766928781398) (lf 8560280145480326545468) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 102259682132014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484325) (lf 846758100181942292) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 3408255) (lf 8560117993903508357140) (lf 1138699)) (node (lf 12684976269) (lf 5100797968) (lf 12684976269) (lf 12684976269)) (node (lf 1761367) (lf 1135007169977614390) (lf 1761367) (lf 1761367)) (node (lf 70926621024313) (lf 1044940128319766570) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1220629) (lf 89620667023388) (lf 1044942872669356068) (lf 1220629)) (node (lf 66524816023577) (lf 819738702581776408) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 963880277192048712) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 1044950569250971730) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 8707691962986127622194) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 819740898383806492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 105014501302310) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 7453313342881852227592) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8707754992490189996044) (lf 4630618117)) (node (lf 123156108116120) (lf 1135043456478969976) (lf 8707908145663846449220) (lf 123156108116120)) (node (lf 51132458688525) (lf 109958679560238) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 105014769303588) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 10939121680) (lf 7748524305053594992660) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 136347495530512) (lf 63225878470707) (lf 63225878470707)) (node (lf 712729) (lf 900822187572265018) (lf 712729) (lf 712729)) (node (lf 8255135803) (lf 882810542673657912) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 7231889380094826070054) (lf 5838675991)) (node (lf 33539064487979) (lf 83570400428056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 9150566955237920948296) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 7748263089678137262088) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 117660831105088) (lf 7748542335944778924082) (lf 51129237020685)) (node (lf 125357748953282) (lf 1008892084880932892) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 882810539452432392) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 8560172030501967134728) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 909808493555646484) (lf 2617368583)) (node (lf 56628540203047) (lf 85764994203664) (lf 8707854110164899299410) (lf 56628540203047)) (node (lf 13893165199) (lf 1135024762163740718) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 120959097602084) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 123158389325840) (lf 909818389160312868) (lf 3154255887)) (node (lf 12685090965) (lf 136347495825424) (lf 12685090965) (lf 12685090965)) (node (lf 1794139) (lf 1135009369001164858) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 909830485197799484) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31338296188949) (lf 109962102112302) (lf 7453367402570055188518) (lf 31338296188949)) (node (lf 9224227824150620029082) (lf 1116976278525280280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1117010363385823308) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 765686706262540296) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 109962102440008) (lf 8117450199120411656248) (lf 103914654638229)) (node (lf 127008023109831) (lf 85769423781916) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016073) (lf 105012755988492) (lf 16712016073) (lf 16712016073)) (node (lf 3506491) (lf 7305577262904345001996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133315338245) (lf 3506545) (lf 8560054943508725055508) (lf 40133315338245)) (node (lf 127555698213000) (lf 7516569616) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410953375891) (lf 9297996782744185028662) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 945847187588923430) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 83567984271384) (lf 909828284765110308) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 83567179055128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 963883575726948416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 909835982755938374) (lf 1056879) (lf 1056879))) (node (node (lf 6789122479188201341064) (lf 107214598045750) (lf 7231952432688632627242) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 9298167903037351002136) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 981897975981359182) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 6789167505832317108232) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 981897981551394894) (lf 7305793462074738245692) (lf 221207)) (node (lf 57729259970569) (lf 1008892085954936860) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 945832893937762316) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 7231871351402665394188) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p37355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c36315839301be0ada985c7290d6a184428a86e10c824c26448889310ed4c1e2a287350aad257e069895f00da00ba982c5970bd2091c0518259051a33543cc530382da058c84a530181520a323e3c88b0f8d06262c586630c4106160c2820d0311122608d848886030e4418052ff8eba1fea96ac38d25a94bf601c83baa5f702cc21752f98346067c21752f78fd64bd644e87baa5e715142ab81c725e3213c3c2c8930f094bbe0a68186a5db1cd42a2862908aa190c975d2bd10454ba636186c10b154b9e0598430a5cb17fc218842d004e1b242c552e3840203d2970c6c50a6a1bea96fc19309cd4b763158642a5b702cc21952d98a8a08dc96a855725af1fcc429c85510a54b5611b83a283ef1afc0cc834e83eb07d410581f690db15b4436861884af164c12b52d38b66018c1e952d1a4e24b3e04392cd8f361d76446875ca597011c06b52c98362137c3698540a58f114423452c58f9a1e72960c8050ff14ad62ba856f08120f9a436c86d11162162129c24304a50966121803d04b14aae2f38614a54f17a430a529d8472060a437c3bb0c321ff63fe87cd910621ba3d7c7cd0f5d1d46400875124d71e8493850eb83ce394602680d690231a440ab83108e8b20443a288178f3249c2403c8110f9b222c3fc47a79022222c3cc4255807e091c2cc82548ef705dc0b882208ecf1a440ab84b28e93224444987708c371e7c439877a8c2f20444458766878f1a94354872287871b1427f40d987620362102c61b0ac2185a085c5e7087a186206cc603017a10c203fc6cf06b901f62b285ce801304340858220800f00c400392a9078e00e401b87cc800f081406f807f00fa038406c83c7000e4a9c00443c1875a0f02004c039006e00d482e8e4d1ca201e40188009000643ac2f492ab0f621edc3a487510f4e201c40b92b5253a437488b83af00ea170c4af80d7004a02cc88c8421084a10f426f911d171a0ebc09c853b05c608f40c38463029a0faa003c3c3000d257e0e881dd01a60884085895e800f00dc01c911f000e4b024afc24b01ae00bc0e8926a800f00e401b803520ba01e40188007222e0ebc203827b12be2e3458081dd01a64b0e9468186a4d7077493552c184ea43723d6c14b065605fa3aac7550f59001e0048007000216cc13283d10f562036425880ca57f1c2c321889b257b227443a52bb91162042402c74510094ad600380010b5e099240fc87d103d081610292a780624aa266ac88b0f5d08161e38039006e08143e6c2a72241081607080df03621f341e392b50c0e00dc102803921ba092c01a905d1c9a01fc01880090006035c95390eb05360a8c01480af016617a495591190f621edc3a48751100e205c94e8421084a445c21e84df0b8644742a082dd05c6199c33586e921e20d6c87d858b067e1814350845d19a94ad601c80370062002400180d721d602cc2f492ab22321edc3a888170842109421e84df223a19bc2a043c7806e00cc01c8fef075a00c495a83c6a56f20bc40952b5806e00cc01c85a51fdd4aae00380030bd20a32951c14d044146462f485e723214a76004800121d316b41e848658e9221923e6c7cd078700c487483c3257543a601c80370062167c95547cd840a00e401b90dd04ea447a3a6c74d0f9920be3a48806840b06c406f807f01c200e401b80310012001c0008205105e16bc13287ab0ea220341e8929d21d60eb406b80b1256a43a294ec039006e00cc0188fef1fe20eb495a482f807200dc018929d105e4abc875c29b21cd20be14d90ea8f4b2054441882e8eb30eb41e245eb8f4e22343e4420581be01fc1038205000e000c00092a30b5e09943d287a70e8a1d2443187b1051a15842f485eb0bda173c2e8872f0c8221d43ac889b0d2e1c2a951c0df00624a8c94e92b725760f0c01c8037006a43c416e905ca57700e401b8031223e4ae61d683c6a56f16742ba8039006e00c400380030002447c153913b0bd20a343d887490f4e09942d99127256b100c1e052b388424a8695087b6a53b00e401b803300624a747f783c31ff14ac630c8811111621b2956c7290c854a9644687a6a547037c03f80e1007200dc0188009000e000c00092ad04ca1e9c3d587490ea21ec4406828907a20cfc95192a5254e4abe2cf83c2a55b00e401b8031000e000c0008565051a1ec43a487a704c20bac955859d255a0f0e1d6840b07854ab613d90faa557447c954c3ad0b4a0f1a953c2a322114a961519112a54700e401b803300624a747f78ff91fe20eb420383c2a5431d4440b529f8f4e22343d8529d9fde167c7fc529b91161e923e5c7cb2533220c3d9529781f24a56428929390fa1dca948c15102aa00ba947c153029e00ba946c149028e00ba945c6c5034613fa944c0df01ed0e861c683a08eaf18ac39a854701be08d42ab884d10a21d643ab883b0ee621ec27380f508821902943c0b5052d4a1626784cd09722dc2941c48b092e4772940c20d042607ca93fd27f23be10ec8f6527f887e11148ed527d96be35ac2618d5ea4f7067c0d18432a4f349e48f8844723b549e6220843b23c549de2239200a4eb092c011857d04dd49ce107821503e549c61218254a4df1c4c386829106c149b6036926b80e20882934c04f078d433e2468497219d499e9329267006600dc7ea5267a4ca3d1c01e8f2ca4cb00d401d80411e5d) (ReplayFast.packedGroup 6 0x4b9610d8186a5bf1b84430884ea5b34db494a80f6a5a301940338220a5671d3c3c65297a52e4db2874c20910b1257e07a86410eef1ddc44048a787ae12d2452c0e101ed19ee1ca867a914701344af48a187624d0a44fc247267506262d0818890df0e9443747578a121d5a44ec2452649226e1fc9328912708ac9794891806e4b42446c38d25b1222e2a39356910f1104988488381524aca43ec393264d21ee1d292fc90e717bc98048558a8e4b7a425c3a721d1095e1218256907f0ec497242c384920b0a128c24304a10e8e1c683a2856f0e4c15b428b848e0a2a147c247051d0a36123828c884b0ea421247f784664a222abc5450aad0f361d383cc87a70e9c1e9430387220c0a133c24504cd098e122826284cb09141324261848a098215cc39305710ace1c982b288430ea421042ff87220bfa15ac39305690a2612382888597092416542c984920b22162c24905890e7e1c6839e873b0e341ce43bb874a0eea1e7c3a7079d0f461d383d087ab0e9c1ea447b875611ea273c54709cd114e2a5845289c7151c27147798fee1de2055c7f701551fd63fb87f48fc31fdc3f047c58fee1f123bbc7f70eed082642a82088f1321543c4482190aa2082414c85510511fa642a883e8eeb21543ba40118fd200423d1c7e90f451db63f4876c8ec71fa43b147cf8fd21f3a3a7c84b0e9d211e4258846906f212c41b476b90961daa435c87d10f5209e43e88268f8321f43e04833910e20ca084c893021121864498890907b224c41e481d912620723edc8930fb51e5644e87948ea722743a9483b913a20ea411c89d10451f6644e87d8833721cc0cd484590e6211241ac87310691f9e43987e68faf21cc3eb4815910620523f2c8830fc91da644187688fab22343ea479391161e4a3a1c88b0e851c2e451870a90bf229c385485b913e1c2a42cc8a50e151e5e450870a8f2b226c38545f190d617c22b6c85b0ad91e4e42c856c8f2321842b6478d90be15b2104c79504111e063c982088ef31e5c10447658f2208223a9c78d0411066e3c0819a82131de408440ab8eca02aa008c75300211d3e3a780108e971d2c00847478e8e00423a1c74300214dbe02892b8869f0e3c1a74351871e0d42274c54709d113962a384e4894b152425244558a96115220fc3a9083d108e1d48422883b0ea420e50cf8936433a9b1c54f26c54d561ca9354878b0eb41e243c38a9e0f0a934c3ad24d14c4e2a89312a68309349a0532d872a4cb299bc3b3266d4db611a9306a5ab1ce496a48018bde200297cc3b125f14bee1d892fa8913198424452db87624b6a9b5c59704b14ad603592b483ef0e3c0fb52e787624b9a969c3a725a501fe1ca807ea51714d494544618aa611829b4c3b124d113ee2a784fa877f0eb41df4435876210d2217c3b1085d10b61d8842c861f0e5c1874313872e0c4a18ac397062912061d9848086c70e541b1435d872a0d721adc39506b509be125826ea50f093494344838766120a1f4c3af07d112de2a884b6896b154425a44b38aa212ca186c39706190c461cb831085af093c16b4297849a0a5a1f5c3af07d50f9e1d783e687c70ebc1f143e5875e0f92218c3b1086110ce1d88432890f0ecc24344af8aa212ba258c551096115762a6855c8a07153c28144ff8a9e13fa27ec54f09f914062a78500a4f70ec493d535f875e4d7a9aec33326b94cd61d993348ecf15443b34811872e2042957c04f255d4d9e02892a88eff221c3bf478f8f1e08223e8c8870fa14d9611e8186a6c706ac1e1536180d201d4209535f80ea170c1f546c1849e1b1c36082d6a6bb0e5c343814b062149be0d4926e890b0ecc242535b832207229acc22b10ae07243c5c7f70f154d5e0cc86bf08e613929aac6c706b944c6898911b20ba124c88e43c580960f129a9c4d5099a12f45b65351872e052c1864885910e22129a7cfb31e8606f47ac534da69a4d3c0e081c31e594d3e7ab81bd1e814d367a68f37037e3ec29a5c7c70ff112163308484a693067c06981eca68f154434683dd09694d1611e8182890b046c24253438826115c1f553418762180c2c5533f8a9a08f439e855c86bf0e541af533d8416084c0bf533b8bd2028c2b6828d10c21ee63f487b8a6734cc411c821303e14cde0888486a66b153c2a88480a66717042de8722858f09241635331847205fa997c3b302221212996c6c706bd44c689890610922418a898c49d092a44c2666ccfb17c20d9c666532b87661212994c5ad00ba174495ec08910ce1d8642587608f774af43dd532781be0ae2992c5b10c920be42b682670eaa21821b0c39506c14c8e1ca86c706c14c860d081f2a63f14dc237531d8e4e1b7a98dc5910ba14c6612380a3051d4c5e209845d07d5413e0b681631fb1410e8219317206610e48275317a0864c5c21b9036a62f10f4821d0472086110c817470d8e2a1c3435653158e521b7a989c14d09654ace1d485ef25662002988c43f087648f2987c20b0426060242ec3950ca6195c1ae4801848e02a414747b3909620023d4c20b0426061a3bec84b0ef91dce22184451e8919ee11a87350a8a18ac1c980df067a2134428889d10fa1e343dd889b0ee621ec98682b901ea03dc3208643050216bc02d80a3006617a42c7828f0f6e1ecc42588830e9e21743d480110ada099c0a0867b04121c2c0c586af06c1)) (q (ReplayFast.packedGroup 6 0x52fca4c94c306ea0e1473754c39c7a0104938879d0f9a530c73781bd1bc649a424d8e72a9871bdc37c8e871d0252ac2948618a97f1b4ca4cc59d1c7a0c8402092710f3e1f5c3d0877d2976126c7399499025249a4a5f54c18caa19c2a4cc163093652646d854bf9bc616741908125037a39bc1708e6d091e39f432a86710d2a0c9aa5ec2a31cdd52ee08181011cfa52dc73554b98b3e0efaa5bc395072e52d608d866105ad52ce2fb8620a95f102c1e243219c220b9419082dd1cd552ae2f494ab1cd132263e68612864309f4190467d8006001414787cb05910c8671e8db1006e39bc190829b054e39a4743833f0b2e17a493887990f3e33543e387e710020a3c1b783711cf2003c0d886d30db20b24740864f1cfa13ac2a043219b6239bc71e8d9f072a0e2c1cb8de3064231cc60d8c891d0e0aac9b594ab05021e7c33e87e706e21b5436b94b105c60bbc7364c89872a306c2e38607196a18ac548887d0f7618fa33ece3d26d61e743e685970c2a111ca5143219c7a00dc73785c704f60944736879f0fae0c8434a816d064d0c8671e803704a21e743e6879f0fae1e6419f8e6906860d041cb83210cfa256e68b831d191119f671e829d167e3a1c09985972956184c1b58bc0864339a471e82431b3e0e2c14e8e870b2e52aca578327064219dc39782bf057a52c44ad87930cfa189c43a8642a96318ac15ac2b50f8a217aa57c38b02ba059ca58831d186a52bc55254b187160e5c6068a87295f037c98687c10f0152b605180cea9570e542f185e7052e02f473c54a9867e529e2f49318a94b1da43ce54a3a6ce39ca73bc3ed0ba216b473b54a187da022402e8e77880639daa4fc3f90b5a01741e9549d8e261c74356549b87e216b498d54999ce6103e207859f0789525e32a9336a92b18ac3205493871e1adc3ca54918e6e4e9e11993a68cbf1fd442f465b8cbe196aa47c6b70dc152360208250a917032411381caa91308f40a6855d290f1c3c25a54858b8e50d420954838bf218829f3c0e527cd52060a68180a8ff0224a3ed2cd24e151ee0d686d109fd51e639f9474a8ef4dec1d1532383221adc1a7437f86fe4c8aa3ac23b0ab951ce29693a186d64e82a38c4d909863642a37d28f005e0b3c188546d85a60d7aa35c6290c811e1e4358786a8d319dc18e86a2a8cf13342658b50a8cb055c25b5463833a07b2917d043110e48bc2239258a8c3136493e545f82320454110545d881a506aa2dc1a106f207b2a2cc6b50a224c52a2bc39503420882a2ac1a106c1514e1a883a128a31f6c3f65425a84a0eea9fdc38127f54de611b9378a73f1afc9cf544f83424cb2a26c233261a1cdc97a87eb0745512e1138729019250229fec79527f94b8e11387750f124b8a94ad29501e91f4e0a2867f04121f4c1805403a80603d2a24c05b04cd511e35a86e0a88b1c543458691265e13faa21c0490139209e4138850a883055c25a543f829a12d2a1ec0e101be315296fc72b25bd50ee1d983b109f920ce0d081f0894b20cc25254398ef220aaa1bc1450cfe43a2a1ac07901ed50ce99380f6a60303dc98081c8a8631e2c0e553a183221adc9d081caa85f1e2c36f44e583261392a16c195069d50ae065876d100550a6147805b284f1d3c3db54258ba2508e43287faa8431c6437d541f8d9e0a4c1b053e5872a4f92a0ec04925a200baa0dc04b078150662df83e8a82f1e140e554158296060aa09c1a30a6607caa08d3d508a5503e1d081cb281b1e243f9540b81c203d2a04c61127ad4f3e0c893cea80f06740cf802ea79f0dac9e754058caa4cbaa01d2930f01500641e8824a7ff218436d53fd90ea19029fdc1a126454fe61e484548eaf066435f8756a7ef1c3c38a86faa7eb1db443853f3852e0aaa9f8c73d0d8e1bea9f7c72d06d24e9a9f6c82308a54fae3448722a7d3105c9f3c62f08a54f96365835f0cb7196c39153e38c5e0ada9f0c5d127bf21943cd53dda4f611829edc6cf06c14f6636285310df5205e3a18816a7af037c315895ea72f0db49cb53d5a64e03d29e9c0df01e94ece1b693b2a7a3089c28f92d6a79f1adc1a852a38aa24a8a9e6c72d27970e8437093c990c21fb2095c131025600ba9e3c08101ed4f1611b92d6a74b18ac9d253c3809e0f029d2c73727494f0610093a6a77f1e8c40153bda5ea1dba9ddc6bf082e139a9dcc23d0ab94ede9478312a76b039422a53b38452149496b53b18da2140a9d7c25b06054eb60a583108cfb1f1c3c982c70cfa189c3ca53778c524dda9d5c0e108aa0fe432153a981be4e9e1d0937b01e94e969bf88810c814e8e30887290a5a064c35a84170dc24e2c27353a18dc21e2e3c58898a73f0664273539d841e086c0c0539b82960c4a96fd2df0aad4b8e97181caa733168c1df53978e5a0e829cac1a30a014e4e3148452a723170c1f4538f832614649c6c6b509cd4e2e3f48896a713165c9c3d36b270b4b1430c5383835a1b442805381824a0722322c71b096918fe32286ff0c7d4dfe114937d8e6e0e829bdc7750fe54de639c83a0a5af1ce41d092d70aad4dde0708452a6eb21ac32152f183964bc42ab53738d8a14029b8c62907961152440c7f511014d5e0c986b508e613929a1c5572677214c43f53298eee03da993c8230edd4c9631782b8a62303dc3bb8642a6034a4c3c352fd8d6a1392979c86110b5) (q (ReplayFast.packedGroup 6 0xe5c2d385ad04de01a46e154df8872011473e92710f421ecc1dd83f129b309cc6e14db384e636ca786c78d0ff709cc6d6478d9cfa1e347738e531e1a01141ff87fb1dfa10e4a66c75107751fee1ff80451cfa534474985e924e21e643d0879f0f3633543e387610f661f9c432887b088e37cc3fd861104e20a8c7618ed9067e0dc4147800b001e022418c82c28ff70e5c2e785d50b4e09bc02a84d501111e36a6a8e4d1cca1fec3c68e568ff700e42d683f900ba10e41dd87f910061fec402876329991e3601c85ad07f201741d3824929a238fc2f494d910ce1e342e886470c9e396ca6f83bb0ff2200c402876307a6132404454df872e110c2238e5f1bbe537627580b3090e10cc00f94db8af209baa6cc0390b5a0fe402e880d0ec2535e1e984bf0111504601c83f90f421ecc43d8447087216b41fc805d0f321e843cd88050ec221944258089010e173c11680e10c6e5042a6ac0370b5a0fe402e92710f421e6c3b08865011213542e854d3806e1e6412b54d1872a533e30180bd052d533643283d3011213242e84e858b4a3a12a65d3df0b9d51862f48792a4fb49f46ad946116ad531e2f78420a97f2d7ca55d4ab193952f601b80351c1952ee25e889aa4fb127c93e84c109922d6aa57c579086152ae18c831d19f5528e137801325713a1674282b4a7c3164c9f08256a9434b3404452db899213645674e9b95a2296c2618ada9d2f152c07282089d0f291c18d8a4a9d0b39f410e8395072e1c7495c83bf0026005400b803100a2012c027826f0af215ec2d385d9052e3a142188451096a4cac7438ddb091e37f2743c71d043a12d49958395072e0b5c74383a71d2e38d46d48e0d1c26385c716859300ba090c0518107102d3a5e1d3932b1d36028c74b92db1b593a6e995848f1d354b6e1d383ed0146094474b87991b96201475ac4a107993a1e712848f1e013a161ca839705ae087438e8e851d0e0ea40528eb525b63a5c7848e931ca63ab42c982470bde49c425a879926561e4c3278f00a5b70ea41ca839705ae087438e8dad1b66374c6da82430bde164c25a927126561e647588dca9d6b0ea41ca839705ae087438e8e351c1a384c70b8593048617bc25a927126561e647168eb18c9e1e4a74bc05d072a0e5c16b83ed1d2e38fc721824702021d0c0b1875b01113a5e02e8395072e0b5c1218e97100a1d0c1e981030202127c9958eb49d2f1e64a464e879c523bf474b8dc71cae3ac41d38247014601740808e8129193a167018ddb1be637a46fc8da51bbe37941d382490202017405482571d031d3c3d04e7d872e38462e1807504dd0d0e2cb9271258a042a15ac3431c220ad4a514e73813a39b600e80d6856b0ad424b8e809c7b1e8c93848718c2a21c46f1c7a304a536c6a0681c8856b378c74283431c223a1c73982b50686384410e871d096a1234a028e7c856b38f41a18e111bc63a147438e73008a166493887a10ec20ad402a806b1b6238f402283431c220ff41718e6d1cdf05b404442b59bc63a1420385b9068638447438e73056a0e5410883e905c60b942ce8e6d1cde178413e866b1b624bbc1fe816d16a60da45924e878b3e4dba73cc0a51cef1e843b580ce9cd7115c06c4de39bc639f41a18e11091a528a6f1ce3d0b26171c1a18e110e261c746f1936f1ce6011493887a10f660fec1dd82e30caa1ab499b867109d61bd473c84391d0d39a62d683cc9bc70d0c7088e3d0b2615cc997933709d639e46f18e73008a49c43d087b31c7a01142c983fb077610e42d08e869bc7087438e80510782100c25a4d9f89d64b6a1a1c34309323a025d5c06b07d124a605485ef08450d0ea5d89291c7a01041a187a10efa04a43b087130e3a126c2478e731cfa53142d286551bc606f473782e10df219c435694af1b6252841df49298936058c739945d1b611d2605280ce8b1b005c01280d68687523471e4321881a0f1215ac321056a52f2190c3431ce60ad47378e3d06423a142c994bf008249c43cd886505c21694736858d078a1a8473b43439bc60ad471e83211d0a164ca5f804124e21e743e687a10f661dac3cc8cd52976090c1d283431cd2028c3a789291d0e52ac98284472632038c24e8619295a18541dd80cb0d6e06e41ff80f70e924c52494c2b5054a39ba1a1c2b5053239ba15ad4bf023e0e54108821706ca531c73594cb1bc607b40de8bab067e39a414e94c71cd652fc08f8211042e0d94a6581ed072a378c0de8bab067e0d0c1cb8b9f057e38f41908e850b260104938879f0fce0dd44948b8b0f32090c6cf838b1d0e52ac36b87930b5216ac15a54cba98e39aca66833f29955336a5f811f06ca531c1738e3d06423a142c9804124e21e7c3f3839506de0494a64c3351645531ea5b8e7d298e5322a65c29b1cd1532671e83211d0a0b6473683650b2652fc02092710f421df4a5d811f0422085c1cb8de303da06f45cf8129063a52745e154c7a97e125473994c58b4a49a2a5fce1105c639b41908e850d4252fa606cc0d063a2bfaa5fd4c7297e531461a54c7872a531465b54bf85ba39ac7368e3d06423a142c982530f3e1f5c19182ef05ca39bc1a1833f297e5316190949ca98701ac04e54bf9cd20c847428d9f07160a7468b8e870c7252c22c6c27f06430c8471e85991ce61634a4cc40b077d0c8671e8321008249c43cf87e70b3a) (ReplayFast.packedGroup 6 0x66a1b7c163011106ee080806907160cfc2f4828b051e0b241b883730586184c15782ad014e1924326873703760bdc874425f84be126c70b425f808a1664938879d0f9a1e7c3f387990f8e33543d1849b04be0a6c709425f867e097c14582890ad2003c164425f867e0e941538e390bd2097c147800f0585097e034825f05f20bdc15682af067e3674122838b0bd20a3c3c880a70c9a0dbc309837106e61cdc11490e886df0cfca83836f0e5a01a412f82f905ee0ab4157833f100238a46ce8245072a0e2c2f486d90daa0a3c3c88e3110b2029c32787e9041238b4274823309d62a5aa83c39506da0a9c6568e390c2232d20cdc33f0fce0dbc117872d07461fcc3f582090f2a041405386b5033553261ca812906da5322444c7f5111138fe7778e4d1c7e391c24d82e31c19530e02394c2a9ff0b243e787909c871ccc1d14e3f9bbe53fc1538e4300d20bac71f848d1cb531fe2b885810ce12e761ca839718e631fc1b68b9c9c7f399438c8713042e044432a84872a0e397c28094d11c7e542417286faaa130e541cb82e51c921b6419f8c7eaa0f195408884871cca079c2758e5705ca10e47249505872a0e5ca81cba319060d9c63b55018df20b9aa7fc31705460b9a9f7c0df04664fbaa7ec2630ace0b1aa7dc45708d153e620385e0a9d74a6c1324eef85ba3bbc24d94eaa9ef15ec2b985e09ce7011c73954eba96e53aaa7ac59b0bc13bbe16e8e21296e123c77754f385363a3aa78c5e90c320dac4004afb86360c7c57d54ef8c22257aa76c05b011153ae2468e2ca9d3096ca73c07904fd539600b801f013913862708422a58b4b1430a54e187f23c829dfc6a10ba14c6e9df8256a4eb17a42f38e9f29a23c4a792c33f0cf936966d28039006637ba6d2cdbf007e3692784cde529a237e2782c5ad0b9d3c0695b84209dfb1edc3b594ac9deb4b34a464ee7808252f46d443438caa4caa15ac6d9068501a615a827500d13ae6640831d19d93ab62c082969d0b390ca5b8e5a9cfb079c06b4de38146029474794d11dd51d463b18088850f1d8479040699d0a01a4055c0ab0b26164472640ab9dea166473140699d0a0ad43a880ab00d23bd46f182869be71f443b24de384e20ad2143ced1008a39f478492710f321e843cf8cd50f8e1d843d987e704e6374c02e83f301123c7404383bb1c6a0b741728eb71dc20a741538e9f1c060cfc064931906de15a418c82c480d30ad474280ab0ea239f41cb82870d2a168433586651be63b9c6f1862107f215e46df806904dd37ce73e839724ea092c02292711d721e843d98efd00f20ffc43d8ead0b4e162c2fb82a71be53bf673e83971b8601a41378ed98af21882756c04524e23ae43cd8dc310ca3a4e1ff931a850f0ad47428e7d1e4a0a1a6f1c2b51cfa3a1477385ad0486181c1cb82530f321e843cd8cd50ec221942e885cf0e5e18842bc85f70bf209bc7758e8f00aa01a44398dbf0c5600dc35e80868ff7378c4344287850e1fea433c1070e8517c62d085f08ff73a1415a80ab0ff600dca7047fb9d0a0ad473e8ee70b5a49c43cc87a1100a1d843fd94e0850f0ad474280ab0ea239f402292710f421e7c3d987e70776219c77e8e93050e389416e82e50c5a3ab476c8f05067e14a42938372850f168424a849d1e023c1432a8286a9c71bd4310441988321d3a433c2b51d0a1d4405585ad008a49c43d087b307761d843cc88050ff609cc43354d7872a0e5c08782d690cf18b46e78445054e36923fdc05d29ad1af6a4a87bb10f902ae3a88e4d015618b424b8e5e8c5b168437a85f18ce21604310441b8b420a1e37a867081570cdc34a8e7d1ca6398c3038e470cca1fec1f885ad074a00e402e889b2936058443188671c1a20143e387610f660b7417283d107a6021c1dd8e431c92038424f8249265e396c32781070f260b243a1862d050e106c35e8341018a02ac2f854df89d61202a6cc45108d53ae60228eb924e13c8602e80889e3b01040b0947e9dfb0a84a688df39be610ec77e4eb98f362194a4d4751872a0e5c3a88f1d29b23ae4790801f29bb195c16b4f219d7239f41ca839704de15ec16b810f1e423b9c7268e2105b2094c0208ebf0f421d841398dbf00ba05840444f21872a0e5c137857b05ae043ca5b8e7d1e42537478084951c493c8679084951c7153761ca839704de15ec16b810f004a169c2bc94b729ba396c24a8e0ca9bb0e94121804504ae1e643d0879b282220143d9886529be0eec2e794e30c1610c4a6e879308a211d41e64eb99cfa3a9c7568e431d72011412b941104e636d2a6cce7d1e4b3c9477383f929c13c9673e83f107fe536278ecef51d6e1e36a5b82dd1e3a125471a47519cfa1e3477a8f091cc63cac02282731ba60fcc7928e03088e1d42792ce7d1e120fcc0228f251e2610e43a8c75110f53c9673e8f0907e6017402283971e4a49c4009879904de2014a724f25816639f478483f300ba011413892711da21e843b087b3011221ec0b0844301ae38d40f38f24a9cb15e42d392e71e1b11441e84db38146032a3c6c78d1e1a36cca70c2731b7d36ce6d982731bad36cea6f94e329a253842f48db2a9c3537ca7194e10c8e193ca6e54e384e6371aa6ec0451cfa0e5c1398dc31b960fc493887a10f660eec22184471b9e53746d254e1808a0e94a7082491c7b38f43c854e19cfa)))) (q (q (ReplayFast.packedGroup 6 0xdc01e8f44abab3f4c91f83f324a1533602294cc991332243ce551d8b665472ae9d25b20a210ec91f526b907a1fb26d9c03d24d636ca066c03d24d603323d3c7a71f8a0fbc7e047a787fa0fdc91541cf8f4e108a0e6c1cd03f2073aae8c7d12b2d573e00083baab9b365c5c084c31b1d572e5a28ce3063e349aae4cceb19260c645a755c785d643c2897d1211ff610ec89755bfab7e2e042678d96ab8b2d042678d12ab8706b41b140d181a244bc8908437227157062218feeab7f13542668b7aa8cf133ca3355bd8cee04f487455bb887221ea94fd29f04c91eae3d5880d25a556e621c8f6aab6f110422955a7802a569aadac0351ecd1ae635c8422ab670fe41ff922a81a3034488e843d2231034621c8443225503360688003019956c601c808725ff4bfc43d55af83420d7aad6c88510f156ae19f91c8a04b409421c9020ab5356a488c84411fdd56a622384391fe540ae21d902aab4f007404e558d88b24b9aaabc06b07cd508ea1183ba9147092c4514083806e020aa7fc3ab29fd4cd62c8955690e3165c438467d8c9e19f296dd33525b51f4e2a487d290df1654437490b9dde242aaacc0a32ab1551e01f9546a8cb00fca3254118b2a504235ec62b0d794ea611993a8a6a716d4ac65285a6a64a12abfc2352afd56962d7951e9d2f0e4c74b53e981ca4fa29ddc19927754f4e11993d2a5af08d496b53578a264d5aad1c5992b4551f60a9947caa43052ca904de9808a37a2991c36b26454e5e1149396a82708eca09528b847a4bba439c24710e5153e2a7928aab4701141dd55a1ab42568c4d4836712a1568e1b4836d124556864c889cf06d6249aaa5c5912a95567e051959d8bd20a32acdc4eb086551063489440ab3316d42db8722ab2f19dc18048278aae209c22a5595804a005c0f180d6ab27068c27f559180e60f92ac7c213041a07baac6c5f30b36162aac5c5bb07cd56260378220a8fb09a41894de580d23b4474f8eb7067e0bac12f4083a8fa020a485cde51bdd2426484890b0b15561e1148233045e290a50cca19098628c2909d587088610e49095587a40a10f4900558598d2037c56d5285a50a2df494284bf1b15560e30180bd0a6a10ca9d5c62901c21fcc3f88775105221ac9d580f6ab0318c42c5557f81be4a549b6488d8e722232abec0e10c521152abdc6570ce155e605d84f3086555de284936caaeb0ce40c155738456072aab8c31b06322df2ab7c273082555b6a7e956b901a1e82ab4c03704ad532ea659270aacf01049385565808e02c406b55638136061aab0d29b0eb5557e3b1880eaabb00dc02d947eaab7013c3ac5297846a4a5aa30c2470b1e5182a7fc1070c9e53faaacc1c3019d555e1fd9424aaab00cc44d555380b62242aa8c7a326d5553e17282aaaa9b1f1c1625301844e4c02aa5c3ff10f554ee0d8953aaa9316bc2e7554788760fec1dd553faa7e0eeaa1cd43908a5154e2a6855308d555162c98258aa870cfc400554180c616cc1e8553f90061db4067553d8b464dba21ac0bd0c0610d2a9dc6d30a7954e6188831305a254de135858aa7c703949f155358e6e18a41199533a6ea0e8a99dc73526da4cec321474b81961da43a555318e6e0e7a9bad3750fe14f269e486deaa5f51f404653358caa4cd2244c3b3091154b62fb842caa5701ac1f2540f8e7a14dca3a53c18a5a0324113872906da4f04a0755298da206b41b0552786da0dac59153cb8e5a1ad49e555258c9a1adc164539180ea4e42a91c37b265954861978312a847508c2e7551f87f616449df52dba8be4caa74dd2db1d355476031826489c3029421f84e08c97192c327834eaa3716e41f3526b8ed649aaa8cc6c509f5545e2fb8430aa2b180c219551388a21082a88c0a50882032aa87c5390346150aa86c5390a86542e0d18502aa134b1c21055078b5e016c1324421814a179c21054fd8b5a0fe402e83d0a9e716bca2454c98b5a0fe42e8442188821082a32c3ef2563111c1dd4f09817602f41b04e318d225192714c5710ade115c1f38e09803a10c26f6c0a50bce110495884208fcb49c41b987e50f3937a601e80371e711d3614881a906b519f608382c91c5249c212fc67d0ac6094c3cc8cd50f8e097a33ec2c50cfa1d343cf82508f6b010419f8101051e1ed466a874d0f320b242b192709bcb37a46f282e51bd937f6952879a9bcb0b8c022859924e21e6466a87c71c623794a688f0925764a6c0348719042e37ac17594c9058e15a42b386470c9e099c6fe800b266e137c280842308723824a71c5a10bf2538aa64c24d00d2003c006810704ce37f42b285a70b5e0ecc32a93371c06137c2ce84230b1610e42fc8e089c6301a419f825f05d60b8c6f54e2d8caa3876275933684bf0b141618569001e0a3a0cdc19b04be3872714c7c70f31098e714879924e2158c2af82c70bd6098a714d29b0f8e53f270ec2a31bdd097e0cd82a304bd385e01282969bb710e47044d9da72e1d4c3f54a978452503a36bc8030f4613a62cc804524e1066e0cd8ed509363872145ce9710b1066e0cd8def04bf126c6ed419b9c7e3bbc12f819a83770bac192419b9c4201047538da105ce0a9c77c859724e21e643d0879f0f3a33543e3877d0f9a53cc3f38317020201a41c5833f0bd206ec16482c305160a3c36b86d50c920bdc15782ad014e2164a648209044a) (ReplayFast.packedGroup 6 0x48bc18056bd865e4eb2a29c33505cd1f6e2ed85d725d11ef639b862b0f7a0adc0fd820128a51ef63de92f50fb61fac1a881f926f95aee9f193e72d7320a43e156b78486016c740ce8104a15ad620b86290e52184428a86b50c7621fc3f4882909ce5ace1008452ad63040c08091ae94330ebc50c546d817a533ca36802ead5f2eec657836b1a095a961b48c0699671e2c65956979a8e33a41b68bceaa8f1644aa354658b2a5192b49c2912d4916f62fe85bcad1f1664b4b566583ce5a4ab09c22d2cc91cc63978730abd71b14af542d18d160b42af9c31d2be54ed631793b4ac0b1a2cb0942d58d960b52aecc6c52c09563634895d8a89f17ecac643818702513aa1cc54b287152c61c994b099b32ec466c4d37ad1e351425c8d36ab171174ac54a198b76162a507ca0f1432245a507d6af121e132450756af89b21304484568f899a5a3a665ccf919960d9c5ef56ad942e11cc51256ab8bf610b2b54c3d728815a9e2d183c4ad4b06a4b3056a386ce3322b50c36716595a7e25c8b6ea6871cd49a18640ad375a6cb404635859a4d522dec5bd0c695a769be969b91023372a63c0a9298d5a6619f867ca6c74d8ca8b514f80ba453a966d2cd04a15a5e2ca859122755a562c985970b3248fab49c04d2b995a461718180ad1f12f4699568d9a6612fc5a64c8586ce321258dc31b16355a2e02e805b2001198602e805b22d9046e330811aad1301047a756878b2e49c2a33d22b2a82459a98dc0392636552a9bacb7128cd352639b937526fd324e6a4831b192532160c88a9697530c746424ae595ca2ea2b41d6831ad55a16117831f2d0159f613d82e6ab8b571426a967cad0713545ad5645899e2bb2b17d45f09052b9618f8ae4aae317343215467ac8a135425f8d36994b08dc117890e963b55c4652831f16392df6a33962f169a13445be56818e6e0e8ab3fc599299959f62668b3cacf70c6c18f8b1885ff19dc17f5679863e0c6c476567782c6424ab3ac5af27c159ce440937cacbf0064015824f2cbd54e619493572a7154de194935702ae5764168953699bb1cdc3204bb1875e0eb4209478b8f160da41b68bb08f1733741b38c028dc31adc0c8878b0dc12ea65d4831915ed3296ab88ca499c32cbc18c8c7c981330241b4836d17693026604836719c159c65c283191951596638d9658acdf298c55353818426086c05f928ca5e317ec22c842ca45f07fc1a75043846a4bc2443d043245e221c224844524654bc6064852325e1099e031826694cb14ac9c04a6394c629941b58a90acdb1844a47566b841a1572b34c3d7096d599e2999394a39f472c8eb8439239d298e1b4836d14c55996117822514c9598e2f98620acc30ddc1b0565f82720b9ab2ec61f0b15046e08d8486ac6304cc99855df859a58c41af5181a30245fc21c91869d0f018caef4a8f808e0272543ca8f1d0e0c7c18e8a86951f2a9452d8319151d596e1f08076acb31174a1f5657985a184461b562f89aa58ba74dc15b1d35595600c802701ad0f6e1ed80769cdb004c7365653870604bc0f656098e2e1c6cb044ae595d20c6c5724b1396460c6c5895651939a0c644c5564f86ee0b343a64d15852202fa659cbbf19660dac68a564d86d22ebaae6c11102712eb61b48baca5bf5734b2692df16f5593626c84c91b114b7e2608b6e9a2310ec85d4ca78c224b7a441c33f11051cc639887331a212c7e58f831b167d256e653895aac97165c78e52cf806e4b3c1285649a8fa51bab13c5492c4d591eb2383fb08023ea2b23d20707fa3ecab22cb49097a2d425b8c4d309a212ec5b856438bfa0a5ab20c59d0b6958de3089472ac6b34645e0836b19695846b0c9610a6731ccc39b8d48a62f58d425e963699b34c5c2dd84128e43064c0c88cd88e3f1c8438b871f0e224ce2b1fc5fb086158f605780ad044158ee009801501d558e632a84faac6f12ec67656359a1613446725339a66609ba0cfc23902660cd499c81f1012a023c0ce819f005e093c1735633859a548cb18c213062158be26784d31a8958b60128138ac57093412789c12b862642ad7c13b06290b561bc82d52b5d584e1959612aba315ec2c08634a777152c9dd86bf10791d96ae88764ac531f7c1a756078a56581ab13c675292553fe12494feac4b06841bc9623859a0d7a9abc24b049e0c3a42dc54926ae1ad441ec83d10b516d62da85e0ab0318ccac0562185aa0d7a815d21720564822b0fd0d3091a42eab0ec04d0271586e25984af02aa0f9ab0cc3b3075e12bab0bc24f076619842c556158bbe1ab2043c057010d0b461688310ac270b449d65611a52212d2b07d05d20be10e4833560d834607bab05c22b14c957de25a95f7095d50069dd940127d158262818213096d581e36f878b8f160722af2c7272bc958061949600ac0b14d49ca5603804a007c0755601859a2042affc15706294d669ac8556abfb0174a4f955f010d57ee3d5951cabf313542698d48994f0c7c18c8ca6abef054424355f584260c52af9c13d2b2d57c63ae8746abdf140427d81a72655113e1db8529089d57b61098500abd714c428055e98b5a4f82af3c00902b1579629386e4aa5f00dca9755e387ea48aa93cd279203e404c21c9016abc33f4c7e484411e85577e2d983d4abbb06b40d28486abb700dcab483f900ba4b3aaecc157062553aea758798abaf)) (q (ReplayFast.packedGroup 6 0x415a076ce2900ba00cc7c78449211a386470a83a708e213aca8a905720ea090c05185e92bb6534caa6874301de03b4b81949f028604243c74e299f1e1104714840326ce421a714ce290eb20f048434e29878242223acce2908ae1d640098015295e0f9a879c45707cd3e3ebbb97851f1e00ec220844902c6123c87a932b093e43dcbc090f32e5e102c20191c1237246da87bd0f72e5e102c20191c7237646e6aa6949ea1eb43d4b9783ed0816100c8e291b92ad20a1e14387a0af0b3e3c22084490b0215cc95c83bf002a123c2019787081610ccbc291c709d64712bc3c655237d5e162c0843108a2195487a91b91f235534a7e4f8f88821124a2e8f931f1e4aa400b848f1f225e0e32a978189d6121aab1c23d02960cbcab14df3827a37ccaf953d7844e03249eb577f86ce4dfabbec3192d355dee0c8836b0395167e2cf9498aef316941f683beaeef005c9545775814a070c21f80ceaee703ec24357718b361882bb2c0b301ad5c26bb694a89cfb01340598e7ca7d7160424345518aa24faa32dc65b05ad53be39494eeae0315cc310566d895a0faab10c95b170103e6024970881e703cc0fd80f8abcf084c1af54338e5a064c28c8a96a7d30384a19957ca70f1b2cb1053058e5259b2970c21303d93be697593e89dd7068c29a92e1054e07ca76ac6870d593afe4db89b3005d24164828901005d3a9e139958c9d1f041cb804e4d8b26094a710c5f70865176e2eb85db0b15377e38a835e9217242c6ef4defabce08826f1c24d055536fe2cc859323c1368625e84d516e52e765ce8d5f097e2d7a5cec4bd09aa2d5a2b5c5850aee18821c5c5830aea1882191c5790ae2178212fc2cf0619057ea0381ec81ff026c0c24005800a3b5414c8e8f054a3be42f482a31bde378c726936b0f323354147879d0f9a1e7c3eb87c700d24c1415682af0b2e00f41c282451b420e2c1cb82db05ca0b847538e211d7e0d241a5810105d60b1c2b586490e86018407f81b902be186a07fc2090fe6216407f8c8d26fa184a07fc72d0e4e0c8a002ce4d00d20e540028e8f299e0a7414d8eeb1df237bc2f384410b2e4dac6f1803d270e1e84369876b2ed6033c71081b106d60b8c16e8b9d2eca3afa002c005067e03fa002c00501ff3bbc75340059c9a01a400280ff1d7e0bac129856104bd03fe0028e4d01fe00dc6df40ff84a23932002ce4d00d21e643e380052ee23afa002c2eb01fe001416157718f325dc466a931905c6066abb8c7990f8e15a4164810105c63882bb7d4a72edb33543cc936a9b7f09e46df576b807606f406757698b2e4b149b5576786d632b2bb2c2eb1d4d5d8eb0f849b091e48e2bb0c22f0466295abafc5e90c315d7612380a30e8550aea15887aaeb71284a4f55fb8b4652caa75d1ab235e0fdcafd54cd8b320ff4a66529fa9d615842af929f051953ae93894eb0f32159466a828caeb3164cab493df299153aea759270aeaf068c11d853303e15d56288888a89cb144c272575381be500aba8c685095d5d3e17282e103055d362dc83e2ae97195498941a78356069ab87c0472e1d5d260a6974784720602ba2d73b0db950c6a1886deae87204408d8766ae835c8c2c584270a015cfe2a48bd8ab27194c32a9592ae7b06b4368835eae7722643fa83a0ae733c8c24a8efaae6f0db4a1757358d0a229ab99c5770b1219c2b98c5a10c4150be295942f14c95cbe2d283beae5b1674338571b87621684b8d41a7834e00bab95c3390309586e23e86892c355ca630893ccae4f0124ae644b7843612dab92c2150a054ec60d693b0ae471b24366858aae4300640158138ac5b0054b16571f8c223beab8ec5b70d12162a20fc54b0a8e107a41cc7a310715c6e2fb858aae3300fcb85880707755c5e2a58547015217bc2125715854a3b5ab89c01f0271107e4048805102a1fe420f800307755c2e2a585472e155c4613e8dc0ae1f02cc017570d900a0f3a20ec54b0a8e179c20e4e698a961524734570b814a107ab84c111005d5c1e402949eae0b01741e7570399aa029c14781950e855c0632782c6adff1a8420085d4890713bc24384830d1250fab66c5e70845553640787a32ad11d9607296cc81ff0bac128825f0f3215a4aa640fd81fe03f408087648cd3198c3349580adfb0e5c3438722aa2b02f4a8a56fb80ea5bea936d26d04dd5bee2e183e6adf31a3425a55fb894257eab7bc65d0cb21c8ab7ac6890e46197425b56f3888a552ab78c225044e293ab77c6530ca21c8ab76c6c706c55bae35a85110db54c960729324add308f439e88110ece1574298811a8d031a0c340858aadcf1cdc3fb877725b95b96315887cacbb1874b2e5477846651dab71c14b047a4d7419982dd03054c4611980e10e6e18a498856e1aa22185c2105477a8ee03dab6fc42908c15b7618f92d4811b12a403983e881171a1425a4001811a0004045545586f25152027c04f2db7167c3ac56d98b7e1c8ab6bd5990bc15b5698781eeada71cfc2ae56d184665a72b67c233074152969b594a529594eae119873727560e823ddc62b0c821eec15c55718e5e55c2b66c62f27ce5ae415c56cba8ee03d230dc04124e2186c09456c984fa09ec0bf56c7a476124c91b56c58caa1202b61c57b0bc103c63ba80f0ad8318a4b4e56bf81c252421e0c051078148be2ff842c86031fbc3f587d10fb2) (q (ReplayFast.packedGroup 6 0x270c28a895d0762496420b89bb08c6272c46389af0e52525491e9772af1b04ecbc6568f87620ecc35b968eaf2f26dc4e5895d2896231abcac3b7135d5e4e298977aaf230eb41d88887136d5e3e11a93429763177c5d8578d875e0ecc258499787620ecc4cb93b113b15dee1d883b32a315ad6295851d128d5ac6064977aac6b1a14b0c523d875a0ebc92783f324794e86afe89c2a08f486c90f8491240d37de4db88c71376272c014801b07620ecc23496b5104a503c49580d71bee270c362853109f537de46380c90c5203841d783b10766105c0c996b11bee50e447d813b027e12c44df4825936e26ec4e589d107161ca43088825136e231c014801b07620ecc49580d70a5a03249d090471326105cb1a48259396184439488c713760384bc589c30d6a105c28a939327fe2092b5ac3ad075e089c116892b11f6026c209940f0b8e2744b5a89c32f1714ccafe578981c210ec223939325d651aabc3c3af07665e160a684b0aeef08f4b69577390fe1dd407956b1918e00a41d6801b07620ecc99f8537136e035c49596a5882e0324820848d205d5a560649296ad1f264c35a9635a762270ab06c213041a07c292ed25d092a4352affc3b30996134c26884bb122228cc6f98a12abfb068ca1d55a9847204cc0f85597a8a207daabac19d025e07c2199c333282955363089342a25f56a489754eb84725832a69c52b17b9523e0a69574a8db115ca8b53df86264a862df8691175534560d48d148a1b08ac2869358a45f3cac2238e02a38f0da4a474f17888e10ec78b51c58b7e1a145d545f38be617d439151c1870607d28ddc73b0d592eceb1a91bb17660db466f51bb86ce5a928dcc4cf1b1146dea67837728d946c632a8486a35b02d405b8604a3571c6c38886aca2f75a54b4791210b1e447a87bc151096543d6246904aa11b33dc2608cf2a11355ec1734f498caa5c6a77ec0d32c593a96a6392a110e539be37a97309be70534434c68509651e5e29193428c7b1b6c984863c8e8f1a44aff43d589d6046a1a6cefd294d03b622380ed1e9221a407684470e8e3e3401983d507da43c49b587a10ec20d348d9840704f639ba1a6c44701da43c43a383d5088246b42e384131cd6115c8bd834d062e09fc9b0847926bd0d369b5879919aa567ca5387a10ec24a6c2cb80ed088e1d1c7c6803307aa0fb47528ea9233609c48a285af00b65124aa982af055a173c2e88089027a565c07786390d2e37cc3e8834d0f2d3aae2d793be9cdf46ac8cd880d82da3c823aac05b1cdd1d1e1ea83ed088e03b42048411235646cc2c785ad04f243c48cd936b27be4efa23cc5c304e2204413743d5888e03b422491b107aa11962ad846e87ab03b42238441235a0f5405b80bb003a001475584492362088423c91ab08ae562c44f83e7095a15e421684f10e461564232447981da111c40691450eaa3e3422091ad07aa02f48bd80250e8e11248d883c92f0646bc2508478901b03b422387470eaa3e3422091ad1c2a46ac13890f123361a84bac47558e8e03b42238441235a0f5405d80b7000a3aac110880d029a227c8d583f502ea466c35087550b1e17447a48868913f115cac8480dab4e0f523aac5af0b5a451470a91aa88f3111c07691af0756100402d8033014609142c78ea51d5246aca75949f2bfa0ab4407880501de1ee43aa87630022218ca5394f31e4206546f994c887ab11a422380ed088246b422491b10e8e20348a2889f22f6028c2d7824508a2115c8d5806308f20e9c275959b0b024cdc842803b07aa203cbb9801087ab0f5424f848088f303b4223880d228a11048d684572356018c1d38451089246c43a3889f22f6028c2d78245235e43c401e936b0f3220143a1946108f20f5244fd0750c0655e43ed480d81da111c22091ad1c2a46ac12d874704e643c47c6936b0f4220342d683a70b1e112422380ed236211048d6803300ba53f4a4f84510eca0364217917b09d6091c051889f235e11e43a74747888e03b48d9874704ea451283ac5ff09e210ca70ac4572df51d1e0768447088246b43a3845b08d11d1e0768447089246c422091ad0e8e45ec30195152af213c43edd4cf05320d7a3a3c44701da11248d891b30fb6421401d8e15235611a422880a3088246b483a80630b660e9c1228747105e0f4413e83f71f1941d622c96b109d65ac407d80051d5611bc2ac8f8fadee121a70ac0ed088e46cc0028eab089246c422091ad08ae546c00e8073085e13cc110855b08cd1f6e22380ed236611048d68e15228a41d43ed91ab08ae546c00e842e9c3302dc22d842e8fb703b422387db228a112422380ed236200147558441235a156483a92f11c3246bc250846900c616cc22380ed08a23e3a83ac0ed088e11248d88441235a13ac8d7907508d1421eaaf8f208fb7111c0768449236211048d691450fb613ac8d7846720eb114422b91ab0b66018c2508f8f87aa203c7a4c7a326d643c23edc44701da11248d885390dde1f6c0768447088246b422491b10a724bc40028eab1e921ba43914f498b6e38a62ce85e08fb71a9422380ed088246b422491b11d56001497885390e760ec439185ff0866009c3ed4e19adee387270ac44701da09d48d9414389e248ba084c4f303aa14ea076d72f1f1e11040769367211103b6206840b1c523e3c9b3908f1e9203b4845975b2a9a) (ReplayFast.packedGroup 6 0x1ca4bb196eb0266225c48487e91346138c246923291af2494509895313ae134450d89ab13d2254c46b4965875a0ecc810903105ca123c7ee48d793ae0edc1d688d70192259481086f9143d254e50b88d713d2254c23189fc92a7089c064862901c253bc07a8a1f0ede5e4c4118a0d1297105c9c949258b0e15d42c1857d099e133426589091436275c46fc09b176114364e3908b0a1a237c49f894b143e161c2ba85830afa254c0b58369133e264c49289089327287c1d884cf1346284c11d945b13d2285c1c582dd0c22470a4a9c9530b0e15d42c1857d134624244c9816a9347133c2698a1313ae5e2c2318a0d13d2105c4fe499393d2252c50f850513265e2c50686b511ae285c119972892a70eb41d883b312a5264e11c894b2a1e04cc0f64953a4221234900494ba81e284c266866b1435237e286908b138e22f446f8943897227ba49dc4b9097e2442492c23924a9237e4e3908b0a1a22f41d883b32046237c25c8539146e4ec44c989a291bf0ec44e3850d211622f449295d9075a0ecc25c8a2108e605ac517893b11be250c22084392061250e119896f01be18ac39b83ad0766257c21d86f5247124ee1d683b1076646fc916849b05ba431a492c4b9128d22f61d683b107662494a079793126e250c25d8473125e118c45e894b127605ac20b8737245a5e248204925875a0ec41d9892512a65e2c25d8a2b13f62794239838b08c6282420b922d2082111c4724925897a12fc492898d13ee24dc905c23d067204cc9709344924b408c25f83b10766482c2a093b102d60da449253598e5a1b6a92ac13328b5482e8d189e187160eb41d984bb11fa49544f049d9897627628d1d78b075a0ecc231838b2346482c4868a2524ab18440999762a4170eb41d98417140611cc308904b087648e28d1c3ad07620ecc47286112d5a4104223922c91cb0ebc1d883b324aa1284922450d8a1a12f44725023a416408c21d902691cb143484588e513c7133450948e5875a0ec41d988e5143e5e4c4f48a0d09a2275c23188d72d4a27f2472c96513d1143684589c70a1a239450d496592ca235ca258a1691cb23944d5d35902d523961d693a12346468416e90a28a1b1434a1c816b11ca0db41b381b107620ecc33589ab27621502472c16b06da0ec41d98a412f2612ec4fb8a2713c6118c2398a0511ca105c0649040a8a312fc48c5439938e409c8d1c3b32345143684589c707661434a1c902723474e8424691a305ba42a2a1cc4b9146605ac1b6866b146d14362828a1b142605ac286935986da19ac50f450d82d61ce49d09359141a064c286535984560ec41d993b1133e06449ac53a1875a0ecc97fc48f0936480a94ad22d09424892813c3ad075e0ecc90184a123fd408e1d783b32046128481352599b625b3a91ec0c92afd482e1d783b10766482c2509210a35f1354488508bac6a161c2ba908b0ce138c6bc384d5131b00b4011802900362412477c3af07665e1cb1a8e3111de13544c6508b875e0ecc258821b0762586438d846104261c54281813b2f0e58d4718802d004600a400d894f121a23bc48c890707221334488940f122a23a448288b90c52064c20b822701c250e24a7c3af076612c410d83b12c321c6c23082130e2a140cbc39635005a006c26a84cf144e2814519940f0272253c4fb88e5024a032420b8fe09c7b08a40c981c89bef1ad439686de93a302942f7828e9397514499149c78766271c246849b05ca0b6c84549c7875a0ecc17282db210a123c8d7421984321c8a4e1c687061d1f2617587c91d1d26fe94d82668f931f2495282668f97041c19f82c90f9620024dbc1a106b511ee2a4854708f5205e121803d014a205a4c9c36902d525fe12185970bce38f24aec2e904dd24ae014801b01ad23ee1b6816a918f1bd41c54825859a0c3c18687152bcd153e2ca95ba8a1718ac4b14509a5fe0222133c5b304cd05ae28489c70a1605ac4e880290036503c06b450982d627442a7977b1386142c06089cb12ba231c01680230052006cabf85091d7d153e28580c11396231c4ae85050a9e55fc4e3450b904a05ac4e8850b138e231c4db80c9281e24aa412c8250a16271c0b589d12f26270c28789b6904b142c4e3854f075a40cc6fb89b708c65e522a7c16b13a25e4c4e185471396257446380df0726141429b892b044e064c07a94030ede1dc4bc692f510761e144df930d0396222c0a2828106ca264c31a897e8a17272c463895d0a161414abf88c702d627441d988fb1386153c41248fb89be25744e588c70a0a4db442692f5261a0a042aa816b13a226dc29d875727f6264a412c9b7019224aa285c9cb02d62744bbd97911386181c283882482d723ec0b589c72f2e24ac282850b274123ee0b589c70e56257446380df046a155c428929311f6030407a48fb82d6271c395968f118e08d42ab884f10c21b7c1b2884d25ea257447d8607139626ee9868281055523ee47d89ca935f08d494a855691f705ac4e388fb0a0a209247dc16b138e5e5c49595fd1386142c412c95d0c565e3c463416b82d65e5c495978b13865a3c369895d075a0ebc4db851513960e2c394862b0c22209423189af0c7a0edcaf1416b937626dc36989cb07161844bcb892b075a0ec41d9976303ce0b8c099927902d623ea4ddc9b70da6272c1c586112f220304bcb892b2f16))))) (q (q (q (ReplayFast.packedGroup 6 0x24fe1c282aa927718444b04907835a241a37ec24f049a0dec9aa46e58e6651da371c6e50dfa1b8a49bc0b31ca124be9c892a1273524ae2d785930ba1249634185c4873f1cb49e4839e923b035c728804729012436289852b0a3e3652484c22b0452089c5504907849e09343688362920b08a411388c491fb140c27e86c50a8523ee00d821b01ce03a40c380f9030523ceac3839c91df1cdca9948e587f2476246fc51b1119236e7ce83f11f49235e1f983ff23d1234e18b827e919f190c12d88cb8b8e09fa463c62b1df2337245ec7d5064922e6140885b81820aaa358c62b0d6120f695d94c68fab1f543cd47798c221eea359c73f2c291ac612d82b88b0f0e340c98d9c8b071a1c1894509807214222bec6b30d6215b22bac6292ae1143616e81ec8a1749fc80d44e3a47640d421f9230805b152c01644a3a426485c90484372441122e1f6846e88e757c404443b38cea20f444543b1845e5a021d7c31b25a90eb610d8460871703844a54333a7924e5a145c377059a0b9a0b5c8290fd2105cb59938c81e30dac9ad402d8c5e0a2a011d3ff109d006e011801b2f0e58d44724023875e0ecc00d84b1041a03c4b0c870f0aba231a00dc0f10036008cbbb8333005a0eb451b96b5145e14340b5872904160e2ca1d8a20875b19ac011416b81e2006c011977706661434016894702d60eccb5a88fb0e520e2c510943b04265d3c813848d24310e2e19980f10036008cbbb88b9005a251c0b583af076611cc42d84a3248d0cce25c816b803603c42c38575124a284c11e855d2da61cf43384145891e48d2016c023003603c4a3c88d701e251e425c84bb11be2772011c01b005a12e407885870aea12f40118a32805b006c07885870aea236c5098023a67e19c200dc0f10b0e15d42c1857d11a6008c4848a13003651e448e401b804624fc2c1857d0aea161c48480f1005a0eb400d83b30272049486790b70053122c85a402381e200b400d814511de24ec47e81390e7e118c2ae820b287612fc01680230052006c486890702d624120a2c8ef01e251e449d40f191e6138c25c80f1117a03c447984e30666051446f88ca866703c4479893b09c5051647984b909c503c60a280290036035c47984e3066612fc07881b1125d0cce07888f309c60514014801b01ae079cbc5940f08c60e2c1d683b32ec6267c0b58a2b0c2228920b5c3b1076611cc20b89970936431a078c8f309c615240a280c1126e27cc285892b03ce5e2ca0784bf13d627ec4c686b50e520ccc4c1816b2e560e4433f88cf00f22164119877901e124de4fb88f3097a138a48ac36d286523ce2c385752c6a24ac479940f0ce123cebc3963511e5138e48a892b11a6138c509492b9256051248ec4d514350cce0f381e30665245648a814509c624aa3e5c64f0f9524564f18a1b11af237c46b4911847207b4474c21303052396267895291b7133450d48d7abfe275a469c5550b0e15d42c1857d1276133c48448c7ac6a5e1c8d78a3289cb0cec07f414591ae051446384e4919712f451948bdabfe277245cc39312dd0f2e1e593b490831cdc321450d8c5625ba0a2c1451286235a0a2c8d7028a0e2c2728915028a235c45c88cb071613944fd850d0576233c4f9850b0e5221044f586b50a92141425e854112224d74905898306ca19fc979931490831de42a483b107664ec4bc5899b126e0e3c0c886b7097a089c4fb935d286e260a3bcc0df12c513961d683af076613944c989970882268c81844e5875e0ecc4b288e50876412c250903e828b235c45c88cb0a1a0aeca07979308c60514272877911b6234c20b8997088e1bd447244e591ae0eb41d988e909ca24744ff4779893e032437c88bc89cb235c4748417097a19ac51341458a9227cc46789eb126e279c2858227032611cc25e80e113ee4d744c18391028a1e043bc929310d6210427286fd075a0ebc48cd4850c85232e46b88cb09762752465c8d7123212ec46549a3894240b24cfca090c22280a4cbc3ad075e0ec41d992949327111c21c88e892cb0eb41d783b324721284915491991ae22e40ad8919125f12ec497494f887648aa497c92f281e27844f2491991ae032447481b112320eb41d989d90a82247623990310dea10e487a491989be5e4cbc58919019223a425d80c9044e14144cb89e506d61adcb5889650f1210e444b86e2923312ec49748b9917223f625f84bb11f922e625f88b8922b0e4c4b148e9875e0ec41d990390942410245cc463005a008c014801b07620ecc45c8905120e2454a07979311d224340648473082e410248ac023003600b40148905122a127c1d683b3123a0e2c8d1861102725d8a488c9f714820e2c51d861108c6239420b8a0491df12f4a2848d791ae58d44778e3113ed23ce47984d5099a2442479ca33099e2462477c8d711de0ebc1d984b104260ec4b0c87150a065e1cb1a899291df235cb1a85870aea23bc3389787281e23cc47448ef91ae143415d81b111de23ce1d783b30962084c1d896190e2a140c4a7854091df0ebcb0c871b07620ecc258821b08c2084c38a850311de0e4433997872c6a141448c890d120e24543978629277623cc1af836527461be448e49938a72253c4888953899a246246bc9251426235c49f84e3a81e287cbc58a0d0d6a27a428285870aea160c1d6857d07620ecc50b838b0c22) (ReplayFast.packedGroup 6 0x9840828197116e04f474b88d1066e238c26d88c909b2118c46e419787461b8c0cac26101be0e8c3f98393122604f41048e970a8a2804516947708c602044ef410584c20e4c384862b11c2244c06f813d0411029e3f787d1005a0d3c13c831704c2093c12681ff03160d6c05387070c5626944598369032a065c194898906060abc87289791f01029e127824d03160d6c10182010fd64bd4016872d069e09ec13c826107260ae415b87950b62029c3d8867f0cea19e416581050bd60d247c594491bfa24ea2f5c97b12ea269a082c24f1eca43bca2485eb02090b2e1b4832912f504161a48105059524ee01b82508f6323543718a14814f1fac97a820104c20adc05382b9049e09340c5835b0f6222a44618369032a0d2487789791f151ec6127824b0e8e1fac97a820104c20ae41c9872d04061e542d8824d03160d6c3718989134a244c33b82f906d243bc7c591a7006e02049f046e38fe221ac3f9877504c2093466e858927a500b61a78261049e093446289c90c561ec4016818b06b626440c88199124e27044c682ab2826181c49d402d869e1ec44e4872904c218ac46280df0dc60e4c127824b005a25f43a38975065e26f44e688f70a9219d409f90e8805b0d3c3d889c90e52098431588c501be1b8c1c98335066e23dc4e6813d0cee56f401685451372271423184db13591ec6462822d066a23da371c6af0d6a1adcb15434f84c20e4c127802b049a0064173834f0dc6273c46289c91322037c3158729120e0d741ad89630f622704a4b86af031625f44938547120a50dc4de81391be65cca371c34f049e0b9c13086e31282265c3158737049e0934ad0835b03160d7435782e7120e525c4b18261072600ac00c81392e6625946f9896f133608a41b688e7143a037ca1b499b84c20e4c45d893d01be08cca1b499792920db451e49958fd64bd43f9839301be08cc43e82fd041125be2a485471415250608f824f04961ec409988c3134a23c4b998233138625ec18c813d2d021fbc3bf816f00f2020413f85df13291b8e1a7824f05ce093437187b1026623c4b9984cf12de2682371c34f049e0b9c08f86e3147a239c4d489510e6e5b3c48387f314521e242898e3c8dc7264c3f987ed0f1221844a0852b049a1b8c2c481cc9283248c4a4890728b225024c9c72d2d9e4e5c45d498386320c6c48b434f849e0b9c08f8261049a0d3c4e78a3d11ce18ac39b823313065b3c3f98789132625440c881c501820aac303969c932709841a788e7147a273c39b824f05ce260cb6787eb25ea4c34141862b01be0ae43f7877f046622d408f824b0266246cb9989c3131e04f418c919921f205bc15e89789307273c119826101be0cf41c9824f04965684099891b2e66270c4c7813d06325134b40833f068a1fcc7518208869f0cf412782e70aee1614126834f118a27244c195a1026623dc116898d0c420aaa49dc93b138926363948261018250244d94983869e272439486b7049e0b9c08f8983124e24140c896069307093c173824d026623dcb9984cf138a25bea3c81e70ad60aaa1a7c24f05ce047c396836913060d3c44c87f52d9e0e8445d822f026622da1a7c24f05ce047c4c183690e5a1adc19e824d0dbe1b7430382ab12de030413083690e5a4ea445d4285869e0a141a8496f81821414b9994790e5a09849d4896f0a4223324c1c3690e5a1adc1268229272e06443f987ed0f1221840e285890db925e601b96b692cb093c4c782e7026625924bac24f04960cc44e14971994a271411888f692df09844d093ef11b925ae01f94ac92cf193c792867c92cb25f41b6892092c7093c125824d06ba0d6c38a95f4913b181c15545898c0e216a142c285113915fe2c4824f0aee1614125857f0e8e2584195832d141d2586127824b0e8e16242bb85850afe4d444e18a0e92b3053404548cb90d64a4c1258629114a190c03c88ca92af133c489495586960bdc17c90e892a70384a3b4947928a0d9c4d04943918a230c1b388ba927714749a1491f8a3a4f12475c2332d0122ae455893912a2249c30888bf84665b02455c0c9044e22ac31480e12d7e53bc4e748ab940e4f044dc47b786d25b3a199c51d25ad09864ac826112f20ccc1b68369123e1ec44ab433392e209844bc89590e6e0ccc48f87b10706255c49d86b70dba22643fa953112b2093c125831705ce04cc47597330632270c4aa433384c225e44ac833312ce22ac3db433392b225c413089790e6e241c4ab86b70a560cca455c8990fea4e5a3dbc5191bed1ec6127824d06fa26da130c38504c10a3629193c484c309844b888bf123e093c126935512ae06444ac89530e6e5b3c3f9878912c214a4a45426192e2250c4ac88bf12a61cdcb6787f30eea093c1c08957071222ac120824b049a25844a38de30182524407980db01ba001c4b1860f0c1625943cc927121b64394877828d0f6e1ec43a792a504c1259612782410496093466a929b0e860a3489e917904c30af41304963849609348ad9115253e46324a3c8bf12c225644a987372d9e1fcc42983890dda3bac4b39577128d254e4ac824f049a0d949aa895706ce247c335897509aa23ac4a5c13328a5251ea07896a9287250c4b5866b099a25d24a1c24f049a082cb768957044625644b8823d047623ac48f88bf03220d9cbbf87f30f1204940e280c912c1)) (q (ReplayFast.packedGroup 6 0x93c1269355038a0a344d28a2d1392244c0538283066e136451c428d810600b4a0782cb138a23dc26c828c859709844b8862b014e23ba141c24f049a467419f9184814f00b4335857f014d07fe4ab8a2c838b020c127894a832f171c041802d04c2093c13d82e70cd604cca0789712b8a15fcadf80a701c718ac47740a7acf2260c4c54083805a020c07180a704f609f4b2f928b0cd624f425e894c814f038c45d80a704c22524315892704660eba053c24f049a00b49aa80e31246098445d89271292029c490819700f209e4b2f809b0cd624b44a685cd2dcd065e39b82610c5608cc125827f062e0cd4a268345032d038e13080e311c218ac0ff824f049a00b49aa88c30322250c46289050e6e5dfc3f987eb0f120a0c08f81c501820aac30393a48507093c126802d26aa230c0c888a905ce09e419a8283024a22da141c7d904c20e4c127824b049a41dc70f908320d6416c8568f4d0696164c02d82850f2907fe0ff826101c6238431585c71a9223120ffc0e3049e093401693551285065628b940081c709840ff80e3044e037c016824f049a4d541c9824b032a1d1c16589a5142a06442a482830ea61fac1804283849e092c3a3828314290c06b67839d0e660c5c4e18a38850704ec09f830d065e244a0cac26103fe038c11380df049e093401693550726092c15881950a8e064c16589a5131228e435f8733063619dcb6787f30602082409e82f705050ebe371937c832b0ac40ff80e3044e020c0828194869f0644a454195844e00b439e824f049a4d544d289891472288c0c88733063614c42ae823d03290b2e1138104856319ac01642af8e7a4f62082d37d020a0982146c66b139908ae4ba897c81c7038c1b381ff805a272433589cd0e5e26cc130824d27ae595444e40a7849e00ac1258019014d038e127824d005a4d54015824b0032038c4bd80a78652029a071c22704c2093c126802d26aa26444d2862b0cd6269c18d86e32d01020e0718083124e093c126802d26aa271411589c904c207fc15580c11286147cabf41ff84c218ac30382cb2685038e127824d005a4d54041894701c609840ff8367134a18ac4a186e3075e19ac4d341ff8106093c126802d26aa09844a4862b128e038c4a186e3075e19ac4a640e383fe038c4e241ff81c625f4127824b0e8e26f4261832903974d4447b40e381c615fc49040e3849e0934016935501060d9c2bf897a8107072c4598083124225f41468980810722cc127824d005a4d5404189231322093c126802d26aa0a344cc4083916608ac2a281ff04c20e4c127824b0106450c1a480e30c560ac44e493790fe6082409e82ed0507452c19a891281c7093c1258083228607fc1a5834904c222cc11585450726038c14182b911921f0c3e0820905f61c2a141c8b30456098406f82830c0e26cc45d879711c10a0e12696550555038e127824b0106450c15e81ff04c20a0c4598027049a006415780df01c60d3c06b82aa869f092c86d82410c0e0a9c1a78ffd007a0a34457874a855f4de497b82b8810707fc1308283116608ac15682af0bd616c49bc87f3049e43bc130825d045615141c98241041204f40a082f123321ce430382a7201609ec13c803d234e3e2c2c9956901061e6433c88af0e851ce612790ef2352165c12682ab01821ce413c8f8b274e020a2f5c24f049a00b49aa89270f6217aa157c261055a0abc2a28393069223244aa422b846e08ac49348c98e721cd44e448b3928a22cc13089c511ba28b406f9490916727b406488dc8397072c46e81cb138a25144f6824f049a00b49aa89a103fe098412580c92caa3ff41578a2d0dc65dfa0e5c1cb0b63093c126802d26aa16c44cc8191126516c6127824d005a4d543d88739040216c49d393c5019211241a747b19322064449346798e724e9c064834e8b6316c40c888ba8b63093c126802d26aa248c1468990839709840e580df118a09840e580df1176072c146826101be23320e5c1cb0c0e16c449385eb939226cc39a9043118916c64ba824f04961d1c1a7828d12c20cbc93e434f846e098418189488597249c29189b2839725d42a2824f04961d1c01682610726093415580c1039614149fb83152a4204ec4b887530fd64de44de84c11399072e16581cb124e4b5c45d41cb8a8a093c125874704c20e4c11581cb0ea61e1409d87ed061a4de419789bd027e23da165c7830fd655cc16543038c565a72165d379124d07fe0ff82cb138a251413088dd145a4c3497b977e859707fc130824d0596231449389c901be089c39a930d0f864bd43ba887501ea1624a4a42cb84c2093411b82cb1176252406f862b261a1f0c97a877510ea03d42c48cdc859709841b3819126f21fac97a87d906a21c0c15b80df051a23320ffc24f049a00b49aa8261124626844c8822b1186037c4d2862b261a1f0c37188530eea4de49b681c301e9029e1739351027100b6130834f062e00b44e78a3d11ce18ac39b8233059500b61a7802d014e08cc1178335116d029e016872d069e0c5c127824d0746029c35787030d6e0d744d286e31185029e1a78335014d041631586e2814f00b4396834f062e0e8c3f58261014e04140ff862b062e0b2e37183a283ff0ca44c4410584c2093c12588e1118218ac3a3896312ea2354461962711c5029e016872d069e0c5c1d180a70fe6) (q (ReplayFast.packedGroup 6 0xe140158951147a0c544fc402b805a0e144e740218da6072c3d884630c82008401582fb145900ae130872b046a14842ab885110d615dc2c24021805a00ac0108027003227b41c1893327663afa3d8c641005a0d9413087b113e20e0c4a489c901921cb49d447b184c218ac016836500560084013824b003225543d889331d7e274c1138d4926fa171c2e687f313ea1dd419b94e70fed1ec6130862b005a0d94a2586112da2249a320c02d06ca098446688e10c561ca4308930b0c82236443b890710c2230c982852d070622ea2c2c02d06ca0e0c2c289488b0f14849e245778e521844a4a43158e6e00b41b2826101924ea217ed0cf216d0bee130862b005a0d9451a86112da2271215ec0df121d0906113852d2d6108ae291923c839709041158577039600b41b28955115624ca120c1cb005a09041c489388483098411580df0aee072c315802d06ca161c49387372da25244b6787f310524ddc22089328457072c4aa88ba839709842bb862b12de072c46888c312c2239c394819104c203942a5802d06ca093c1258905118a0e843f987eb1d2e4bd4a49813b057219cc17e83151181072e01683850aee25bc0d882411322273c4dc87b10a961ca435b822704c2037c3158393045623dc19a88cb03961f743c0870b05f64c8a115c54b04c2037c3158393057a25f4115813d139a1e0419b88ca857b152c13080df0726093c1258747065226f4465813f0f01090601681b10aee0d9413088ab01be18ac120824b1a921cdcb6894912d9e171c2c780c3018e1fcc3f5877525ea1f643fb930d057201e402d85e90b5e09fc19b8329066a21b445a88b1133a261499182bd057e4aca45ac26101be18ac39b802d06ca5b3c3f592f505721fcc3ba87f700b64c344149491018e030cb6882270482152c9d593772afa0ea445a8191031a509ca5348b584c2037c01683652d9e1fac97a82b90fe60e4c10488b511e2259447648b5827a04fc2ea486d844e098406f82411352281c45a886d147e263c48d81910a961aec115496f86ee00b24b2c9952925258e1b2891e8b0f0e2401645858a4a4f144e4457792aa28044b08a3d12920984317854b0aee288c48389a50d6e06444e488e11292089c130862f0a9600b41b28393049e092c39689930fe61fac74b8795027619cc4ca8315131115de4708949044e098406f802d06ca0e4c2bb858503261ad44e4872d1326161c3f5813b0f2a19cc4ca8797131125861c2802c92af0fbc81e4955870600b20c0c5b1030125360399588929703249714947835a1b441bb9622928b06b4368947b090a0d7a4a1c521260d250607a86ff27da1dba49ec239267a07b249dc5532665248e074802e86570caca0a4921852619bc28a491781aa034c2c549138df21954aee932c921f08d496c48e3808a528427448dd84863a0246ac5212a9923261168081265255c23d5c38903e917563d582668ba700e4a4f805d101e20143b1886301121354a4d455f8baa157c2e9436f806a0dba2ddc5bb2db1006e00d91b6916f006cb2e40f9803603e22edc01b0bb522ce00d970e915f006cba048ad80365c8a454c01b2e39069e00d81a682bf006c0af48a38036501a340c01b0d01210600d93b68cd3006c33447d380364b0a3dbc01b27011e5e00d95388eb3006ca9b474b803659220cfc01b033d1d0e00d95808e73006c9a946e3803651ba095c01b02551b8600d941c8cf3006c45141898036062231ac01b25d117ae00d928e8b63006c946458b80364a42017c01b005d145600d858a82d7145431486110e521ad40b588970db515fe220844722bd072e127824b039625f229bc24f04960cac9a844c3807e3fda10cc217043111e6394940887b708cc1d143af8e5a1eda1cec72d238d0dee3158840869701d423c432f88765c62180c57b2c350b2e2df966c8563164cab3428d846e5d8212fc14f04bd0a161bd86348507100c3ac422b872256f20fbc36b0dc1065e1128a64820b0e443e940a7833a594a041c0e907b500b6053802d118a23340fb810511b900b6016808313e207dc0538a2d020b146c9e240838466029c082402d810600b44e48197046a503c4e2419784c218ac12689b3032e0aac30381f7138a146c9a141f78106503c01641979366098406f802d01820a9c07a876f0fb208ac30781f7032e15142a389c5055e27020fbc283014e020c016824f03ee270429a82af234a146c4e2419784c218ac97a887d261a1f6445680df0506029c1c9834906961d4c03082f7050a25f43ca81970e6a2712115c2610c56037c07a876f25ea21f49868283014e0e4c1278ee52352257c1a4872f0ea6273417b822a85070934127802d26aa0a0c06082611186037c05389a529222642141c24f049a00b49aa88c3014e09841558607134a18acb68899083ff46d4076900c838b08cc3b7929325ea1fc443e86ff0745065e13080df010600b41c9824f049614dc9fb95af2805029e0538083005a503c13081970c5607144b882b1050607fc471891714621b8c96a857f2ca107fe15881c5010600b4a07824f049a4d5416589832d021fbc3e8828d03fe0982165c1c5010600b4a07828d0afe261a146c28d09b222da146c2610c561b8c35092d485070ac40e289c511ee13644e641ff93422374487944d067e57ca0cbc083005a503c0e281fe814f020c016940f032e) (ReplayFast.packedGroup 6 0x269a165c40d2d4d01ce03982ca8ae313ac2b88433004a15cc243515b8132024c8a5c021005d24ee12d893aa287089c92c463d8e5218f289ec225285d449e3969736a1eb00e4a1548178752205a241c62b2ef9091e123970281fb0e4407e41198232120a877c2392da91b8e9ab86e290db16bc43650e58a4e300a866c2392692278a84dd09b212a123c8ee50c7a96a54a4244508da11a33ea84dc48d0936426a470c4cb11c142de18893570bd542d6997850290834d5c420508b9a9a2d4c18f8cee96430fdc8ec46898d1212ba58ec31f06362c82505cb1d14151f763ee8b5aa10710e48f6504f822e0882821cf9b088e3e9a81cc44123d9409e0968182a04b0b4c1ad41cda81a07327f0cfe11f61303e2c08601181e1c8a5fdc58b09652fb61b38cc2976b2ed45f6940117f508c61188b34a047408c79e84391e89408e223843b1f95402e05c82969f03146c7c04fe1a43e4444bac920c9f1f25444c24f818a3a147c5f140238e56008c2ab4f258d0a46ea2a8c5510e453be634086e70e453bae05d842e9d7f08a41d14eb98e2e1bea751c12f026e00ba454c71511513a6e09a812d005d32266449270927701a449d497f875225fa518d2f914613a5e10980bf0bd53a0645189829cef1684338490b9216066a71ec5a11b3938c60d389bc9c3f0094a8b4dfd859a5af26f7c6411ac6144c5ee46418a3619026f1c733190936764b7867092fb25f4b7c8514940b05f45028d11808a3faa652c0431fa9328e34685c4945b1a3451645078a0e2ff264ec56f0af619c264dd34b1d1d32562d8802f0012060a648c05d00b64552646d025088249da60cc5231119303e2db869297630bec57c4bad975a2d4458b831b16652eb675c8319063e3252510d4bf135a59ec59a49ad935a52aa50aca2114292c7e253872295cf1674375897a951b0c6c6074a658d221d2a365c6cb0d9e176a454c6051151290636895c2947f1a0c1374a0d803a283251ec55307d128ee01280ea947324ec4b34a37931e221a51aca130e4528ce2bd932a9463076c443444d8a2e11322a8c5510d1a14524abc957205a0fd481a495787f6255a517ca2f222e0fd488f4a2f87f60fbc89349fd93fa346a516c3dd0b89243e48784cf097e3422515d5610111282e6438a0b1a2528a61188a4a944f1b3c28a4a258d424132511c16d02ca3d6a510d04f02ca3cb250fd01f202e10f480d4a1daa2a221a50ad04f1e6926b64d68a14943734448664a179fba3f9c21c8fe0942b0c7464143e78b760f9a509c68f0d161452462ce9b1189283e45686ab834e14022ffc5ff0e451a9e35386ab0e452836012815894170c7459e49fb82da27ea4e0c0731381282611c81ec940f306418c8b0e940b00fc0be4a039406481c1fa91fe94070fbc1fd920e94035754ad98fc107e23f124ffca8d06322a8a4fecc8d063a2d0a4fdc1651e9927e6b3b8f9891fb23f429d49f783c6076411049f585a600ba4f9c239254527c6376896e93df1184235417d8b22508a0bac17d02ea08824f5c8a3044127a6087802e93cf279c7fd858f1ff1279e2c9859720a127961ca82d312f200ba4f1c5b1253927865448ab506362a724efc0bf005d27761498604937f0ba44df49d99cee09424adc95b163e58824ebcd030632328a4eac583062616dc2f049d399d20c6c64849cf8b1612c20e7c5e7039d273605d80b70ef50d4e1a98355055513e627c8218840b1b6410249c9915a14021acc359052d271e7f59103037e41620d4c1a9138b069401749c1895a50624d1c04d02e205dc4bc89a301ae074449c49bd817610ca4dcc59b296526b618c831f193926ae1cb814b044126a6a94811a934f109c366972508c12696a23938b25f9268e0108979009a04ac06b49a18e7a14c42ae499fad22061a4cec4a709da13bc39185532b15266e295931c933308f40a6818280e3115c9af406d80e201b41104997ab1a12124cac1d10441264e70883311021264605c82208e970ca43a5498f886210bc2ff84fe931b1a14356498b881212d24c4c98902da058c82c49899ec605947a34987ad8619c24a6c59704a5154e2a9894c8b77154c2dd45f38aa617ca4c2c5531f1d260e2a98dee8cb7154c32d49818aa658ba4bec5532de925ee2a996d692f3154cb1e49718aa65bda4b7c5532ddd259e2a9926c92cb154cb7e477b8aa61dea4b0c5532b3125562a9945692a3154ca2f46e18aa61b824a4c55327c924e62a992d08cf3154c33c43c78aa60f1a004c55300111c8e2a987228443154c110492783221adca18491b8472563c0c1490f967a12e459c49078aa625341f34905900a1fe4a32483d907a1e6247bc79b10ca3c12478c335250923b601b93e091cf5a34470c4b9099e2d2246cc5d90a292346aaf88b0919b111cb3f48cb806e53b2462ca5714a6130452d48c387e659fa460c7c71d1d22ee2dc83ea916b0cfc4b348b189424b4a455d551101d0c5618a8bd490ef016c1b7486d80824f823eec31919351ec63d887dd1ac5206e25c84cf16ad1f762888d6c8f6314742838d668c83147c2838bda8a9b18a495f44e7872a153439e86c70b7511360c98417089a206c411883b08a61c0c27345858c6618c41304315975a2eda17dd52715ce0da457442618cda199428a41cb899a133c587402b85ae0b6ca944021805a0084015838511cd00ae010802d0706)))) (q (q (ReplayFast.packedGroup 6 0x7b28d7c0b72a2d2fb6a94874d08650c5618a8bed28a646ba64fccfd18a22d842418c9ea8a70cf41b58314a8a333ac6a5836d17a14a76314862b2d5e43c41b68c5699a7118c94e4caf99a631e46108caf09062ca2491c0e71245511e16c9354a8771d0c65141138226196aa15c1bd20c94cae19b827b04f20a9419a802d0be24cac31686e70cce1bb445b855d041a08442dd84132df24dd2a0ad5872d354d8e9b1952ca65717c4333846f282a22da6c5c4d10976362a651c3df1945387e240932b1c3e57ba9f2c93b116d448eabc93e4a22f4fbc2594ff183c207541104ca9a2463fc421d9116963f4cdc2768b1f285531f6654836b18f950e605f858aa86f10ec7fa543386d20e7aa18cb41170a0db457b542f99b6344c1b38c00a02f1c5c80b44e39fe637a427492710b26138aa15c971265d3e167e68f931f623e143e58fc697fb149c294850f17f92fb65f68ceea40b4444b3f920491032204b405427829a12cca0cc70f28311976a94811b06ba0d6c32e95dca84748ec826843b24ad37be6f7850f0a522fe227ec1a309f95076601851117f15056a0a8412a8331c5438d8550a82b0f64235540987265d4aa03c0c901e52206440863ea8033f6c21d90a6a7ff46cc91891930f9648da9f7c7150e361c742a849bd8bee26f24d4c9a929694cc62dd8514a587444482d81bf1fd94a3605e8357052d2a6621d844724b529b654c836714d946361668dfd0e2a0d728c4ccf72d462f72820c6cf23191ff624a8439088e410230ac7fd0c291dce3b98fc108923ce2472c8e512793516456850293a7274c6a245cf80b616bc2e74ba197420c6c5e94e099f02534c6b649498bd2179c8c443e592924a341f24d27884e14ea483c5530442241c073802e991f323c671831b1a4d26462d8807691cb035406985b12661236e05a899087cb2524961431d863a31ca1f1c3e307ca15e470448d791ca235c46d53ed89a613445af53e588b608829ecccfd193e0c645b047dd8fba33da9eaccef16a60c6464b53c98e5a5d129ddc15501d2596a5cfcab5063e2932572cae5173e2ba418e8bc291cb47844728f9aa76f196c17347fd8ffa0eea9bdc3db26f64f4a9d1c429017d3a5e10d8e96a74302dc1105379a6f24e369c68445088e47ea9c6d01f0886406a841d3a1271a110c84153a1a3c647ec21b91f096e7477cb3f910289832dcc5bf84c117094af6b4184cf099a2d7a4fad69313ea0d722e7d2bd0b9d43de16b94b521ed4e6e06a80d310814e368ef843d23b54e064bc80d6a6f3478c8ef844920254d6e06b9278a58b165c9629270a6af25bcb96535385265982968d2d101ad4a36149851496434a345908f9aa69704bc33c52d181660a543024c09972a308c1b38c309763472cb3f90f8801303ac0044b3199660bec26c82fc85f70bec5d88b4306ce2cc217ecc0905f9260e70c8eeb085e00744c147d5864e1f5493844ab89564b6a50cd6fb25a119160a685510c8a1c6cba58a18a67b10047db49c193821182999c5a529814ca637c8542a63b16e423052fd849a4acc13052f7842208740c352f38bd25da2972c20f25c94bae2dc8a3ca5d34dbc0c252e192c2145296cca1306254b46ac683e32b2216fc18952c3a7b6145295fc0132e254ace2fe8601078d4a964cb94b4a543044c16b4d999b3213246c6529fa8d64bacabe529da6be104a94ac3d708d54a46abe80e127a94a3e1069346a51b0ff41f78f9ca4ff196c16b85732cc549de7fd81bd20cd48f6b4083a3219f1cc46cb4507921a147428342fda47a32dc1b58d1a828b123c9168441206100a68678145093200a20a2d0cf028a0bf2936cd2919c60db45e34ccf999e33f41b38be28bab12842ea52598b2616bca6552558972133c5b94d8f9b1a12fc5bf4d0f897e363a681cd03186a343ca008cb6a407480c6794d0b9a1612f425f8b409a17342c26a8b38a4072cd42648cfaa23335546a784c916a943c6315862917213be630e8ef8a1cf43c488d90e70f96446240dc81b1ab612fc5ad51a1a3423a3c901523d98122f0a8bcc21322f148d60d38502a42f00b40f29720a09f00bc089c113209d405e51686349dab1cfc76a450ba4fe142c90b8437202d285e50b8a1b9436110422390b2a467566c2c097809db317ec2194d5d96ba35742648d6e8bff57444b745fb8bf617fa4bed1b110d115be2b78ed88c8b19144be52199bd6111c7695217a4fe404a8f4d21723c20fbc8f4521787ea0fec8ec51bf808a46fa908c71108c1483638193cca417115ca579556a403083c2304a35872e28d24efc8a313bd47b6ab592d29df3187c77c51cd88c64a121aac3551d5b3ab416b51c78d0e1b8a8e1c4eb2d8946e68dc969f16f546e625f91b8994b00fc65251bf807a01047ee51bb8342402a21ac435299d46dea8a973d299d054625a84af02a25e0a21ad73d086946be1b68caaa3531214173478b9762133c3c54ef98e763be28d3c21103d91a2633894c10d1146968e691d507e2472a345c30f0d1619c28d1cd7319f60db45f0519d97be35c41b68cf8a2571604b804ab9949e2afc2648ab89fe73fcc895911d087e3fba895c43708763fda7f9cff3223211148955199a1fe3fac21d90faa31b0b341ae5179841a07b2406c3f7101923ee10788fa890708bc241415f805a057a8afc5972ebd00ae32b802a8eb31a443ac49a78c62) (q (ReplayFast.packedGroup 6 0x277eac38ae8938b2c6c59b490da94655aa479c5450a92152c6bb48bd854a088a168c21b05a107de29681f6903f24ec137478b8d0e4e822eac6a12669171624690608b37170c2094507993a53046a2444d921a141a1adc35b0e9a27120b9c179009a05cc0999380838b07149e94311903e2252132cefd21d5093639f86ac84470934995827904f609c418b82a7053a00849b3833706520cd42f886f50c3a1eac3339447116e169c2d192b9002a1b9c37a80210806088c9f7943b268e57dc21895ec8447100c2d192b9002e1bb437a936724ce0ed430383ed06864a142ae84630446082c9b195eb089a2e74685831111e64d3496187f3192209443ba92cf0f32032494d8ffd27a60992226cb9d1a160c441b38caf154a335c06480e10c5e18a42268c628623463c1888bf509922bd2126c24d081a0934010936705ce195c2e2861d238e166c13f45c5854e093414e85f10b461a542ef866b0cca1c3413f9367257257ec2b79731002609bc76a90410b8a07d40c285d48bf30bec2678cb28bab531c20195ef1036243c320903b1fc2298c064878a8b8b57ec8d5952d13dd093612682a7053a00842ea86f50c3a1b9c37691c70cce22dc2cd827f0126026c04c89f50b8a17e495e8b9d251e15722fcc5a707da00842fc89df1fe6142c57295330a52508c51287fa8bf3008471885f907860b9ca5a83dd239a4d8a1e1d62d2b9a0f0c71045f9a81e4a049a392848bab09342f84311a1e25a6c57484c917790936153829d0042177ca4e91ab0e1a3be41888273012602644fa824c89c71024492424d8cca026404d80930bbe1c348d5949d0d2a168430383ed004215bca5984e3049a1cfc60784630baa22f42fc82dd2a42057c51dc541005122f61f5802105ce5014a9088bd13be532c51d904717622dcc9ec87fb0a56444251dd4cb233a0bec64f84bf13b30dac66348bd8042156c2a08e81036203ac04f88bd13b2283e884848d221d2766b3f89d9204122f645e90e7091a438489985af091a4cd401f8ff4917b59fc4ec902f201240c43e5900c8bab15bc2d094b301260fb445e8e1f0baa0b7401445d587da175245ec5a1296615bc2ad85d524fe28ec08945d587d60b9ca0285d5117a2dcc3fd48bd917a283c90345d5a33236542ea95c721b93656246943722512dce2d785ad22ba12348b44a0fa7fe22f62469253087641223fdc5930ff61742126c0212966138c2b7869507da09344ef8a0f0c822dcc45e881b0d0a43dc5fd82e6917b0fb47f994230812164c129879b10ca3aac2e885ad22d50936010870d049a50e4342898a89c73a5c2c143118bbe527401091ab1df21c3434a85a1054e0a741f6827f0826170c70886871daa1994b8d846b07ae0934af796c500520b749d682e906224a043208b731f0a206c271816d1179093629c85432a1e542c12691a8975350048514009ac5a002409c49df83ea49cc09789de8b8b1684ad786670b42563412f85c506864d8a5b9c50b16e5143e28d850f0a4e36524ffc9ff14b12376062807b11b925d64ba826093af2ea44eb520b9cda534a8e3c24b27c90d5605c8354a24f10249054ca3865a471a1eec68d07b918ce3198ca2a16b180c9464c0f8e7e2632573c6cf26a527a612789e8849b22b485a401b849a006a454c71b115128c62fe8c0e83af075c51849e58de22b9a4c3c24f13c924862ce89868ba70fd42e946fd8dfa2482313c22f224d141e283941c8c4b189431387928b37166c46c4077880e01daad7ce9725b12ea618f8ba8940f281c61a54398426086ca1c55a1a022070c0e08fd88bf326a42fc961693b300f44ec5011a126474c0df901082bf08ec0af53a19d2e0c42256c4ad044132a64de93a11c41020e041846a8bab32a488d85d521b95666509846a8cf3096c0348678ab23248c2354097812e562e048802ea7df1c3c9f7558988d656062038460aaff148cb4a4a13812609a40a980828b8b284c28a87430bb209ac1ec85c4aaef08d4b054a0f8ade52cc507557384ea55ae9b0826eaac3052c3cbca130f2d5536187830d2a731c3cb3555378826118c1f5503ba07641347fb97591e8154ce54380c915c954c613a958c8c771cbc31d52e9881a4ba21eec3dd095d298eb378a6315360d9c5375491a7324caaa0acb8315ea0db459f4cd7a82a524425f8bf506ce335aa96d4530a85549e26684bd1ab527be4f7846ea98f100ca204d678a26359a8c7cc0521e250545e149ef880627ba0efd4c70629074e0ef81d3127121ce66a929b10e6463ca8e913eaa43069c6a2551780d61024ac54bfbac5a57345fd54ef85220b4c8ad54ed847607b2a73c0df0dc9534e010858d1165532e5d18bb915da2f7c2418b8ea98f0bec26d82fca97f0d9c6104aa5a97e292c26a8aa4a97f29b426a8a4306ce2922687c4d51a1d5246a488af4a95f12f452954ab8dce1bb44bd54a1826e162c7f84991932200baa4dc7f511d55246b508b3ea6871c0c9a14ac78c522b1a5dacbb517313a0609b8e80963f25c458f548b888a59fa990c36919c5402e11d81f32642402aa42c5590be61882144c33f051151be2c6961ca8cb00e40218f46a8bf3fc495f5459a25615bc2d0971b2cc61182a2bc0d301aa00ba0c0c0d301aa06029f2c6e70dda199c9f2534b84b601a49a54181847204ac0c04defa7221d9c70846418c8237baa29c215041e) (ReplayFast.packedGroup 6 0x197e39b838d063619dc32f88eaa5b32ee4665928f199a4a64119928d199e0d9401686070c3e1874b4d831b063e540cab08aeca587133466652998c562e3a428c851251f4a343358ccea31313348c4414b82960cd419b8aed10a31354666414b971e4a34667814b0cd62f820a5cbb9018229a49e992930fe2214411985050e66155c1ed8bdd06360c7c2ad95052a062bb40a5832b1346061a946d28d2c9a2ee2946c36d2ecd108e9b587a10ed61e6495d803d0bce02942119389019e137ca9d5283a83212ba940c20f0436060a93fc33d299d01ee006807b0c3548961a593909ed30ff43aa48f780ba0dba1fcc5932ad20fe447b4f058b260fe4777c05d20c93a061fc8f048ed3028c94c87690f9a529c067836b2ebd341e2a88ef89427115c20947aba7364a0418943d9896600b448b917887030f6429a8381051a0e24173811b0b8a0e2404191a70f560f641c082e70dd21bbc333828d0cde1414335802d281e341c002846f14263a04167915b01a60aac8bc8273052a4b62740c079150e282c4ad936d10a24a4cae287f70395284e0168a129a0f0f6498f91a7051a020c8bd82530f3a1f341c487ab07b214d41c082e702361ba437786670cde1414335802d281e1b4c1f69763119a3bbc509840900f211ac3a18e81146a341c4ad4e81813201e42f186131a0e0b3c8ad89231ed1341e54392971415284e13f9361127609bc28a846b061218c439147ab87b214d41c0838905ce046c146909a87b3469c33583810f5603541c4802d01a64fdc3a5940f05ce583414d89a908de489423543818106469c1c4802d025e0f64740838101a64d2c0ee81d10dc209fa1c0d1a707b20b741c083890cd60a34a0782ab299e221c95e43d9825e503c2378d0722b604dc1c4802d025e341c017940f01060a3423783d90af211ac13f8a132ae5341e1c491a703ce3fa41ecc535071200b4a07846f07b2102493f866f27de341a93fc66b281e4a121ecd40f0712020c146846f005a11ac20983d924e719bc3338514a3e71bd40fa428d851a28c645e9398851b0a342d291a8851b0e249b381f50556169495c8015005a514cb979583051a503c235428d8b4a100c23087432c86195c1c0421794ae2cf4585944d16f5020e146859d071200b48f985d90bbe469ca0786670556145413d827d04ea0a549a092730dde020c12f859f223656640174083855617f41498295010628c410b8017026e4eda10bc02d0b16085ca299588842f4a0c7f84083805a084410e8217014e04dc041802ea4e70a348d38389005a09f48f985d90b3a199c1558515052a09d43d59273250204bc09b875780ee00ba146c27b24fe503c1c4802d234e47cc1468e810eae4a342ef9284a51b07440ee80d5122e0884941c12f2b2149fe1c482e704ea1d5c8d38389051a3ae49fb80d30b3a00b48f985d90c6a177ca0786570a2a0a6c13d93fb0c0a4e6c16e82d7296a58340ce898f244b59a49424d97805e09a416b4757871247cc06980d5013600b411c827b0fa50a3606980d5071200b40f381e3051a16c4b64428d85364fec29a80c123e6177c2e3940f2b8a503c14684cd09aa295c5858b7b244a4f4a146d40f051a365c2678b2f16be2de45c08a5b0eae2c3a6cbcd972b0a2b6c63480f5244b1ddc1bd51f3a81e11ba8d3c389281e088c2374217842e469a8e6c6ef0dd225bc97051a981aa4ae28ccc7330d4543fe87f8439220d32262cb8c889ab315242a38d58a31f22f4234516ba77611a2899c03d1cf20962878d4ad27ea5d7a4e0c62921e10c2e10d89c082270c2c089511b826e014a71ec6f51c79171688d849b0b89446e88d848f20b943de126866d0d01232606f862b119143ce394861128d543c6070822d063e5a14873d69b0fe61dd441495b701e93c5e203951a920b24149694ecd8bd20a3a6fcc3c726ad376e01f953e9a0f525c2574ca5a37e32924e5c9cb272d33feb39837a846308c467b822f16b508c611b823099633c5c6ed8df8977b37ac2228ecc832b33fc6178cb11a0e06545de50e3a506477c24691f29d731c4475c50e18b72101c87950df92a25e0a86ec53328e9362e04787a89a6f34dc2658d8aa0cb00dca3f4997932e26a2824c06501d541061ef84b49f870ff47e1411d842a047281dc391071a3202818c2fd09a20c52817c8bd29213f0e1f78fc2a057394487594749f273e4c33e8fcc838f089c06481c6a04f10ec8b35023a76a5ae49f1502195d60db4599500d9ee2058c832500986b2058c50b4ffd9e6603b47cb4659894e16fc32c86929fe704ac0c14fe9852a0aaa7f0c27b03093e160a390269ed310ac2304119a9120464bc24ef98b760fa258dc3fd07f63dc2300c49711190d668118b1a843302e410c860106b13a5e6a68cef0636325a125c24b00ea00ba05dc0bb08613a0638994209c6356e47b944f389e63baa54cca99088248c270fcf670802447a646cc8d205536566ca903520a2110c8264d959b2a48fc22292629b2b1124223923a9aef47e484f81bf2039335e2f488b4998f00b49c3837f15ce15bc28a4caf88020fd47b44c9fa1be438c2208fe894530a345144aa1851a327c1168aa0823b086c08e8922993f0a345148b3c98c708b4a044bf5a1ae111c7f24b73a0e6111c7eb4b1b9f823ee42208f3884ab1e8c12a4a29846a28a2552c5f3266128961d283a72449))) (q (ReplayFast.packedGroup 6 0x20043279193246e46c414f973c82af05cc21c8a99298a001421e85970bce055c010829b232602a41519207147206c40f381d903c642e449c80410f6a22d493891b302b61e643d0865719aa1df47668129067a03ec16b802f015a26aa51cc2a3240e165c14d9193015200142f3858d116a268c85c80410f6a49c48d987990cae335495d8ecd091e0cf491b82d72082558c82248b58546481c14d9193000a22cc13983ed081209e48b29229129a1e6466a88051d9a22c419f9237132e46ca0abca9902e610e4a628fbf006e10f42cb85e724e21e6440292bb219228e485c82e505ba481c8d990eb0162055c8c988b5246d28e68648a990b2e05cc21c94c51f7e00dc9388799257620140b98439298a3efc21e848f246e055e818800501ae163404f80af068646c4822849f09da156c9c08157095228e4914916507ee4b4a864ca990b2e05cc21c94c51f7e00dc93887a10efa10f42f381b103ce078c0f590b9240e0a6c8c980a90f6a46cc0028163091e04a491b80fb090a26a416c81572882265c4bc824aa08b179c29d84df29b21092777c1631ddd10f60b98439087a48ec22094c520992a660b98439223e05cc22094c51ff105ce89690c902e641143038a990b2e47bca2e972f1f920fb4201898500ba490a864c173208a181c54c93670c0e05cc8228a99225a165cb9790cb225a51747e4816307da5574138917082e75314918844324ae48c40b9849b219541062c6834308ca24760a68979123940c62ac86ef0a8505ce02681e7043a079c026859502b6268c2c68fc9225a0ff4aae917102e60174921848d24a60b741a58342a04b058c83241739e26163409c898502e647ba51fc377147d09261d58248839f165c0e74f6980723da229bc5372ac112ae10684aa934708444d14d37881234da185c71b0615404618b8380994b1a348204aa1876a3292514c0e72dbd06960d29024944b2a841aac5551451045e08b835487530ea4512499583ba08444ca4bfb846e55da5f6d2d524792ebeb908bfa955315aca2c46158b2a18521f2c02d07c928fe01689f480ff01fc5f644ab843612aa46cc1ad0da2598242ac73f0d5a3b5451f483b86520a2a3c1c3910e4e19dc385445381c2064c20b81c70f06208c41d84530e0621522eec5dd11b1089611282270452292a4ded5a12022406c0de909c90bb22f41539491137a338c6928aa90e6e181c42e96cf0fe221aca4a8c38937b0e141c0813323e5217614e8385005a187c5d7885d06fe54a445b8215137a11a43a1846109ce11ba771c59702c655726b8cee30e6e1cb46b84ee399f21ca467e4edd9d36510a749c70d235618126cfcd9f09d6160470c84872b2a254269bc4572aad14661ff85911a6d073e22080a526d6073c2f38441226614649c44e3f8d4205b444d4d37ab62002c87a4a4180ba00dc83292712eb21e642649706930b05b483246f3806e095c3cd88650b2616bc1ff8e9309aa557234fc69f12bd168e2d194988ae717dc275959b25e2009424389850ae61bcca5944b7ac12542c2308715096d252609290c891672a3c739806500ce27da433c015016654823abc07f148207a42a042498492219a355d35f061d159e2da931d0bc1087e0a9830c843b3bf406b421185c608741e08005018238fc274879b10ca1e6495d82dd00d2087c3ab808f23125274151829b054e084435585670e321234ad28ec88e3349d479545678b3201a42b395a51bca3b82355ce7d03ce0a9c14d82a3293a00841ca949701f2137c04f846f055e11a481884511dba3b8c4a484248423008438c871304221c74026855d1a6e4c4c7c2949711661aaa8c4c27d0eaf4bdc10fcefd21d63bf410e871308de51d4728421d85c601a412d821d0422462413f8187004201a412d821d043e013477e8e51025e1d5a8c4c021009a026c0498efd005e3bf40978e508acf3a2c75d8ea1116a3b2214bd4db052d158e20085670ac64efa827c7290e6e0dc2160c6bb058250b2667c5a1295506060108180812f08e40108a0928c6025c9874ccd847200840f881f5261e02bc0ce80472b15332e13e8184997708e4099833b030632b611c802106fa516c9a480d50b612f6e01086e10fa5214616e874c895b12b43914361834e121a089c22106c2044c3914759849e534405e904e8a9b149c982414b829621443ac8367166a0cd41d9c54d251a333c5d7814b0eb20d9c9478ccd10a22cd41b28ccb0e5e2f6cb7482af19e633d41d9862919e2118c2628ce297b74a3c8c48ccc8a9b052c3ac8367251e3334a818677251a333c3378baf10a22cd41b28ccb09a2338c2a685c7013609fc70892e908251536397838f099a33dc157846319ea33c42a386bf0a992ebe0a5875906ce4a3c66688bd152b13446714759a51a333c3ac866b19991d666568a9519961cdc3ac95030cee0c6c47587ef110a1a8c6568ccb10a22c9c54a87592a060c6c47587eb25ea134465d85c7066a026c13f825b2dca307a3acc4d119762144593956323110ece1c785130765052e5348bb9071a2ebc9468ccf06ca332c39b928f199a4b0c5ee873d25324b641578bdb0a8e1afc32f95052a061d6436186fb0a0a052c1d98bd90d221c8c2fe82aa87671afc2a383b28eb34a34667866f1772332c9478ccd25862f7494c928d199e0d9496c82af17b6151c5d786bf0cbe540c25e875917b1) (q (ReplayFast.packedGroup 6 0x4e647ed90a32a965bcc5d48e3921550b2e2d190ad20b6164c1538fdb007a09e41399271212641ac3cd88650596569485145a384fa168c85182a71542416c2cc932b21263d3493887a10ec209d47b4906a8a1309f47a642c5805a1a1c41295df04d619b43328a2682ff023c0bf42c3811e02540d44077882201da131c173247d01a601b84012ce90016034972f000909164eb89c516cd08462cb955c80d322f40028403081610341f6800504224d9c03482451e56374c7718e34848b3b9c03485af04ae4f843cc87a1100a1d8412284c925a6370c43b8e24848b3b9c12b8799100a01a42d793e10b2655746e184bd25a508460348e631cca36b4729858f00b6084470694bd02c60dbc44d875b100a12f4a4f4211a6ce00120ddc4bf1b21066e112961313bd03c60478095005d02ae2cc803f24e21e84223879d0f9a1dac3cc8cd51b6603c44b5400583760b14002819b0422380a002c1bb048a0b140558e63000a030401f826309d21e643d0879d19aa1dac3e68509245e3cac14c8e9f1b6603c4a564263848a0a94002803f01820b140dd82451cc6368c1b28069245e3cac38c82db1d6e040427492c5093a4e243cc87290f8e0b84a928ed1262a0bac4478263058e0b0c315864929250b1616282e104890b1616285d5058a391c00285091da615a61fd88cc8a130a9412243978d424f82162c245054a01a40028509058a00fc1cb4395993a34da162c069007e111c73282570f362194ad242898b225092122c0050376091414e839526560a9c14e8e471da23a2c75d8deb008a095c3cc8cd5100a1f1c45e8289296e12347644289814601a4750833f051227441478ec50ad20b14234825d08a2115c76183f1109517560cd82111bd50e560dd80ab000a0e547708e63008a49c43cc87c70baa06ec3c680048bab3a7c18b80691d6e3794175833f0ad20b121cac245000a142403485af007e175435083fb087611149f08e5f1c72395a122c1bb048a0e546e980051e5614246d28e62872b09140dd806904b609fc00282450a1203041ca82ab299e32c417185910e260ffcaa5967f100639247068e570eda0294bb547139b5a36e46d487131b8d091613c8005037602ac284839501820aaca67824519621c747318ee11e261c4c71a471d800a142406083950556533c658803f00d216bc1fd85d52cfe391a389c1bd226509160608cb1007e01a413c82451da60e5c795424584f200fc03482451dc23aec1cbc5af0ba9091616e8279007e01a41cb85af048a175475043978e261c743568069072a0e5c93a8e631e263b4475b93892cfe44cc17586d309a231f2122c0690b5e00fc1d282451216395c05285e707f60eec4378ddb0ff20dac95d879329fe5b343238e5b09be4cda485c3fb2cfd142687a890a837709ec0dd800500d20e5c723827d1b5a142497b8f6907fa1d6c5d688052536101c729826711620bac7424509977a177c0dd827d1b5a09ec72385091c9200141ca866b02da0ff45928b3306d22d4a5dec27d04f64bda0ddd11f121609ec2ce8bbd000a01a413e8db709d21e643cf929b0fae06ec6e783ed29ee17842dc8dc304ce0bac6da94b729ae372c24a8da89b9f2334b3f8dd7088a18b46e741bb800a1a548128497091a06ec6d48dcf1b9659fca4b843b09d6371a71cc5f71cdd06ee034902509a636a40dd82dd1b692ef613d8bbc9c2704040944bbd800a01a42cc80451c2649c43d08761177a3da47694bbd800a16640348045223e49c43d087611ed253345de843b0dea26e47624e13800a369622394cc81e3089c22392a72b3e529c4b5975f0a561ca4078878725b914261728da5033609f413d800500d238346d68e4700b605841528e650b2a111c1fe85089b4b0a94002819b223e09f46d2827b06ca171c71c912d0532384a71cc59900d248642238dd71c72016c1db8f1ca25b166412c879d0f9a1e843b5879919aa0e94034896b225a375c71c805b02465d72896d2f32b3e529c8af862b0d6e1ca4295864326124c52709d0251c25447e06090f58422066a5fbc4bf09aa2fda865c6e90dde24ea864c9610d593afe39b8ebea18710041b747af8a9e1ebc054507d8166115c06b84672eae10ba822c45725cd40f622092aaa06313aca8a40a9867e02a4766419d833a13dc9f5927aa04b126c0024cd7a0fa10e483c45838c560ae2196c32d0b0517462d683f50ba117ce28a86350be61bea45ac8b5089205cc9b38cd7204a493495480172f06123c9245025850605ca66bc283218522d645a8ff88ae315c495c8015002e48ca54cc59719ad28e605b8923086122d645a859702e60a0c81e945d1e8601741fb9024887b01741fb83d082e705cc21c8441053e40d454c8597087a22d69b38fe4887b5cbca2e83ed08063d0c777903c853f05cc21c94c502ae013485c829f091e48da14fc17308722a6421e94c502ae013402380170062004c00a90b91f7e165c93887a10efa179c45a87610f324aec0b1812903620a7c822800b09160dba14fd0b91f7e49c43d0877d02c604a40d89031068646c43b087990f8e33542ad8531290228e48f082d905c20a7c17d9206947313bc002880d245212a4253899d0442229c07548b58f421d843cc92bb000a003c0068103020248dc8d991b105b2137c27691e1084a3c7422883ed08ce156440683e724510a7e8d9833d0592) (ReplayFast.packedGroup 6 0x41dc77c4dfba6ce3fc26eed3671bba379e6f38efa9bbb37749b38ef71cd215846fd8eec8ac3202440a880f0f46152c2a380a5084a15847c74dfb8bee16842a494b31cde1b9c37b86ed1de600b476b81c31be311bc234940f08b215445e54ddda6ce37746f3cef71cd2203c3d1858f1f1d3786ab48e4e9bbb22f477d4da79b4e37746f093671be1378624b8e01091a37fc6f38de11031379e6d38ddd0caa38746fd8ec52e2e382ca718de69bc31e8c2748de088f7193c083847a9beb17dc66797709b4f126c6f8972f28ba167c1f684031b4e49947028df51cd2058caaf94e0a1271684208966320fb2484bb885f58bea0f1a83bc54b0a925c124cac06700ca265278ec0b301623c72835cdab1c7638ac1f98439083d416e01c80431b5541064598147241540964d196649ff3152c2a38d211aa20fbc22b8f029fe70fdcb888ef69fe34dac7274fdb9b9a09f478f4e878a9615247434fc38882111c7764f8f84b2393a7a6c403080e3bda795ce591cc215c472e4ee79dce3b2278ece911e275c5c7764ef99cea09dc6e04ee7a58239a2771c9a313313b861f88e688da31b44b334ed988ce050c2ac83e684ab09544074ed3807e3b22768c64705ad3b262ca92b087e7152c2a4805d07e60f3a762c43908393b0e2a584212aa2206275dd313287e08f439f899d2eed212e2a58cf10a8a33dc2318ce3109626ce2698b349097152c678854719ea1524679854519ee26cc0a3823d029a001419a8f8525160254047802f1246069c42593a29d6f22f414982aa8e27268c06a87129d43488cad591969d3f3cbc7b384471ee53a1687d8447220d39967cd967f1ec5246e0d18239029a277c6ce845f096d060614c829b237607b20a3c1470266026c0c0480384665b2a2cdc59b2a6d051e72482791c92051c7428468828f392404a891b1cca392411c88030306051c010802f1d170e0c9a44e658042004c00e81491b4a278a48dce49011e392411c84691cca3a1401088030306246c0a3804701a600ba401c021026205c44014e858472008410d806501ce3fca732c2791c91398e0108095011e200a72fc6610111396e15293789caf395c1fd8fc29caf395c1fb83f51f7d395e99e92289ca704cc0c24e498266391e19a818483035d1c0a4930f04720e0c0c081ec931705344c592ee8f0b1dc43c281c69c7b176c3864e35a4d2104a712c3852c0a1bf48c648fb829a12c447d84609c1b053411e845708b604641104e038e5251ca6fcc2991d2537ae2cb938524e1379636186eb27e50a1eab48037050d24767fc942b22250016002891c9baf00148204dd3800a43222f9c0050be5367e0028d9e82eb00140ba4dcf800a4a82089c005022515ce0028572895b00142564bdb800a2f6a667c005199d22ce00288b2939b00144e641d3800a074a46dc00511b5372e00291cc9a0f00146834dc7800a38f26e1c005250536e60028df89b6f001477c4db5800a437a552c005154900260028008995300146544db3800a52826d6c00528bd36a60029484963f001458f4da5800a3fc26d1c005284d3676002912293ef00144fb4907800a241a255c005095519160028644930700144c14d91800a4baa658c00525f9325600292b298fb001476c4bbd800a4b6a2fdc0050bf517fe00285fe975300147c74551800a154251ec0051b39289e0028c9493cb00144f249f3800a28f21f3c00507cd1a9e00286a693e300144f849eb800a27ca4cec005133901b6002806c8aa700142a945bb800a16ea32dc0050cb52606002898092f700144bd4979800a25e24b7c00512dd259e002896693bf0014951477b800a1dea4b0c00512c1254600289508dc300143704939800a24e21e3c005078d1c8e00287228443001411048e791ce134c25d8b6c93af00140e88ea303ba154a4e8d1cb091a47424b8c0052ba225c24e2c22d278d25ae119862901c2439c4754877800a01243708177027121be1138229153d212e00288db1929200e002823913d51f960028185012a32523f1c14b04ad1e3641d964f1d351c7619b837705890f8e22b83e28e33038406f8b91297e5aba389c0212199192608081bd0251000e19f85970db217a41b987e30fce33543cf828f000649c22d1c0410fc91426708876726bd11d6002859d1cde1bd445e96630ade17d41e394f485970b2c1fb83ef1f510b2e8ff83fd1f55095e23a90a304ae167c8564257a0b611d485182cb215e14247a685a32156095c7ed936b039e1e6432490a7100a0a0c85286d7a58e53f212bd05b0a123d3401b847504ae428a2d1d05b0a123d3401b84752146168c7ed825784ae19249e145a388ea428c82d85091e9a0b2c857936b0f32201495d86492a12168c85346498f3621943d087610f32201482d85091e9a00dc16590af0b2e11d485184030baa4292284c47528ba428a23ac6491e9a09cc002906b074a0b2c857905b0e261b5c85280630b66142485688cd1fb659fc2218439053642ac853907709d21e6440294611b3e0f4c23a90a88daf19247a684090e26416c02282cb215e16544668fdb008e1b5c1dd843920fa429a284c6490a111c4e3248f4d07f609f48564649a0b600141fe82cb215e533424688cd088610e48548fdb2156367c85345d5a93e538426494c88b470a0c2b890a52eb642a2165c5a3215a416c1658f4d2ad21e843d982a7117a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c0a886851b4e004420e8e23012e075c1908745113223dc7e18da700221074711809703ae0c843a28751113223dc01083d70a8e15141d6848f0a72364c77886f909aa06745048b7491ef06c401d85470a8a358c2478ef1018613ac776489980221074711880b89323bca3a8c46b0e8b369c20e8011012e075c190854b0a8e118ca0788bd1df61d146bf8d510c223602190ce230a960c84231875117ae06f476b812510162d523a8c54b0a8e1d445f38beb117a3bec22486111de614c45f747518a9606fc0de80c91de63b5c56486f9117a5c7c56543218a9615141908be9037a1c1438081bf0a9615147798ed70df2361436f88990fea4e5c68043218a8a1d445ee81bf037a0c8477947518042151c2a2875117f22ffc45e8efb08923f0c3088ef308b2109c2788c030dde19bc2a847518a8a06fc0de80c91de63b5c56c86f9117a5c7c56e41d7812e369c2a4854503ae09345f98d5b01922b3a126c54b0a92118c5f28d4f01922b0a0ebc0970022152c2a3854903ae093423185331ae909362a385490a8a361c29a8d5b1b1a22f4b8f8d8883af025c008841d1de609340fa854b0a92118c11d88bd1a9e075c0f74097883a369c2a385490a8a025c6988d331a3e2ab40648bcb0e8b14cc0d1823b03dd025e20e80111c46369c2a585470a92025c3a28ef3037e2f245e6892d178e10fc2248eed1df6109c2d094b30dda1b146f84745812e10740088e231b4e1d142ad85590ea2388c5e381bd024a3b5c5a2880b85c226623a8c54b0a8e008440580c917921d445e6480b8042152c2a38aaf15561d4624783ad133a3bc23a2c0970a8a004420e8e231b4e2f3c0de8321a6523b5a04bc41d0022388c6d3854b0a8e151404b83210e8a34ec69789db1a460eb62478ef10caa13ac7e18efb0b42106c3a183ad01151d162a38533028e2d2c0b284d51d820cdc69f43218a96151c190855b0ab214cc696845d08be123c5d48ef08643152c2a385451a7634bc4ed8d230346115c22e83df08be3f0c4f58efb169a2df42d08165115a1a9c76040978022369c2a585451de6025c1908d2f08ae3bb421f8d2286430044779841d1b4e152c2a3823b03de068c69684571a420a1e21f8eec812f0044779841d1b4e152c2a38097281e08ec0f78215034634b46908aa908923bea04bc0111dd21074ac78da70a96151c2a28d3b1a5e276cac981a3012e16842ce8de6812f32944574011883a152c2a385490a8a169400880970a0a0c843a282871a7634bc69989db2b26068c457874303de0f7c90042878a0a563c0fa8403050d1d16008958f0a96151c2a4823b03de068cb97840308c651d4a438d74864300442828321047607bc97c84632e5d0c8600882830a0a563c0fa82878b4a0934258808b070e5302126c50503ea0d946d387090a9215146ad84491b122b3cb688d08812f107400885a50a921514126972f0b3e4aa4a2e840324ce005400b8019050e0c843a28415051a57ec41a83111ab6363404b87511c750c462318533085d025e20e87050e0215242a280971b1a0d9436f8311101520d66e1975118fd202e2a485451ab6112c3a8c6111b11025e6d385490a8a45e404b84b116da2b3c6ad8a111b1a048446e8d890c2237623a2c5470a9215143a286f92bb2503c8bc84b11b0d1d162a585470a921d443388c7f0ca6370ca86950b0e891d462a585470a925d443a887450a711d46a8583370e190c869548019002e5cbc20185a523620d0c2b884ef0a6a141c045838322f10a1e2d285490a8a383c72a8daf02c641dc247880b1cba20d48d8857109de137429a86950a0d093600881b11b4e07d47198e61007609341438f1108820a9479442878b4a0c846e882831e0e41dc40787a32ad2167c793424d8b4a0c846e880c31e220a0c7839077101e1db4a5682991d39030eb8580858c2e1d22008c0112e5e102c20185a50642499c68e840b0806369c04280c3049a3c2c0b1859320ca01eca97424da0ee203c3b188f68187100c72a907700ba058c3a8880e810b102c20185a5064237546d78dc51cd2203c3d195448023369cb97840b08061694190828724ce34740088dd51b5e3714734880f0f4622f49b58dd8802306f49548019002e14142d2848f00223c0c76d857123620d0c27786f90a0e150c34282e1049900460b1848f074e41dc02e8123101e20243b18815010a0324061970b0022090c79542878816100c2d283211b4e34740df8e611ba23c1c7938163050d34766d58e271c6e383c2c98a408e8b118c6ba4561887e5c2a20ecda70ac237ec7058e1d0e8a107472747458a96151c2a28d2d1a5e14cc68e8bc901922aaa20ec5611bf6151c2a4854508ae117c776841d1df6168437a87451a76276c69985432a1e0f7c6d284a91a891d166fd86f508ba41f477b85a10ab236a46e391c51c09107601e85971f861d1420e4e1d9b4e382c2b08dfb1c3a3bec7278ef308924dac3d0884713e20b9476b4e1d8ac237ec727803d0ac237ec7798e1d29f63bb270ec43f2e1620643b697752e29382e6d385611bf610247a68e059b8238062a4854505c63b0472786a102da55a441cc83909b937ee20183c08ac315846eed3671dd127c62a3854503861b642974561a6ce37742ce8dff101e1e8c6fd8efb0ac23bb42fb94b31cde1b9c37b86ed005a25847a4971b26c611644f84dff9d0e) (ReplayFast.packedGroup 6 0x5014b9f8d6127622764b0343b3875a0d8c0088da70876111c1ca8f190a6216843168da90d0a50142468f0e875b118c0ce8147047a0d8c0088da7292e0eb46f993130e1e157431683b30876111c78c43b38a8e107469043958022369c21d84451e2106761b180110a96151c0ce83ed08c60f0c6a883b30a96151c6a88b550e0a080c29885331aae0e545eb43c38022369c21d8447117a3c620cec3630022369c0ce843b088e111478c8f110dea0b9476f83c307f60ff478a90931b910f0e37a836305ba3acc2d085492e62520c3168da90eae3a64342833f197906763828547040606746908b45078614cc2988bc7072a34a21e1c19d0a8e34841b1801107674e0c3b682e305ca0eccb3f8e4a833b067400883fd09ea0b9429982dd2e7a0f0a27ac36327061db41e1c0212c5a4afc0a582e51dba36ea1cac627109506762a3819c86c7151c1b183c3064213d41ca845708c618843a88b5909a634823a8c4f50ea21db617294128ea30d8c1e1832109ea0e5422b84630c420b7400892bf28860b94b9e814b1db6392c4618dba8c431524a4497771a3e13446af439589ea0f0c1b182dd023e0b8c17286f1055e504cb9e87450c421d44bbb839525151d46b1692bf21c2303c63f84308c430f0c27a82e50de2504c31047458e0a152c10181fd0e0215245f28d7b0ac23342378d5150555188616e82e52e7a0f0c27a82af06c60c84310811f0e0a152c10181fd0e021d143788bbb1a0a5abcb0347458e0a152c10181fd0e022bbc5b482fb2c0d1bc627a82e506c60f0c19082af0a96355c1b183c306421c142a582030c4e2f5a310c54b0a9252246a744f7892e3b3a27ac54509ea152c1b183c30642354a27ac45708b611641b183c306420fc400883b50a8a1884a4b84f509ee28a421389ed0e8a4af434283c72c22012437847458a8a27b41f8943f0ef64fbc2ce86f19426395c691462188ae0d8c1e1832107e2151c2a284af2ea212c4bc28715042613fc6c984d516e913c6257953909610fc62a485451ab50f0e2fb84ad0b420d8c1f88655265e525c17284f509ee00b49f78551154a1164b1f9663002a50fc8d383c287e317dc25688bd07e112b62d086ed0c410fc60088363095a11641f884e10bee168437886f70dce00b42a844e18a9215142708d32895b17dc2d093630c410fc62fb85a106c6369cb988021281e1cf43738551075a13fc105855c86c738b41b1845908ae0fc423184f11c7212b2278cda70022111c2ac848d1ff23c0c2788531050e36e478f44ad9c5a0eda1f8c3631c5a00446d385470a9215142568d5b1b0e111c2138e6f07e112b61b1845708b238b40088da702a25d44bc2870f1b8e0edc22392bc86c7047c16e8e2d06c6093406c81512ea2194420d954e86c709340a184f30e8a156c2ac83631c324bc425647458022369c2a585451aa6111c71c83b68de317dcb98436389e603640a183630022369c382854b040607f4380855b0ab214cc298855307ce22f41db844717ae33146ab856186d6581a1dbc3f1002109360088da70a96151c2a48d7511e6353c29983b7049a34aa270c5490a8a0edc6ad43f1891a3c8a190c0111b4e111c2228f2885bf002cb8642879b4e004401f83f11dcd02ee71d8ec31c1d025e0648ad48023025cbbc8010812f00441f68da7012e3bcc05d8ef70b3a09d473a82df1dda10fc2b0881910261db44178e871dd216e42f08e4f196200f41908e91050e3bea16fcef309c20b7c1528efa85bf0b7c01086ea85bf09d473a85b91dd23a1c16f880e8dd716741f685e10d521a942fd826089c30fb40168ed70dd63bec22484e08dd716742fb8df529661aa40c486e712c113864f8884905bf1e8c7f84287aab25c5205dc0971de600441f68da708020fd46e08ee9050e393c01e84e11df602ec776843f018606fc0e18e2305be3b5a05dc5f708ae51b405d91af02ea569a270ce4f08924dac3d0884713e20b8476b428780220fd477484011b82171c04b8da7050e210c42492bb0f4613847f88efa89c3545c0358ef307da16843a886f70dda1b9c01684691b6e1c8c6838457094e178c77684e11de10a1e00884011b820fd477485c7050e025c779801107da369c77d844913e23b5c3a28d3711321bac37885ba8e8b369c3a28efa91333b042a5854508ae385469b952b143239d464e8c0f19420b6c1758ea8850f00442008dc107ea3ba42e38097050e369a297d1c50d590a1e77983ed0a8e15143a886d30dee3b5c23481c308ae0a1c297475187da15bc2f888991755025e00883ed012e3bec2d086f52cc615bc99587511dee10041fa8dc11dd22eac3168899981e11ba3a8c6f520f914e622b806b1db1025e008809707da11a2190cec31dd9025e00883ed1b4e11bc04b80111b4e0c8429c87459dda3b0c72745398a62156422b845909e23ba46dc83f51ded0c862ac80111b4e151c2a086e906420eb470696591f861c8c342841d89a235921d6c5470a922fc46ac80c915990c866d380110a8e06747e184571dd20fd47f9409787da11bc2ac855b0a8e152498f81470a66025c2698b6a812f151c0ce8fc308ae025c3428150833b134c5ac409787da248477b83f508023ba46e0845d07c2117ca218ba91c46123c77840118022025c45e819d1df5075e3d18de0833b369c008841d1c46025c0eb83210e8a1d4444c88f707ae)) (q (ReplayFast.packedGroup 6 0x12b4373872284ef1ce42ce94f50bea1452074c2df01763bec1b18dd904ee3a240748e8686c702ec16f8362875b0b7c05d8411117a37641b1cefb07e603a640787a301d10a1e16f8097050d0b7e13e82de864300447158d9f1c650b7e19080bb00220b7c6e0805d20ee203c4048763102a3c741d68ef321d60d8a1d6c0bb002241dc40488151e3a203c3b180971de2004424c8e23065e393c1718e75006e1d5476042df8642025c16f83ad092e0eca1d6c32105be1654303809700220fcc40287f910f6110c1d68f0f1e36126c05990eb1c5d0eb61db805d0642004424d83ad1b3e41acb32815b11c639621d6c3ad00210ede1f9880f0ec600441e1849b079e367c1db43cf87e6126c4078763064241ac73d82e31ed23b1a1e1c3f3101e1d8c04b8e7f09363da471783b985c63b2a1dbce331d060b8c7b484f6876700446e68dd11b3e37221d6cf111c6602cc1974395864200446cf906b2cca079c6eb436386de388a197c1110cf23942190c0bb07de0fdc6e042df8a9615242ca84391d8a107c95d83cf0ff2573a143c011054e3c8a103c4391d8a201cad14203888659fa098c2a7002103a62748e66817716949348010812f1234247809701d211ec05d40e9905a20bc24693671d0e39d40748e691bfe3bda074c3f707ea370413b8ef681770b749b38ea8812f0044a628e228023080c05d8131012e156c0ce80e90022126c7174203891a00420cec4eb1c3236d2098c0e90186004205dc0e9002202ec061c49b092e38ca05dc097018614c42ac80e90022369c0ce843b2e164aec3fc9547093612341018e2f0b3a13b46dc96631b4e03a405d40c39b4e004401f8131033a10ec061419d81d2004424d8e2a826306c409886f90a8104c60d88541040e1b4c37a81310339081e24d8010833b03a46d38011007e152c71596e11c7504c604b80e90022369c2a58547019235442318d21077204c40de8e2b1bda38ea098c54b1dca37b476f40978a8e15140ce813117f2369c04b8d628263081c0ce80e90a9215140988d5b08de0a1c27584ed08fe150c2a285491ab6152c6a983d713da0b7c5ad943f0e361184491809527390b7e2a2854b1aa615246ad89ed09aa35ac33485df0d4e3c92143c5490a8a356c2a58d5307ae5e145ad975109aa35aa098cda70022111c10380e9076a11bc1e188bd09d604c2103c19d01d2369c008803f0e1215242a2846f08d60fb445e83211ab62f746b4884b07ae081c76487ff108a0b7c7198e2713e20a1a16fcda70e1206fc0de8f07050f0a1c6a4420781d2369c71d81bf1e51080e074801103fb126c71b419d88d603a400883b50e12151c0fe82070e0215242a2819d03ea0d9410183211ac6356ca758b5b1576212c1d087f30fe21dd443589c51a460f5c48c8d68840703a40ce82a503e906760ce81e9917a11ba0cec46f01d200446d385470a8a06746b18447093638ea0cec46b07da14140d880111b4e1c2438285490a8a14d40ce83c31ab635a46b683d703d23c6431e8591065d07a66d38011007e152c2a485951d920cbc3fc8ddb05be3bfa0cec46b07da06c40748da7002200fc2a5854908ae13ac1db8595088e3b243fc88051bb6002c1e78e27092a3c0a098d7391c7503a60088da706c60674098843b088e3c6407488bd08cd03a60ce836302620e546d380110876111c78c86f52a1e150c1d680e9117a1382074c1e9005a16840748d4507be12da074c6f50b4207a401685070d0a1954276874301d236cc39180bf052a12b2098c3e10caa4cbc1d6819d06c6152c2a28d5313da12ac0989373040619541f84203842a152c2a28d5308c2129c1eb84f91a461cec2688d6a826306742a283ad06c612ac9c18cc9023e1c1410181fd0e0235b41d984ab033a15144f6854b1aa60eb41b193950e2e04c4074846082630f8432a932f022206742a585451aa627b41d681a302621072255c19d0a8a27b42a58d530956150c07483e10caa4cbc088819d0a9615146a989ed075a13bc255854302620d8c6d284a908c21d0c33692bc81d303a40738ea2826327ac098892289570f841d684ed09de06742a289ed0a96354c0888655265e0d8c37783f10e462c7c34284ab08c228a410786e1133e4af21f8c66f0e850f861d6819d06c6047c1f883e109ea1ba428182130a8a152c6a98869096235ac1eb84d11a4513d608f8363033a0eb42a283e10a96354c1f8950d0a861b3425b891b083b0f5c5ad84d31a450f869d8854519921c1410181fd0e02546427e8d6d076715845ee43ad833a151c2a283b31a760eb42698b748767151c2a2819d06c60f0c6b143ad833a15142a385491b0e525c6f98d930a9635f4bc283d709a234ea126c7a508f506766d3854b0a8e06740a383ad049a2b145f380c91aa109361d6819d028e08f41b1811f0e0a152c10181fd0e0209341e189a117ae355cb03836b06ca331416e973c849b06741d68021028e08f41268655265e04440a686211342327473b82e5133e555c08c88770603236c155424d86c606741d6823d023e0ecc298824d0602053431097850ce24ad44cf43b3a762051ca8c84fb0e8a1c5498943ad875a118c0ce83630766051c11e89a1083a596427a811107c118863428eba87c30534652802105c604d447d890707c2069a27ac0212f0a4c4c1f08715026a48d220ec11f0e0a080c0fe87010a92) (q (ReplayFast.packedGroup 6 0x138611980e112a6229437286ff0ede2f8441193f912b112de10588e8895b549c6af84b91ad512ae95f9442894f129c247849b1f75129e7a7848d1ea911fe45e82aa88fb5d4432a95f688f7104c2d28e3486730ce47498260886f10dc1fe83fb1fa510de91f84011f81107e58d8e1e883b005400e89cd0139106e39188ad18f910467ea90670882417a1efc3df07fa0fdc85843e387c6438422b8013003e055423384f30ab6241a1f9d0ff21f507f64d181fd1ce50fc601b968887df035402943e188b641221efcf4f07de3d421e7c8ad09fe11f445743c3847a26aa1dcc11b12250ede3b98f56876747dc24790a086c70e241b143adad522df21cace632c610d8e16e82d906430c841c0871328a645e4731432fa552005c1a14321805a23941c0401180221e0a175c0110cbd0b7e0088c62858f0044a0442b1802243a2154c01127f903f600880fc85430044a494287802252c2126c01128050826008878e83cb00443c041dd802208220ebc0110ea505e6008870a8263004442f412b8022216208cc0110f29044633383f0820f0e1c0cf40bb93d242da033c0672885025e2ce896f0a2901be05d8206806b02cc893401180de126c04b8011006a531477440bb828e4b2a01ac0bb002200d46e08021040e011c037811f04f209f47278ef705621e6495d8f1d13c64b2a01ac0bb00de004401a81111dee16e472780e9054e32c40108efb1d225a1c3cc810725761bac78941118176393c2009569020f02ec037848f1de219540b18035020e152c2a385490a8a1e643d092bb0ec220dc465808909ba39d400584990d2a38547798eed083610942f38efa820f02ec03784091b82123c7788f4d002204440838eed08ae4bec275880a8223075c40c4107820e04c477d410780de152c2a385e7084a002c861875d0f36378205dc107002101be04b801100de02ec7118e27020f1694201955a817701bc00880bb020e0774088962d02ee37ec78e8e4f1b82206401b87a304a1044600881dd1ca1041e03780bb0022041c0108111023207442a9812a823301bc08380111ca2044600880ad015e277c16e9405298a3c74778824d1d51041e0088efd017604446fd8011009a573477882dd05c63aa476080bb00220134083864f08f620c43e782c705d616341258e74822302ec00880c383ca00b44eb40bb812e3772037c097002202ec32a80c3009a4cbc0378179022225e4143814d09523b6c0f295cc8223004402681790caa4cbc0108111005e0b8c15092ef17b601ac08c42a1804201340bc96652b9a15744eb870f2c210a1e0088655265e025c2a580ad016602bc05882dd12f2277c25496651d5e3c1c74a8eff086e220a0bcc23d04765732037c0110caa4cbc0108111292e013403782dd050e082c0ee95cd02ee05e417288112e7a0a8401780b301620aa440c87b90f4613a47228e4b1cb2550c72042a9802202c4059809f0042025c2a585470a8a0aa4659866f26e61b1437a86ef103e19142f18605084a1d0c13f8f171dfd0aa676f97171d190a86736801080df00440108111009a025c056802f00de125c8758f06850f004432a932f0042525c0268097050e07440d384ef2b9a0b8c977806b092e3c1a143c0110caa4cbc010804d0442277c77e858a818702ec1438dab07fa0a8445e8e3b018614141b1832085430a841438dab07fa02ec00882a905be0cbc1ca8b7d01865d246eb4395850e36ac1fe82a105520cbc04b8e270176152c2a383951a5a030c2ad855913390e5604b8e27076a115c715932b1c760d8e2a788071d890cbe04b8e27076a152c2a48d2b08ae38ac68f8439265638ea16fc2871b560ff41508337055338dc6d585490a8a061470d816d0d422d245a68c0f16a10a861438dab07fa008404b8e270a96151c2ce85b9080e3f8413d8e1b02da2d2c5a388ad08ba0f1c07442878022025c7138207081202ec06181471bad02ee05d848d1c5d081e20494c281d316742dc94f8817702ec07441fd932a510a05dc3fd017612347ed40e981d202ec008848d1e3e125c78d8e7d08ea3c3c1038f2281d3123472e40bb8176004402681fd091a025c781806b01d107f605d89a3002103a604b809d0812123478140bb817612346e640bb87f600442a48545091a125c78d81e728de0b8c0ad8e5d1d9655a43508838812f152404b80e9050e0a8405d8dcd0ba63c7a05dc2a9050e03a405d859103f902ee15482df05420a1c82d80e901760f24209849b1b5638dc1ca8e3f205e386a16fc0c3050d0aa607480bb07920a8432a841300224cbc154921705be3bf400842df82220134197916b005d0aa61e48655265e50fc38a949701d202ec1508413002204cc17189371bae1ea428042a181d2004415482a11c6e025c78f82871346599424b8f2685530a1c770880510c616b41508097055238bca8f83b885530a1c770880510c616b4a8f827905420a1c00884f7204a386a150c49b050f03a405d809700223bc477b83f51cd2203c40487a3102a3c7414390eb1b3e388c77697171d220a84727917b2acd0a1e05d80e91dee0fd477982871b8212647008e22850f02ec0748ef707ea39a4404881500223c7404b8ef100424b2c24c8e23132a03e213bc2770dee0a1c016873884ef15ac2b78276850f333c37383c681d30a1c32a8011075a03a4154802d0e7209dc2bc85b70ade) (ReplayFast.packedGroup 6 0x4c3431f8753850222723a8c2ab08fe53d22cdc2b904ea1c0418b8019002a004c74d882514410ae609a8317009209fc15c870100a2004c3a882dd1022166c9ba475188d611bc20983d725091bc665486f08e8b14a42938bc483ef34640fb8bc08e770e849be85008e73301418f8af48e3f1c9c3bc44fd83ee2d0c68c8d0d154e04fc27e41f783ee2a8c68b8cb501921c9c49341f783ee512c54845c187424df486742b98e020ae400c801500263a6c7518503950e1154510895b15ca08ac50542b9862e012413f801304de17042bc871f04b61c0402680150e720ae49f9850319390ae61b28019002a004c74d8ea3150e1154510895b15ca18ac06f82b90a52252c3e1473984de327439e86c7103d1c5e14c900a8e27149cb94470b8a524392380c66b062e1c2c0098019002a3a8c74d804900a20134384846f08d6150c45e8a130826221c380470b8cca0b9402680190bbe09dc2ed8c9505551c2642a827e8e0b32ac592831918e91c0694a881a8ddb06448a1441b88b2106a1aec29306b9136626c8de91ece00cc7f744c3898640cc01e911c89870114261406782e2019a375c6eb15421b94a0d92668dd72a84372840d24cd1b968df8fef0076417236bc2330cd11b2e34388408d7325c424346abac062542353c1c301cd19a6396973b1bed17ce33785f283ef1ca430881f68cc703643018d9c8cbf54cc4d64647a3562492322c08f144d18f631580df25124ef415b4627830a00b4488804713c517d635095e88ba7432c64e45038dce140a2e5c1f5269a039a2c8c63f0eee501a2c5cbfb12122efa007c1bd2ed6003c30d427784ee53dc331912a8adb165c8f1456b8bbe0e14b9643bb8ad643ec88090ed19360eea2b5d2712cfe1e648cd88c123b9158611980e112824e9a2a5c5df1da9152697c823b2eae4bec0f6429f853e435a2a3cb3516ba293cb5f8b548a8b0114a32404380860104ada4539907e3bac21796ab235a0882283d2b72d9909066278c7115022e641208c268a031ccc3968d9a89fb0324a2582c7032232e227dcc3514e630cc61b8c2d1716306c39780c92c6d13e60208ef501110dbe03183f711a20dba0f7cea303dd0ad602082b489ef25842dd841289af026c3d4431d863a135a277c8a9095d11d61c8838d071e31ca15fc0df01ee4c9c9f342838b2e44ca025c04b212a0a0c84f8475214214047a590590b260afa23ad0590506427c2c7804b212a51747a582bf89de5cba141c04b0b3e4252025c2bf213e416402590a10a023d2c23a8fd90506426421d931a8507012c8508e39050511d602582a721410afe02590a108ea0a0a025c04b20b20afca668f4a857f13ec15f8fd90506181c27e8439213213e4820440f881214e215fc40f057e141a207d09f07f613da15fc447299a4162141d09d0a8a152c85090590a8e3f6484e8549039e4264141909726d61e6440282bf213e517436b8f4a857f152c85090590a8e3f6484e8549039e42641419097074e4dac3cc929b100a165c12182752db6103c83480171e9654742d98267057e5aec21e42bf85d233542f494a70f260cf415f864705ae42022a5d3990a9341642a48f4b0a964254205909f0b2613ba2a5c3ed20b2151c7ec948b213913be1f6840b080613ba2a4c3ed0a8e3f6482c8501081a428446690948a8f4274a628545892e425229acf0129f9141e13e8f4a8a071bb43914501917a09f484f96a7212a0a9c7ec850307f61402281c4450876427471c90988a035a9c84a967f20b113f6485905889f709f484f44f9881a42541f690a120b2012cb3f44f7919a4162025c04b212a111c21c84431fb2426484e8d9f2135012eb9785a5255241641f692690096165c7ec8f4b08824264141859f09df425c520909e839b14b40e69396812f1a942fd809689b300fc01c80451e5d0fae40883eb0b7e1aaa18ecb13063e0c7226bcce1196d132e37486ef0e45087e134821e88ab281c57d8c0c8413505c10440e78996039c25e8bd881cf132c22a8bc709ae2ee426580e715da115426d8bc688ab132c2778bdd08aa136457644ef97721154ac384cb0e662bb418f83a30fe221ac3f9882914d2118c5eb80e1093e24c449a8bdf09de18a4a3593932a6a55f440185e70b92172c1e4949f014a5104404882f174620542b686b905d513b6365870c899713b4b228bb917c22f7c2768555099612e45ec44f5a77a2292277ca6917be1cdc4a98bd689db2f845ee833717c213bc5e385df09da2bb439f898d097e2f62277c4ed09a62bb2276cbb909da138619d846901361acc27285df26ca4d9c039841289af135c5ee44559772138422a8be089c32ee407384cd17b9039e11e8005029a24cc19a899925160124270831b17462044ac6876704d62994a20809b0236555c4e680e70356236c05f44e1866a4a2c03c8a6909c22f5c23184d1178d11565348bdf0d0a25641e484cb047a2e3c276862b01be2f5c23484ef08a9132e0a68a6912b20f245ee84f517ae5cd42658bc689eb08cc39b80e10c5255f494f92ed104e20ac2e387f511d65b3c18b86d91e4a2f8a277c98b10560c5ca4d44ed88c62f1c5348bdf171e1cdc119893309da5b3c67f87f30eea10043fb44ed847a0cec7c2873f08c60d940a584ed00f2023c04a82c32dce00bc49182210b8e1ab43868f09061513b611e8f85030a1ea409a885117b5)))) (q (q (ReplayFast.packedGroup 6 0xac21b0c22112a20d822e6c739178117264fd89f886f30de4412962504d61b3c4ba457d8d6e50ca2a3c52d1295145e13d9530823b014c08e45019f021c2c70444f38d561ae2057c227019202ba254c2e1055d0f0e3d492e50785124643e9429056d119e09988e488a704cc272417f870604cc8bc945302fd108e31587c110d64c343a98cdc83530ddc166883b2c9e087c02681a91bbe1b8a1f8c46b2d5211ba1f3c9671b1609ba1e9c9b9072b03641554197832e37f2142c6cf13b90a0e220828282ff0cd41ca4149829205fa08ac6831ba5009e0138284811b045404643cf95421b921aec6cf06b90dee39b850086b701141f843478bfe1452199c44108450bae1bb8cc680134afc004424f849e365a156c51708a50a1600e886684bb16746e54247805a0d6a0e9c1d3257d08c611890d5217212448684231ad8e127492e408d895228cc0464207840e0a8c10dc2a72445081e81482a520a107e62bb847910ea030497a89ba83df184429381eda41a5a720cbc68f1c4905d62908ca682af039c2958d6682a34e5c1b6940d032d04160828b61166a055c1b48b2716060d940ba815104622d6c5ae88ff12064c1c33d8a4e82eb04145b081510a3a2d6a0abc151149e04145b08b3506662d6a0a8c10516c205040738b35272e1fb443087f310521dd41b696f1149e05d40a88b5d0e5223fc481815716aa151c31488bf114a55f46a480c70c1a3c842d6875d0afa1b7a0bac10516c2050429580e682832cd40a08a4e82af05442318b4482832d74581823b02a22d140828b610706055c59386b706d21ef4140847f018205020abc38316062d7448081a105aa2b9c2ee8157014e11fc0f6828105221b84751944d00da234a0abc90103422b9c16a85dd07062d74581862b01a60a6ca2a81a5136e1abc8ad9457059a01b458c827f05d60cdc5af415182a20c5c59a8a4f04662d740828b610e522c0c315815719fe190cb73836506d20db443f887500f22c9c073877525ea06849e9887d261a507c060825b050209fcbb882aa82af054418b8b5d0b8e17345af8c0f09762d5a0a8cb5d149e2cd40828b610e5223ac3f987f10eea21ac58187f708024b72089d3cb03f22692082c66b149e04141c08b5d27da05440a5814302262c0a0a8d2bd070a4fb442e81050702039c1578b590a26064c5278b5d166a1cdc9bf8a970fd6030497a82ab05024c3458141438cce58cc142868f0df9041659a8b5d062e0414a0780e71d7e1fcc3ba8a4f028603049e98b0282870e14527902f062e2cd45ae82ab050251345814105966a0c5c5ad92d50fe221ac3f9877516ba293c581866b0fee0dec20081048283118c2a341058c562cd4119838d16be1ccc08982e9020a0dec67f88ef10ea0d9418b869b25ea0464986887d068e096c4128b26822718ac06f8b3504660e345af873311fe240c5108b1911d65134a3b880305d61fcc3f580a30bda00cc97a887d04ba0224239875b0282091c0ee41058c56037c39986a10b9223aca3b88030fd600cc97a887d00b628aca24408b82c6012a00cd4c50b3e5cbc2d292b900260064206870880335cbc9b3840d030a206c2cf972f0cd611ac2d292b900320054009840d26ce06148d5840307da1a54a6386850116263423e8213041a086c39289ef046205441e781ef0b4e039c70481050fba4f642ab88570fea4e5c2678b34820b35dc4e388ed1f4502c622b846709e6050c2ad85590aa60f9a057c6111c050276905809c815b0eac758409d84fa0a9c04e945d259602c4023827922f647bc8fe91e1230a055c27480e70f321e7466a87cd054653c48ea409d820a0fb4a2e85930b8e011c965858d1cda02740fe809f016202b40578175009647a4020956707f61e648ed917f19aa17bc400833d054e478c1518273239611bc8a687b51dc616bc4bf919b125e3b42082d45d0b264b2c04f80b1015a02bc08289a3013605d402595670f32335435891db22fe2004151833d23960c5417382a702ea026c010846f08d21bb411e90830dd21bbc0888112820b09cca2e92cb2b4e22f410380b1013e09e4151819b0dda473c8c0810528de1ac2082d1db23c645348ec85af00c625343cc8cd5100a4a6c43980a910020f4c13382ad068a0412376d67f176245fc8f1919102960cf41478cd50f323932358c49b0095166e06f82330e6e5b3c67f87eb0b8e4bd4358827e89fb18ac3b7877525ea21fc467858283ef0124028804d223607da186c233045a2cfa15cc3930c560904119822d16462d0c5a08b390d6e1c9c30886750551090631580df08f203d43ba887f06f6190c3978d1a83ef1c0408f8019002a004c2cd8e9b033607dc5108a8708aa2b94a99831d01be14a407a81910f0907de16e8317057209d4ac680130032005474d859b0e020124028804d023e00c4187830d0e361a3c10d876303ee1d44714829d299e0fb4ac0912f06b222ec12887a10ec205b440687551cbe15fc80041f78336171c1b28385048207dc39c84fd1b362b7c06481cc83ef30cc3a281f689fb1ce418f85010a5229643768b2c84830e141b2819b0482342c18f8cff148a2b8c9e08b108483066c12084fb0e8a13f45e142418e761fcc3c48cff04811d8e13a83170eaf56345ce459b86ee0ae413a85c70e0201342cd8135062e066c4128a8708aa256ca9980df01ea1dbc3ba92f510fe) (ReplayFast.packedGroup 6 0x17ec335811d009e09d413e85df0e8a009c13d859d06460654b69820d13aa055c1558581255e00a20abc5df0b3a09ecb6980210bae082c4e4804f28f209f43a281db144626244a6879925760a8c234827b142a076c5118451084252e41db80e702ae25220cac5df04f619ac01084ff04f6167c2ad87450bbe076c51185d70042098433586a507060fbc74582ab0b920b9c36581d9132e2b9c1ec89f3073206541ef4399a7aa1c1430893208647177c237425d87060aaa0edc27b04b906560b084a6823b00842eb8194809f177c02780978aaa11ba027c027009e025c1b2827d04f62dec59e8a570b362c2a04bc2a3023a025c2ef8468812f175c3a286a9004e0084082859f03b6221c22c809683b71be413d84a2823b177c35490dd28f208ec16d82e503b607ac23480210bbe52e413e805304f61a9413a830f0bae009c08e8cb107c6117c6c8943904410476a5c86a50d52167423e96c5023a0884506841b0b0a1182027c5d704ea09f42ef87450d4a009c13d859d005a0c8c1cc866b0cca098464a804f03620efc0a09479047611a42c283c709da0aac0f3939b05ce16046e782d708be03ecbb185c50c1e184430d83df16a5013e35486a50bae00b413085fb192a19ac2ef8745004e0aac02785172da6082c23693db05f5145e33585df04f613fe23484a38a82161433d83c688db009c2ad84a302090e660138a5904f6009c59f8233005a175c2ef87450d4a1aa42ce866b04c22e0c64a85fb07321574282846d21ba11a45bb85850cd20f1c1b484ed165911b659f8b8315ea50549cb87f310b64b8a1cccb83167e082c11d855b15ea50544e4852b0cd22dda180c0df07b6200c18087ea8647009c2e38b7b0646038e5128b3d01c62c2a191c5df004e0c8c28b88e68647009c5bd87450cd62dfc52b8a25161607e43ee427791c2239a12ec08b04ed01de85892d320d9009e13d8ccb04fa009c12e813300ee008413d85d706460e641e3867b292e37cc73683e887330c8c013845d08d10c8e191825d004e00842c284688647097401385d704f6008497286a9012e1184234425d804e16740998077004209ec19185b504fa2484972825d267e11b449b856680ef009c03b83990cd659021ccc02700ee0e6419186c3078d0e6603b80270042097499f846e80ef009c03b4195992a098203bc27b04fa061449085d70e8a32c4aa740278816009a017c037259a232a013c7cf026a009c33382dd09fe177c099827b0b3a1d1413e84d704ea4b94a91802f0f7a01dc235827b25ca0fb40ad823d000a101c5de89d1141e0654156d153091a455a0cac1951f563e2c3e48fae832b324410888e3241101de13d92e50b3a04cc3de80c126a211d43a2811f07da056c235933f26ca0abc002856b0a0a052c203813b055a01dc68184bd03290ab613d840507e615b4aae914f20c901de1cc807714da50f41268721176901de399831b00ee2e9c5d28b8714c2038436f40779bc631ec54282ad18f100be010802704f609f497286670bba09d43a287cf026a04b427f82ab052a16c403b802e89ff0b943e740278f9e0b9413d859d0f9e177c26b8133004e141433894c10ca613fc1e9cbfd02ad009e3e785df0e3209d413e874507da056c3ef827b0f9e177c13e81330042167409a94c10a8608f43e9854104f6135c2ec80210b3a3514013842907a51f7e7d8915924420844888471984f6135c3a281330b3a171c33893871766298c38c86232ba24cec2318cb28e33298c5d982fd18fe00842ce94c11b4619c432985c712de1d04231872f0e324a742ac864309fe10b40a5887f110e1dd406084bd01ea08cc0ca47cf84f603fa3dec0210e865d94ac0434f980235ac66d942f069d1ee68cc88891c851ed664485c48f4b530441a479595723574901953508c644623c7d6870f421d841088f2122b91e1627e80f48f0318a43c04581935259f2021c04320b90ae6543895b2a660ae422a44eb89d65e0c012842e8ad71d1497d92e70b0231fc2b582ae8f070c24a80468baaf61a2a3c0c72f0c85101613b88bd080a167c7cd90431e6a3e9c2218fa308723e7c6cf848d1f4110163c08277080a3e749b3804b117a3e9c1f682751eea3d8c2cb95670f32201496988b1093e0cbc7d0478184ee0fb473242778f02167c3c187850f02167c7cd82771f4e16542dc8cb11efe11a47b1845108ae0114938883d1f3d1e163c0859f01d21e0e5908e648f0309dc7d3859f1f36110c21c8fa31f3e167c3c080b116411e062cf8f9b01623e7471c8fa704ea3dd43c08f351da61fe440292d31162127c8e18fa08f031674a2780b308de41d42ac83c712f515b62cc856c800b08f400245238a4626ba3bcc27d16411dde59989cb16491dce0358db68edb08cc39b895e8ec7118c270468f829a1a3a3aec13321dd02d605a80bd08c11d4e10a93dc8ea32eac3d489f28e8b22f413b4627826608e49a48626876f4de40b2816d076d1cee1fb908711611ce634c85ab27c11c2e06a80d319451c2693583ae8e0307743ef46ed83220542372c0df0dbf13f49e946cf81be089c9cb836d0d9b1fcc2cd877528691b2611380c904810c0697a88b9056d024645e809102ee05c474d897906011ae6676836d17a505760ae80f68283051c0a046ab9c9a13a4a4690b88d373a9c510468f82665d1a33dc6c90d9a38f22f6c1910d6e)) (q (ReplayFast.packedGroup 6 0x4de445e93790a160a74234845108ae009c041811d031211147f59015203a3cd4ab684e88313406c8f391f92306440c7d1825529f9020e9bc918f26f2142c13e85f7117a11bc22b8459004247a413982a5010624940c4408380f207ac024841d010610cc00f808f282604e20f5c1f5137a299c5db8bd329ce2e32041c083288504762858f9b23c211a408e880f0f4655a487d411d88a2115ca7e91d881d30b4c363969301e1038e0108013003a007c04792e51321020e0bb804902f600844e6845b144d013e4f080c917422eda01cc1eb03ce0b9a013c27b0b3a171c013804f04ea03a413e811d005a0c3c1f68745081600e4041849f2b1a1e94191895b150e404457280e3008a126c24b967f09d254cc3d08761069e1d54406906f28de40021a7c591280e4a5c21c876f1416208c23193770489038e0718fc11f6e3ddc8f6894c81c700dc07143238b3a013c08e802d010603a43d28039061e102c3a2802704fa09d413d85c7080a15b41ee80370cce563424f83ed0d62125c16e8323091a4cdc8a883b723c90c8e01682af2e7a2894ae295bf17da223447787f306461c1c3118789277628a43dc8ea3069e2b6a071c16d005e038a1eec083093e00e4187840b0e8a0fb413e804f01d209d413d84050ada45348ec8037076f47b49384083861e009c027928508c6342c2e38083045e0edc0b68d0f09aa12fc47786291af10ede041830f004e013c94284631a1609f413d85c7080a0c7c68784bf1af24c445684083861e009c027928508c6342c2e3808303a20b2c9888b6f097a2e02165d4af14b507465b184bd16cd020e01c830f08161d141f6804f01d209d401780370106017447180e38f1e459a041d15d09361234837940522d100e604183e3076e00e4165830f08161d1408e802d04fa013c074827b0b3a1e9433383dd1c5a074407143dd81060f8c1db830f0e8a04742ce83dd26820aaa071c08304f6013c13a83b72b1a0b2c0138e2d1442038a041c3e30b3a013c165830f08161d1408e8027225e020ca4b94c1055e4af2041c3e3061e102c3a282cb225e013c1db8083023a03a416e84b1042612bc38a835f0296283a1f1c3b701060b2c3a2811d005a013c07480270b3a013414d89372b9a13ba1dbc08300720b2c187840b0e8a009c13e804f04f651bc1db43df8e6e1b921e3d62d21d50ede5ce8e9f02da0e667428fea83a33a7c0b69378810700e4165830f08161d1408e8027009e03a42ce827504f6171c041928507320c3c205874507da013c074827504f6127c0e890fb21b2441c87e89051fd507462ce804f023a00b4074802703a10e662e3859d04f6009c027827501d20474187874508160b2c01c8083005a079c94280e303a340443d240e3861e102c13d90fb092e440a041d40f08c6065416e94c10106079c0e8954d01a6263c06889ad0f29020ea07941318fe2e74216912e80730c3c165840b0e8a0474013804f04ea09ec2e38083007258b407182af0e7a118c217902b057344bc08240e3a50a5714adf958d0a0643ec30080e28073020c013804f0b3a09d413d85c700721a2c572845512b62a1c364810480730b2c02782dd061e102c08e802704fa03a413a827b080a43ec86c90fd21f200e439d82fb22025cf4a4b408381060b2c187840b0e8a0474016804f01d2167413a802704f619c463f868b0f4a4a1415c84630476156408280d12b26260a165c2cb061e102c13d86b121f50b2e08e827b07320b9c13d811d009e1674844830f08161d1401680e904ea00a408d8997254a4e0c157860305950e66013827b023a013c2ce9089061e102c13a95010732563424285c4873340442e2811b0a62140a187c30f009e1d142ce85e10b6e53dc08e80e9004e24849ba82af2bed0d1e3bb8b52861f013c0138b7c823b013c08e830e864728941918347158e23ba1a3c32311de54d438387b91b050c8e6808b3d1a26321c39887812b5a51a208ec027009e047495e811d004e013cae2811d009e009cadf811d004e289413d804f04ea0c8cac6840b0e8a0d942e3873726fa33fc3f787f1110a21ac31f86430c221c1c22a82a30d464de437c8c7086470474013804f25090476172811c832b503c344411d823a013c074859d00420654a0787a4832b0a8c152802104f616740278275023a56341b280e9004e171c191840b08c6066c1a381050732396c443895b150e0914a998415070a0ddc2b0819487331be43d24347804e09f4027827b142a197c04584048647013c187411d809e0474205830f93ca248215cc59d08c617641a3411d809e167413a827b070a1a2c1c283770706013c01385c7023a0ae4510411d870a013c13d859d02390b2e02780270b3a177432a8dc3250909060ee87c30b05076ea6086710ca212ca0cac24109f5055e25f84d515a10476a60909a809f0084027811d04fa1d142ef81db144609ec4c481570bae09d435286a9004e19ac13085e3192a17ec43894b908d240242c282a3050a17241738bb3132e4e6c25389ff0102572208ec1570bae09d413e85df0e8a1a94013827b0782008408e866b05ca0b7413082ab06ba0c3c02682cb03ce0652165d2bf176657345d789d107d20b2cae4415782ae047417280210e8a0aac19181e70a2d0c8e0ab80270e8a0b9408e82ab0bbe065677e804d01ae51e423741578d521a942eb802104c2) (q (ReplayFast.packedGroup 6 0xb2a199ca1f089240e2101c04900110726a2e8a02814b07247d480a514623ed2052c2031e6e02947d8844903923ea49b385ca814b07247d4972f03923ea4954801508063eac199846307da080c79b8f65007a181c01380ab0b1e4dacaf487990f421e7434a86a125761dac3e68f9909523eb405285e708825b343a492c90c3112a6218842f095231fa199cf6503923ea41018f37004e02ac237846b07da100c2288fab0b5a4dac19987991f5a20142b883cd09423eba0e4cf650406009c1da8f370a6a07247d845358406009c05585350f421ecc79b83b52c8e551c24688cd1f5a3ebc2b98fb48407080ca628fa884070a9c7da802701563d941fd85b51f5a166410145b58afa02aa2ccce7d0b23126c12b420384063ec22bec439121515ae85a91b68a6b164cab482591e6d141e35085d083e7119c1c041f1870608ec0d1853303e651140f841f3870607cc0f895750cf21eaa205c22d0ad6051c5994379804e303a181c303169e33ac2cc85e11a9633ac1818b4f0b22008469285270816199433683790afa32fc0d08ae70d02068457385910b6a1cfc29a80210bb61ab21bcc303169e14d42da8ceb0bc2352c205822f0b225724343837928fa32fc38583690a0d0c0e0a38bd1156633ac2f08d4b28a24e5c18187f28bc319ac2c845b59a8616d42678b4e8b6b16442da8cea8b2317842f98bd119d6164469245f3828e1786afc8b4e8b330e0c5e8838506ee352c3768cbe8a6b0cd45a783372bf1141ea09940f1a7a352c288866889bf0da412b440b97a208bc39686d328a20e843f98ab30607151c69241fb881622f481786070c561af43dd8a9d149a07ec18184832d362a245cf82c50cd62a4c1b48ab6881722f439b87290e5e33bc3358cec86df009c13f4347868e2baa0f3c1e70139086e2d29088839f0ba47084193832628c488a4193ae5e51747b2840b0156163ca628fed0066100c8858e3f21f2073c0c9910e839f09c4a2e8f6521b60dbc9b38256832751747b2840b015653147f68403221600cc2c781930ae2443422080a50bce14d4228846b0ab2156c0e784f3293e137c28341cf815612fca5d4193a8ba3d94a628fed0066102c055858f0806442c71f90f905c6444424c82568157073c0c980ab23aa40bc9118599240e111c10d4599805a02ac8ea902f2446444c2cb825728ba3eccb9783ed08063bbc90743c788c615220c9d029298a02ac8ea82e30326095a0e7c599015700b412b80ab0327126c90340abae5e02ac45e9222815751747d98403241e01741f6802d04ae592c889402d832600b4a9e80aa83931114b23967e83270a9c0e79223032607241da921f0886086eb2383c6839f073c10d802d04365174055c0ab240d086e49b821b28ba481c0b983c707da07f20e7d45d240e17840f381ce8bc3517490380ab0059166613c91d489d3058c12b43c7acfe444a055c0ab039f125c90f40aba226166481482590f324aec05586f50b4252cc90a843b1252123426f94972435064e8899223005a531490384e90f421ecca62920703ce0f1c49b89a3242a3eccb23854e81570a748c5402da052047c8899223032602ac8c580bd26ce481c4669647140600b4207806b01f2411a055c11f015607269b3920683274dac3ce87cd0f421dac3cc92bb0b2e00f490a8173039e02942f395110e92108481e86192d9a089c0c9862903921e1c95640478042011c14d89f48bbb025411e86448bb30afca7487648b9f10040b185ce8b6f032403d417d8c2a15940be45b58b6a2f442db866b28a116de6a193c50a4a19ac6a545b59a8604cc11c948f097234d22c8d339156603240d8859106ce514465f8197009e200c06f8c3e8b234ce455980c9275230fa285c0c92815086610c822089831adc4cd4423916e4fdc39e85f2870f08cc06f850a86430d9418a882504d2067e010878c809f16440cf8bad062e013c01c8ba0820f0e1c19040e98182108a027c5b70362041c2c8819f175a278418b8c8f009e324c99c8c85098203a41ef85b48b6f0e142c841078b22067c5d685050b6e041c5d045b78a52323a2c8ce9713c2067c2da80df0b222e849cb87f30eea0db4119831701ee01e42cd8c928b6b2a346204591828e2eb22c0c72d04660e843f988290eea18a4b5f88bf114a55f46a480c70c1a226a0cfcc2b19d62eb40a38bad13c22edc0cf8cab06ee160474b944b191d15b635a819305e1067e81d89e1190233b433b872f0c5615ac5db819105e21adc67783850ada164201cc38502fe067c1b180388b2327843158ced0e5e320433b903b0ad62edc0c882f10d7e339c15784cd13a50bc606f813105621f14178887c8b0333b418b80e9099a33a494593168adb181c9eb885c81d3008416180e9265915ae1138233176d159e2d685af22b9158627482511c9a00f481a455586964d7a28bd02f04fd142e36696ce89f70cec27d84ff8b4a4ba227dc3c12836061205dd62d017513be0c881dc898332ac660831b18e912be9a1802289470fb40588e5688fb041409280e684ab0db412a446da2723fdc223911c88bf1304a388d98885b49546c7441b8d0a11f21f1cdef095e1d9c258868d0426259a1eed1391ff6111489043b7804e3b521a7c1732ba50c8e099901080fb163c03e8c88861f163c52042558a5a07b20f5d38b1bed062612b8a17029504763bc91e88107) (ReplayFast.packedGroup 6 0x47c0a383c107a60d8444380e701c6052c4378db107410d862b7912b0ea20d8425943e78ea216e42df86ac858314cc4a240e381c633ec24884bd19e5038e2488cf30582038c27084bf0209038e16080e308c6338a1c8cae704c1038e16089b306761cfc071811d8bae1a0c35640e3985a0b044d98cf90c56138454f866b1ae2124467996e3190619fc1c8814701ce21bc27d833b047a33f41f6875107ce038c08e856d19ea0cec2c28a290a271a043524491858212440a0851309aa33ea289c2c10a26338c34285748a270b04289833706f1144e16084910282136c67d449185821a3c39e866b092233ec67a853127721cea248c0e70d1e21bc16085130cd633ec39d849108c62a5239dc4d502091a3e160868f0e7e1a1439d87430aea338a3a1c54127721cca39dc685058215d467186210e67134c082468f858233ec26a81050e662a522bac3370d65124667c857519e1108e2ef8422858330b467b82c10817133c082435b81be1242160c15b19f218ac54f80df19ee1cd411a89b1136a0d6c03c846f07da102c39d8557135e4cecbc7884d0b1e4bd43ec930d10fa16bc02d82c0881704cc3478185067642321adccf9153e33dc15e850506b611bc39d840b0eb912460c8818d09210b062f480a300660224239875b0ebe33543c9876905823b3239dc0e70a3e33da2bac72f08a20cd43a1887f0aea338c04d846b0e764a2c6794743953e038442987751052155c4528cf700f24a2c679937119c61cee3b184bd19f51cce04d8731847a0cd4977440b8546102a38cc013003a4afc11e85b480ef1cdc03b47178a52252a38ac01525511a9694086a48d9336a40f44545917a1b22285c3770a891306113850a86d70dac260470b81aa446a2a5c3310a951c1e81782aa83530ca40d4450f8a1e1ec2205c13319990e26119840a80430e2401043e184f6101205bc0b707c11bb60998cac8dcb22f4a7d45f7806e237229cc5f70a711b863738de48dbf0a6c38b46db86d6249a352c1490d4907361b681cc875b0eb494242c586620b12365c3ed167e1b2c23446cd8c222cfa365c46316661b2c39f86cc8d970414365940f1686184486e8b3b0d6a149c39486db112a21ac2bb8afe8d97118c59981050d9613443358b408d972ba43658b428d9b13445a046cb9496512c57f424187260bcc17a82408b17447491d95e9244d08c64848bfb0462162a2d8c23d0b62061a364d02f03d24d14a724641927a4042100c893040226ba319c1c3260d16660c991088aa71a142cc4545a70e2b9c1d94495abc210341a7442389f6104a1adc09b08dd0ab6a9b8553082508c61198a6a816309e411882ad08c602c4335833526e90ab6118940f0162199c151902f055e1204736873d298a0b8c13d8469082654dc2dd86e9005108c619a866b250a02c6002940f08d60014a07846f0cde09ec13c83d71c6901de3158300800b09e421186e90cce1634151902f04620abc24380050536531433782e304f609c424a83b30bc601dc1f6846308260f24bb192fb03360b8ca6280430cce163424382a3205e09ec8bd82d90da6030405887b50b8a129c15684d5252254ba021c54506b6010a058c7b5205e09ec8bd83170b8a129c156872f09aa54bc582937b166d01de333866f04f60b8ca62829b04621634151902f055e121c21186e904e212541d9849f08d218c49688605006245ec0588e570b8a5d8c25392710f321e8440287610c6601dc24690bf061e4342319c49b02c6123c4659160892b1cf42bc85bb0cf1108e33382a3205e08c413d8eb9084609c43198a2d08d108c6817829b0cde125411886e90dde14ec2a886050c33109c2354495822211aa118d02f05463ae414d827104f2163413d94c522f6199c33782e308de11ac1f68a2d0c320f5c22883b325a218140188427090e1904898823124e21b243cc8495100a489caa091628d933d5c52090c0892b45ec8988231092a49c47e6925f2822491a156d17b0b8a5d8c1ad8deb02e659d415686c9087245848a287cb227d1b268a3916f2d3245020f9c44320c5008601081f28bbb00842ee44238042108a048c021012103c601080f08cf7008433d436180420d82363c02124e506a601081a889db0084276433980420ce235fc02128ad119e01084668d53008441a411180420442352c0210fc91a8e0108ea285870084161468b804228e2340c0211d3519e60108dc28cbf008487b4653804250e2328c0210f15191601087968c7f008491a463580425482311c0211245186e01091168c33008480b460f80424fba306c021139d18060108a348aa300842a84261804209822c2c0210b0917ee01089168be7008445b40f9804203e22edc0210bb5069e01081a68bd70084b8d45e78042228a2f0c0210d0116d601087d28b6300843db4599804258422b9c0210e9514d601087428a2b008437044ef804218d2254c0210bd50fe601085b08767008428a439582c63cba0ddcda103762e12197d65718650c461c784ee85974a149ba88bd08c62e741658311280a438c13282e5072a49e2188c04b2136126435883432d8a19548ef8017004a14cca6f935a85974dd49428b9d02ae22f40138463081a1694934840325724d9c197801500960ecc165804b142a058c224844101923e8c7cf831117ed0b2e68581d1091e25ac88091e523ea0fe47d0415782ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2039c6ef0dd224ec363839f00e610ac1cb896f0df21bd4265866f26820aac7368e5101621e0c13740738ab614c41cb84cb0cde09d437786e912761b1c234842f0a72005403992a92add0e7e693846a872f1164978853108d50d3602d90c2806700cc71f433389de18141d94323847620ca12cc6cd168508c60828b7f0c222dea102c25f02710106020839683cf0a6482a41e38afe409c8b941d9884248c20e1c08d030903ee07d833323f506fe801900708723ffa0dcc48f226906ce358805e82ef1414280850f034656a20b8cd9f1edd043e8aa8f0521b5040e79784411ed503ee2828333143e10fc8f840cda76a4b4c99240cb95fe051c5c540a3862e0c8c32040a1a3c244148fe88cd203902762098e570605024608f86b102c6017a01fd107076a00fc1cc8a050aca1852037c2311ca62892030c45700e21d9c203936107aa0faa01fc03f1a21017e01a827d007500d6028803b07a2478c87d8dbf048600d40d8809d202600f4037804b037a06fc0dc91cb053245fc051805f233604049b587990f421e7495d876b0f9a02448ed92792a2210849558061102e018c9f44091a3be103c8ec83a70e9e018c202405f80a200ec87d803503620274809806f009606fc02f91dd23be0f5402890fb007636fc1e891e3006a06c404e901300be4774037804b037a472c14c917f0bd25db498c833d26d61e743e687a10ed61e6495d929b296a0ba40dc803d23b649e4a8884212556018413393e880bf014401d90fb1b7e0f448f1803503620274809806f009606f40d981b923c2040c02f406181461e643d08cd525761dacacf8421019618bc27a887c80bf0eac8e5829922fe17a487d803d04863af41398259229a5dbc3cc85af0f265d74325805f00c21c02037c051007643ec1e891e3006a06c404e90130122477c041806e812343ec04e901301220a648bf80a123ba5c9c1c28543013606aa050c3d123c617a48f080a121f636fc12183ab04b21e643c9864f05ba466a050c5af0809024687d8dbf07a2478c04e9013055609cc8a682590f32201495d809109565c9c1f6840923ba22c48ec409182ee05c404886632a12476a037c1c323960a648bf85e90a564e2201ac05100760f448f190fb23c20284809803503ce027402581e301a60764020893900de5a1c8f486bf23b21e8407d85ad0efa04a426a87fa806b0a8c8e5829b22fe0f448f190fb1b7e477c36c8003233609cc8a680cd006a02cc8ec810f0096168c2499567067a47743cc89bf2969043e087915b03f903368e591e323be43ec8ed82b505ba012a050c051007603041a691df01060e7c14c91cb00a200ec1e891e30db243ec01e8dbf23c2096406687a10f3e1e743b587e70f9a033c10280a10c7251dc1ba439f81820d3404190fb007a0f448f194a522fd0d368f083d123c6109440c880f0a0a43ec01e80c11b7e090c1f083ed081247641d385ad079a114421d917f055617a43c8834d24f213ac8ee88b108090d361b2834d21e21aec1cf80e2887700f406080d923b649e473c9544879b47842d683cd0842127c25091db23864772212d55121f50f8687d803d07a2478c1f091cb053245fc2348451087622ac212443b8182478c8ed92790842185ca56442588d2114420791e923b25504202c27322990f8687d80c107a2478c8f083652a8a0aac3cc8805257654248ed840f01b240c48f491d908a247742d68eb487a343ec6df91e1048607a4153829d202645fc01e80a3117a0a948e595450f321e8466a880525761dac1e880cf0106463c37a846508a244ac1f08533014e051c24395a704e64774710914d0756476c2d785ef084a11dc3c943e18ade44ac0f4855908ca463c1f082e70b425cc42f585350d92178c185828f0a8a060c19e865b04e60cb40ef43e183d2023425543d1854e404c0f491e1037a012c139918f0172453422894430b5e015403591e907a24762028d45d00770f847cd803b14623e9a01dcf6307c23e6c01d94c51e6900ee1f08f9b25524dac3d0876b08763dfc1f08f9b00a2012c2028fa3089200ea202c4051f4a10ec2c4936b0f3621942cb83e11f361694b9786f908064ba47ce85d10d2a1a24165443b87c23e6c14c80a505363cd421d801700a2012c0de82831f3e12447d19783091e3e82248c5050892172a21dc3e125523e6a01dc1bf007652b21f0c4911f4e0a9c7b183e11f4a12447d385a11e6a12cca598f9f0876242a259cf3509223e9c0f483b5281e1bd437b8fa301061a9c05244918922125c7d14491876a12441f08fa51f3612cc7b18e7d0afa3e7a259c6b11f3512467b1836f1e6a3e6c466936b0f324aec13a83ed11ae3854b7d95131f3d10760d88dda80db01b435143e788423ee21d0c94f24890d86318860483570cd404641a78e6e450a0c3c27b1cad05ee0278082811b04d41e080b9251608f497281870f520f0c2da817b2eee4cfc9dc84690e22069c8718981011a28a20d3c04f1242395c64e89f282f708f405c81350b6a051c945817b0e7e0f9c335854108d21614514417b8172009c1e187a9047a09fc2e98966817308f40bd804901721dec7c2862308d102e60bd82150bba02e40d581a72772051c4d185410cd618b449f41a7821a08543888469034e118420e80f0834f012403581a7047a05c40bd84690586115c2ac873d0e1e1c9410a818b1346) (ReplayFast.packedGroup 6 0x118c02382e701d74aa400a8013298a517433786e90dea09fc49d890d127e03ac18383090b7a0862023c66b0096042437c8257034e118ca0780270cce1ba403686f50a62156c50d8a171cda163414f91b12c1e39343cc879f19aa1f9c023819b036e1d9c0e49565259604ac04f813b2c3e335c2f48cd72b3a0a3c1a282c702ad072639e84f72a6d06de0cd82e70b1a256c16b8a87048a0cf4b4980e1209e11549658784808f0b9c2c68e6d0656061402382d6834f503c0a580ff028628820bdc96b00ee315425e8c528213069c1c2810902f61cf437d93f1055e02c43708015004a4aa48d88028834f0b8c0bdd33f070a04249f8873d0df6503c0bd962d1ca237920bdc38502124fc439e86fb281e05ec17386c1004a1634370417b870a042439e86fb0d861574106866f0c8904261c2866b0e7a088c30e810902f61b94219802523624ee4278937482f71b9c30f8385044611a40bd85350be61cf42dd8461041e15720bdc61d0af61b1a084c385044611a430f86c502121164b1c853482131cf41c2866b04461b1408493990c3e1874817940f0e4618044b785510d2616fc8e3894504fe0a9c0bd81a7036e4ee4a998956836f0e14a07814b0391069e041814b234905ee817817b10b9063e201972e831711b422495c082bb09ec83390d7218a3d6c2c994d4825725e496540f7820a039c09280e3029613546b78abf0e42069a063c95b0c562a1c06f839301ee031c1e8812b0ede1dd497a887f0b06190c08c82f30d32322a095ca87045a037c4ad89c5009e22f41ef81f9144103de116862b01be0e4c07b8c8b02561a64321887f0eea05740ee412b845a04ac158877502b903de31580df0726090417840c7a0222b940cd838512b618ac54380df0726062c0c8831d06fe0a0498687c325ea1f043ba887502f2271407a86430b5654cc06381b70e721a64144859880232b940cd895b0c562a1c06f8393062e1b3c5a08b1511f223d41f086770022063c15492930f82182407a80f7018e0d6a1f0c95b0c562a1c1c98b41162a19dc17843df88aa2a1c1c283d112b60e0c572944b14410f464fe8b1d2ce10ade4ad84550c562a1c06f8393009e0f44a07823b14420f8415b83df050208b4119945513fa2d0458a82590d5e1c9c33b82a887c318ac06f87c325ea1dd443a89c52ae215dc5c243df944206841bb895b08aa18ac54380df062e0adc14081a5136e143406083df08f227f21efc0c10d7e24e41ef43d58b362d021e8cae50336013c1bb895b08aa18ac54380df144254cc07a876f0ee24bd440e82b705020f441558607089d0f46543845501be256c0cd8a212a6603d43b792f50b06096c18b8e7306dd03e61da839907e6110c73e910280bf01e402f848d092e06cc1da88bd07da026c04980f9220e47ec8fb967f2cca38b493c40f981f2012410ec21d025e1afa07cc07900be16541da80f92cfe233493c938d1c5a406207cc04900f2017c1da910107323fac07c95cd013e10721e6d2292a82459200dc56b0035021e2c1887d010d0f2e137836e872f0c7c082413f867604fa198c185026a16d209fc23d0e7e03a408e813f25161d4427d8321804e395a09fc23d011e04fc28941d78c4205344be413f8cca009403c96e301d20e7c16b813f06ca0234173413f847a5b8c1cf84752eee14140a3813f154e30dc5e28cb901be089c0c881d701ed04fe1cf97770a0a1cfc0a3813f15062b845378a9b0c564e949bf8d490c0e1fcc2e387e9105219b43868c0f0d5a46ac2f08ad3052a0f2c44586051596109c56b413faeee141411e8147046604fc6378c0719be037c3fb819103af4c043b7811f03ae04ec0c1413f84665ddc28281470e6e4df41c387f31736252c62840e986062adc04b8d4701d22d4c0a3823d19de1cdc09f83211f0a0e5c0788331073f13b4b49439781d22d4c04b8d47027e070a198cc43062a0e1a047c013003a023c2da432181d22d4c6778331027e0c0c39b8147156e013c6218321070d0cc66778ab7060623ac3f98775027e025c6a380e916a6051c5ea81ab1a52501c03c818483cb0324a03880301b603740038472827f03a419a8b5281d303a41cb815b21161c749ea40e9872e056c1818cc301d22f54677908b27aa5dfc3f592f5066212fc69c40e99986025c6a38397062e056c84583791a7204fc67793d5071e2adc1168303070607c46218d4101be06640f2929301d10e5e1cb833709aa35321cbcab7060633bc47587f30fe21dd41cb8c4301d303a49e94397956e0c0c67788eb0fd64bd43f9822d07060ddc5ea8cc31886037c2c1831104b604f409f8c972b1a34e21b1c3292b190cc655b83030662563412d96e5188504262ce897a80e70c0c558930d187901b603680730a62545437c80b10e0d01b603680730a625454a0786f90dea0782039c10900e60d8c37c86f52b0602c41554073821201cc37c82d926590d8e084846b08ae11bc01386f90dea09e420994c50e2a0e7c9f941098df204243138380821301cc37c810900da1ba437a87db03c1042603686f90dea0d8c08481e10c0602f414d93f283c30aac905836e82130d8c039846b08b611bc036837f06de026c04c8093047e1d62039c0730df2082c10986630dea0aaa039d579042611ac22d89f7073d01b637786e912761b1c0398363281e11ac215806d04e25402036c10903c2)) (q (ReplayFast.packedGroup 6 0x51659d8b3f07162cda09dc14f02a61afc8bc412ba9ba0b9a090c4d1166504662a0855c822756fcae2944d039503de3a08a3c81bb011c64e40a794b2037452e8a45014e290c525836d01ee4e9206ec04714ae19ac2668a5a814f04140538a5701ba297480888df1495037608280a714ae148452c8611149603744278861073a048452440a78706041452c804714ba1844095873f0232149c05381210d0a292486e86b70a9a295444b888f022606643f487d908e20d449cf886907b20a0420a85fb026e194a095ca5b14b204143088729014e0484af28a49111e2254266886b14ae1344526846314a218a431d86970541046652c80f70231049e28881eb1115046652981190e7e048452486b7014e296439486dd112e1fa4baa90dd14a904660908a490d6e029c525838d14b21ca452d86750dba223c08c84c50c5229342318a508243029c52c8a450c560484082812726162952093c1a106fa507c29986df2a5104860538a4b123e295a07bc6110209029e0538a57144a296408288d50c562912053ca4b06d229241b28a59047604143088a4501ee0484a2d9413014e04dc52a8623118e2942090c1050342507c52c80d50242188c3458a51118e1b4452a41218536069207bca5906ca0da45248a450c560414308823b071a1ca44aa80f701aa034c2fd84a914a60b04523867f14aa1ad415440f784760da4524895514b218ac082861106ca0e3439486d32826295435a88c714a204840aa815314a603dc52341218476516c351964f05223454231944304ba15bc4dc826f0a2d044e52c87290226292a06eca5914ae28944a140db804e1c32003c20101b603740038123091611ca088c0c90a45023635b8191071e023417a82ef03ba58a2046c6b7071e04c404687e105da4c8a084c05f007503de33f82a8811b089c2f64017802e0094a7283f9011a060a023c04705c6011c084855b0e7a1ba49b380f70356135c04d84f725de009c15640f7821214c402394970cd6156ca0780f709560dbc1f1937481ef011c084855b281e14c4a4b936708c6080c1b78509004e104a03ec6f50211011e084804701621bac09d80f70a620ee416c833d04f60b8481786d300fa04442c98127091e0482093d0d30cfa4242090d04b243a06f42d14111a4c2123c86b407d808e02c4375807d0212011c07b82d92a46085417093550cce01b4234811108c2139c37e407d82761cf4084804701ee14c41dc8127016201b481783ed08c6048403682d92a46084c1dc945d031e4c3c258827b02e60b84335902f062e1b4c0ab96870f362194095807c82771cf4084804701ee14c41dc812705b2548c10982e1016209ec036866b205e0c5c897841102365174b97818f24ca4c3c23184b10372055c081858f04e2327c2e7812b82f6342a093c2d92a46084c33782e10cd60d7430d83351739043e7968f5308823d6a07bc047021202c4170902f055609c416c827b00da19ac298855b0e7a043c8bd83cf01ee44bc50b834f24e2126c3cc880502425b148d88747004a590c26584f30cb21144093922b07ea519a093c04705b203dc08480b1205e043c0368a17093607fc1e7827b22f644bc938879905c20aac138834f024214c4b6287470cd646c40129643099619642b382430ab6254494385e307521e4c326873d09e6118c339879d0f9a0c5ca0786d30c2618dc31c847502620cd413c87f50336395c80496811665048650b81272ec503de02381090162043c81782e100da14c4a0780f7093e5b140a592ff031103de02382790212503c08780470dd219ac298855b0a0a1cf409096c5290203da090c0b1079e40bc33786d32ec617146f585e30d8e13dc2dd81870cf2347a087c047021202c4170902f055609c4333806d0cd614c42ad8505281e5174954972f002a005c23181af2c8646c4b1d822109960c1409585790d26127c0a680f72e5e0fb4933818f205e043c20881b9091e44a42208ff4821f09ec81782510f321e8440287610276043c72f8661259e05141d58159207e431409085f682b3527c9699176828b4984a4f924a827709443cc8805027609ec0b9848f04a21e64402814508823d4c18790bc828b3cb4a4f8fde827704ec2208f3f200a00bc0b18fe2827745bc9699240825702c4170902f27e5046e0b9913a821f40bc0ae848f1f9d03ae0c980a5015600bc08740cd823620444c082d10901011e084855b0e7a1be433780470b3e0efc173846301d5011e09d80ff021214c406696c50276011c374806d0dea156c39e940f08fa0514bb181271cda16340ac812b09ee0f2a0a2c66b019a0424165804702765404166940f02121bd4335806d0a625b1423e84630a0a5d8c09380c102ca126c2478d0b03a248b420b8af11656378c5bc41278ffa0512066c13b08c6011c0848531281e266423e81a72e861be433586f5048a2b94093866b150e127c1f682e702365d8c2e296870f32115440284c10ede4bd441180cc834f01b437a92790b1a46c484d413b808e199c33781090dd201b433586f50ab61cf4a0784690222132c185818308fa4dd4348868d0aa20ccc09d829b24f104eea07810908fa14144ad8ae5009e54cc09286cb0e6e3214142831c808f199c337810900da19ac37a855b008e11a4b97811109960c2c0c1937500961a443468a2106660a6c50b40478e7a042401386f90ab6) (q (ReplayFast.packedGroup 6 0x144436b836902dd056e09380a7008e061c04040b9824e134425e8b0118760cd494580b913310526023814909a203a20a4c047024e2c4411e833501364bbc25e8c5e824f049c0a48047011e13546384149811e0522093c08f024e052626a8006824f0204093808f02924f0426a8c4e8293052426a8081045e056c0478b9918ca08ec1c181a30a665d5ca09957501a64d2c1718c4f0a2a09fc0f886110b8e115444041498102049c0ad808f09aa2e640a4845511d6134c3f88c4110d6118c62a90f3189d05260478329029231740b0816f835e06920b0c7092ea9052619496011022069415d83692b2e0eba093c08f09aa2a0204bc047011e02045408b9918e24f04627400798d2001c0bf409182fe31aa047c091011e025a048c127011e30e40a48091024e134c0a04091812205260938c4a827f1adc98a4091827e0204048812701ce4e5c3f587d906da1cfc19b866b0cca19b408e83b302924f3c0d28ae706ee1c74149820b182245f40e48319030d052619b811d0cda0ecc093808f187204fc040809106da4eac6228585272e1fcc3f4823305023a949c78c490cf6109c39183610d0a181c0f685052bdd04fe53b81278122049c53e8081011e29d4308813f14be051c0538527045e07b41b48a71066e068416a8ae70bb6303c2638a78827f18441148254824f023c237808101224f04119808f024e2e340a38b0103de0da40d2833703420b5457385db181e12fc61d41278122049c04093c1046607bc1b481a509a607345714127810208cc0a381ef06d2069419b81a105aa2b9c2ed8c0f09a612ec58340918cd631ac047866b01d204fc2698b10811f020409382330122023c0a4851d095e18442054149811e19ac0d38090811f023c33580910046177c19d84e509ae1c3409ec2dd06bd024604081270cd60244229876318d62e549e08c4a8123049c335808101222c44585873f030e041486e8463161205ac582411f921a09fa048c1270bbe020419b80910d6619cc08f8319027a23ac02f87ef0fa24ebc13f411f866e177c607854b097e304a048c337011e19ac6358149023e04940488b950632058460a82c502760694196827306d202920a4c149097e31620a4c08f0cd631ac19b8149063230541628811034a0b7426f41498bbe0cdc336805f009609fc16e899326de104a093c12714fa052422984cf014d05260938a7d0cd6052454141278e7e023c3358a830bbe0cdc3368c0f0cbe04748d58a79024e29c41f28eb7034206b40608a5f122a29ea093c0810d6e0da40938a7b21ba297c53b82290e25023e040873706ca19ac0478a8307060ddc1728a5f034a13940c886b7227a029a047c3830cd6020439b83652d9e1fbc3bf8233011e152c0ba8c110ec6061c23e8319027a05bc19b82e50115023e0cc866b011e312a0ccc36503324b5c28e851f099e19ac5888453173506664b1866b150505d604087372d9e1fc44358175173643cc2318b9082eb020439b96cf0fe61dd49e084c10331023e1b2808118d629f430882332d3a1c0c9e44081810231bc0238c670073133401c408182ea2e5c1c1808f161a020426a8c6c81030cdc0db808f161a29fc0dc8c170e3a1a1c0d286b306d20c0c04080a504fa3b520dcc08f161a06e426983028373023c5868319036e177c02f8109181e09fc045936719a506de0478b0d099e319a0bad3970fe60db453f85471899023e0478175036e31320bac08f01361b4c0bf8c6d18ce0cd494584bd18b5023e181817506061cb453f82330676051c5cb836d03721cfc11e9777023a13ec0478505039a069435b8f850cca19b40eb83b307d2178c9e68c8501925da40138a2e839b08f40e4c33b1f0a0e7c07883308373051c5cb93b318cd06de53f84e508a6047c5cb80c9039905d62688c6c804706940118c3702ea2e6c0a381a7899e2c420baca8306ce4f420a4d3b314bd008e0d286b7004629fc539814906d205d453b4023846a069435b851d034e0cbc01141a786d24b5a0bfc4cd02fd06960d28c27099a308c0d38b89028e2bf46128a711836136c60e8c1f1382118c61041a794e230940d38c29036e306a0d3c1a5184e011c2668c22834b069c60f8c250372308c53882350a4206920dcc047185206e45c4814715fa29c460d8233184a307c30885270392302c18c83b12d361fb4381886126b1072619b83b68373306c6128a71036f4f0460f41a78cd630a20bfc13318e100e633580078396056c0bf804718da25cc4bb80391732001c627411184da452a003c51f0e6a0324abf8007022100e60e58335007105fe2668a808267069c0a4813314ed052611b8a728267069c53f894310ae1fd40998a5f034e4e5c5394133834e2a0453f894310ae1fd442788610c221484395838314e60e7453881b72dba029c11c813302fe1bb40a482e701aa261a0dbca73062e0e8a0d3c1a7028e072a0d7c2cd2c9e20ec10f86a28357147419784ae834f069c2668b98834f069c9d980e2834f4ecc6198525046a069630884ae8333118c62b418796222b8c9e0810481771a1c9d680ba82f72d0457b8b8513962cba0aec60f096905661b6852b0cd1031e30880e8811705b40454011818e00420aac681030902868bd80a12cfe53548ec4153835611ba0a7d62d009a328c1374085837a0214210414d804e08f43d68047193a0cd413f814904dd) (ReplayFast.packedGroup 6 0x2ccc00b80a6808b4c0c01d81651e9d00e618485728037037c07a872f09f9005e2cd80068013002404d801702a6002600b8009081a0f02004c0910126005c024821d012200e4231809504fa22f48bd82530f36219413c80790212024c1f68273002e012402280090706179c12e801b011e0d3a004c1392b9a58b4004810d0ab628da04bc0e3024a35c455f8d6f23460e1a04ac091117a024c1f68039008e09e413e801700921a5432f8c0f0cda087417282dd280a15e423f91b708120a5431a86a307a6150426188872cfe162a048c017288601ac032806703fa00e423492bf070608eca098da50aba1bc49084073a88601ac032806703fa074c255823b28261bc4234858508c100e601c840d08dd00e60f4827304f209f400b804900f245ec129879b10ca11bc1f680930212087401c804500e60e0c2f3825d00361254047ceab03c606fa039c2050a05011613c869b173900e600b804908de024c10e827904fa07a413991ab05ca0b7415591b7081211ac32380cb016a1184130881b280a1a8c10a89a711fa045200bc279002d00be350923e802f005c206801701fe09f4355879b10ca005c45e917b01e2011c03c810907da09cc003802f0812118c0228039093602bc223843900e6510404840739a1606ec0ab837b04664ea430880730bb20da4687828b165100e63558799253600e4350923f24524594047826706360962022c125012900be0038273002e026413e86ab0f3621943d087b3117a45ec078807902120fb434a865f23561c342048463012a00e424d80af1da600bc14d82a325a21524749402f808a00bcaf48fde80731aac3cf87d70f32201403c80970072098c0478415014e0c9c11982be81e3005c04d801701324aa42358451002e1024078827d0d561e64402807902120fb41398007012e59fc9428363150e282c4ad851b0579025e04b86a1079904961cb80e281e309f400b8099117a01e408483ed0d2a19ac8d5846b0812032c139846b08a21aac3cd88650f3220148bd8095012e126c05c80ae8197106c5148552817310b430891b8815f41cc75590d6812f00e41e6409581c60414b3f83190d561e7c3eb8039064a023e0b290b8802f517400b402b933208f40a397770cda3e141a180ae802f11bc047801704fa020404b82e7028e011c234809505364b2c2c6802b025649bc2a093b8812b09cc04a82e7028e011c05c82c305a6507c07886232e62345414881e08173011c09580250be231fc9f94097847a0caa00bc46f011e0a8c14c823d002e023c04a846f08d2188c0788999028e011c25b80bf08520d0c51d409187a218444ad408f88de025c047823b017211bc04b808f08d209cc13e809129ca04ac09d831327be1c3c38d80cb116651d2065c04729da31fc3a9408f84fa11bc0488079011e20ec15b81b2811f39cc04b800704fa11bc0488047011e17c4065412385fa298c5d988c905f5032e02382ab299e077c646408f8296023a04bc00704e609f42378091008e01e41bb838303660d94008958d26e9023e0238d7101c60414047831f1ade0e1c55f4091a9ca09cc06580910476025c05c812a812f04ec19640918cda024460794e5068639cc057809728f6045414e82eb04165b4a08aca1d0555032e60794e506860e0c3368029015f11a4607873f008e150438686ad0ee6269c2f04097876e04aa048c27329ca011c04880970e3a02bc11d80b9864622cca2d40af81c6039c23e804b04ae0db49ec409782560cb409d847d0fc5024608280e3181e0e0c23e82db0096270c18c84bf1931023e03c81b2810308f439f96e30cda12dc7c280db235604ac08a83e48023256c1e8831d150e1ca435b8387002101ce54385d9048900e62b387fa805f59fc24d8bf4804727bc2094007805e001c61a84d5000e008c0178c3515fe1344615809b097a1cc4617402f804600bc003876315fe177c39f8337131a12fc617402f800e30ac269800701c6008c0238c37186629cc0658aff015e08f40e481a4804700bc011803902fd008e00380230cd630da011c02f00e61b4c1bb802280e700bc04086d3004604cc00380731976133c57f4073800e00bc040808f14e603043958b8b012201cc57f4091810200bc099808f0da6008c14d80070cba37cc048408f805e020404783550da6001c0d58c32812312e4617408f805e020409986d303d20cec01182ab0522023c17382d301e25caa047c1330da6008c09680f1067613b43d4813c810300bc0038039186d01ce28f8125040100be6188007811e025c0178091000e02e42668141172a25a44b68a7d024e020439b80731812065c60a831b11d61fcc3c4877509a2312c29481e5031a048c0e34073812e023c00384cd02822e5453e82330b821fcc38b8c4a805f025c0478007017213340a08b9514fa08cc19a939706da1fb4430802f02b214ac1b58c61034a251c1bb8c150636474a017c097011e001c05c84cd010205045ca93970fd61fb4430836d066a141409f81a506ee4bd43f787d10da6049c29e89472e7a236460a82bb05020c6c26882ff00e6042401790f88283051c05cc097024e023c0e58b0a812f02e4093808f161e051c04b40b98102052405c84bd0282051c19a823d01364bbc5c98a792782311a0a0c1270102029c0ad816108c605044b58b0482c3049c0538149011e0c5c22a81f11612)))) (q (q (ReplayFast.packedGroup 6 0x548178fd305c202947a180171f2a5c247c3934f050646dc7e4401585c6005c004800f205e00547cb8f4504e23df4aeb82e11c9a1e6c43287a10efa02947ad81bd1c265cbc1f684d5125500561718025007a002481782e1001e39343d0877d014a09c419b801700c601b47fe84412e5e0fb400a810f1ef606f470984d510d901b60078e4d0f3621942c98271066a0cdc0c7810527da1354057406385c2009401e8009001e39343cf87e70b26029419b934d050601b4383833d299e3d4c24c8fc6804b0024170800f1c9a1e6440287a104e20cd419b8f31004a0b8c00b80091e66090c9338f2d0b4a0404b97818f1e76005404883ed074e018c79e84192a81024623e92bd032a2e72012c0091c9a1e743e68593014a3d0436c810b1e7a0b8c012406d802e00241b986d30db24ccc7c9402580120294796934d0b4649fc383400f85c2009c8178017006e009405582510f421df400791c920a203ec17190d6801f009c0128337001e02440b980158b4a4aa4036972f002a31fc218845908c603da048c335066e16940c792bd173a011c344400f806e009c170802504a21e644028cd5015609c400b8091001e03b42248173116a52a48ba919501b201741fb85b31e19003e171802705c20094055803704a2165c3d080910ed607d40658163001d032e01386a721a9024682682e309323f92012c2e3012255a43cd88650f3e1f9c3d087610f324a6c2c9803705c209c481780eb01ca5cbc1f6818f0cc2397c44880ef0192032c06e94f32a0e552424181f906ea0092075c01705c20244ab4879b10ca1e843b0877d0f32201466a8593006e09c407580ed08825cbc0c783ed0baa0094a5480f101f7058c32440f1a17a46dc83d40ebaad21e6c43287a10ec21e644028593006e09c40c7968b0baa430c7ef40e5a00e0d347f3409185c60cd40488163020902462d2803704e20cd41df8105031e0fb426a809081bb41cc8b68101074e3c142fb95da81971e6c4328799253640bc18b8017212245248de94f32a0e0e9c7828f912bb6532411680e501fa17da05cce110826013a05ac403244902be004892b0ba23de2051c80124b50246b3a93e10b5a41ba00bc2d9002d007600e927c80a3413c31581f906020dc2018c04708dd00a61bd83a2804b009c00480eb003f13a4052401d88be23140fc92de802f005c51882dd003a005c0288027001209fc16d81850116169400f8025005249a41554029800e029c06f825b05760a0408b82b300921efc97a857904da1f443f5803106ae207c39283db16820bfc58a4025802e531400b85a505560094844401f802e0b6c2d2801d00a2022c0258009030a009c13f825b0146007c93482d3073e0aac014828104da047442a872500de0242051c017004e1c348d582db0b4a0074028808b009600240c2827f04b60c1c1db89650c8a01bc392809105020aac9b48e928123001c05380df0566085c3e192f510a61fac1d18b3f09324db2018ce170255009636980170b4a014401b82510f421dac013800904fe0b3418483070c8a533c2f185fd099626f407d8deb203e1d248f8401d85b6007416e8017004e002413f81850b4a00940189269002e1694013800904fe0aac1a98357009224ec06e87410146140a018c0170b4a007a012c0170b4a00940239088804b00240c28090803b005c013800904fe096c00382db0cd61c3433682dd030a007441d82d32d26384493482ab00520a4c2d3826d023a2154392802522f2057400c80b923721af451180a6804b0024013866d04fe3844934926704a21e64402866b0d2a5cbc1f693e108d614042a1924d1fa2114421e401d802e009c16e866d2356002413f82db003e0b3c13483b7003a1afca2982ab299e0efc2018022803f04ac012801f24d20a5c155401d8012009c16e81850cda0b6c335869504fe0ba41348309060e0edc322823f003a1b8c01882510f3e1f5c19285f90b91021e3158086812b2ad42cd8cec811f42e483694f31e9d005e16c82dd004e1aac3d0876100120dbc04780170012010c7088e570826013c01d86b126063c848ec401780120b6c00b846707de0dbc16782690d7e057c048c3ad08d5023e00482db06de009c00b81070cda46ac04781e9117a0a9c23483792722514ca598460811f005c16d800906de0fbc048866d08ce041c0228e11082604ac047801f10a9024616981a1073e04441c8408fa96a1aa413b404586120c1c2b9864501a63fa2014c1170a163ab200bc2dd002d00764bc8fe8802f0b6c013802900120dbc70880071cae104c04e862b002e011c00e8c9d009e09bc01d804b0d62015498184f8803b011c32b866d10aa1cfc009801d003e09b41278049041606b408c40178012061400b866b16f9005e0048185033603a400b85c9008a5a5c46a967e802f408400b404984de142c00f812a805300241b7826b004e00a402391c70cde1b1c2778049011e0a6c048408f8012023a024c04700120124237402985b600240c2819b059a001c15d80291daa17c463f8095015e030400d82570156172423e817b0d42473a057c18908fa323480482fa812b00240c2819b000e533c15580c125ce006c50996470b920d1a014c00908de104c23583d70a861214014408f80a6023c49f409186c211aa00dc00917660bf400d8a62811f0a5401c4049942611aa00bc3030012) (q (ReplayFast.packedGroup 6 0x45ec938879f0fae002c21b967f23c600bc0b68042801700dc005804122f649c43cd88650f421d843cc8805018200cc0018009140259fc8f1923f2456576c7408f2129fa57a40b3862901c21a7a006d19f230e550c8f8400b8082009c01980370006005c004917b086e49c4b3f87990f421e6c8f191b5206e48fc0b689850d421f1c3b0876b10ca0004005800d00ae01642af93e10faa158c07780cf05920c442d4887f19b9021e8da8249247101a6406925080ab00dc00182510f3621943d087610f32201401991fd0b260152031d05113ce175481f4055a3fa17548f540338082001400180170012018c1b78033018201349a5805500d2035cbb28e6d0536009c3a680070062104c2e1834b0aaa1174669806f00f6021c00d85432425021e0138339029d01ee333866f066500c6018806c80d3010403180550066000c004836f000a09d4b3f80030012005c1b7934b009a00dcb4387990f8e0a6c034841326c20d2c7088247280a0ba40a591a080d3000c004967f002e0dbc01b96870f421d849128069011e4782034d67f009a00dcb43879b10ca1e843b08799100a165cbb291911bd61b4c93685d523fd0156001800906de09d403440338006002400b806306de010401b96870f3e1f5c2cb82ab004e01a401991b724f205cc350816d130a4f8419280550b4e2572019c04100c6005c001802700d2001c155828100120dbc12d80372d0e1e6c432879925761f1c2cb80052cfe00cc20993610792170c1a58e1120462284a0282e901c646841dd839b011201ec0ec903480f7165c01b8739050e5bfa019c04100c6005c001802700d259fc003839300120dbc12d80372d0e1e843b0859706064894315808701421f0c3e0877500f600cc044808b011f2034914408b8c721ce40bc40898bca1b546f54033815600cc8ff407ba05a40d4aed80df071203d2036c0c7060501a61f68003002e002413f92251cad018e17280048087073c1924041a6ce001601b8003002e0024173836506de09443d0877d0ec20614021808b014e018c020805b0112003400280690252032413a820680d3000c021800906de010413a90d680b7002401384368083018c0018009030a010c04580a7006e005c1b782510f3621943d087610f321f1c17383650b8e164c78284370112003402b805900820e0c151819b00b6431450b84570aa9010601b80030012005c12887a10086022c03185c7086e164c0c280a70f3621943cf87d70f660b9c1b2954b2176478c02086a12dfe16a4b68832680c7000c02180370012005c1b782510f421d8417380270b4a018c8fe90d7091e2034930849924a2195493185c3076654042b88df918fd018e0018009030a010c04580a7006e005c1b782510f421d8417385931e0a001415180b5207e43142db90c280b701ec0648529201e381c80f82090ac606441644043802e000c1738009030a022c002803d814e0d94001800907060ddc1c282590336001c2cd8af517062cb4064852d0e5a1b6a007ce9304c100160018009030a022c082400385c60024001902f001e001424d8f5a801f0b8c002827b205e000c138800f0936435a007c49b0de641ca002d02f001e00240018fc1006e09ec138917b247e459c938805b0f421d8417190c32175000e171800f066a0cdc00480432d0e1e843d9803d000a000c17080a5016201a403184390936003c0048f571ea6367c2534063866a1cccad140038012003c00280031f7a010cb43803d05c20294058827b1f7e005c7c68dbd01821e6466a8329066a0cdc18b82711eee01440318fb901520a6c7c1406380123efc2d780171f1a165c12184a31b3e49647dd860b015901460828d7101c608bc01487f30fea1dd40798abd15162b0431b82f90daa04c2001c00f001200147a782e1014a005c7c682b503823ee40018062800b001424d80170012003c0219687007a0014151827b066a0cdc817825700a2423c058806921aa533414f8d9f21a22a6414d907e80d31e843d984430db2568c08284db1ae50146004800f00865a1c3d087b3007a0014138833707fe5044379854f20de41c40588c7f2089001613d8051007a002400780432d0e1e843be8597066a0cdc00b816300d246cc70981b105c202ac002955d04e24592002c4d116e20014a184069866a01440b180a70012003c02196870f421d842cb90c300ae016402d807b066a0894028803d0182003c1388e7105c2454c0da824c80a3003c00b806d04f642e4200902f04ae421401e80c10012010cb43879b10ca1e7c3f387992536165c18b8271011e41b417b950700d25574aa995490d3a05a416f80df0682200c02880e280db0a8c01ec009001e0b8413d803d014a01b424d80091eb215a4796406d8012005c7a78f8d1e725c240de8f83050612642538fb920623ef201ec27b007a126c1fe88cd04e201b201ec2e104f600240078043066a00f40b180a704e25a1c3d087610efa005c04880a3015603ec8d940a382c6165c20090c3042201ec0de9152812340d41a68ffe807b0b8413d8009001e010cb4387a10f661e6495d929b205e09c401e406d9fca1bcc7eb4063a36e3e0a01ec597002e095c8428fdd21725c2401e94d520f2408c85884212166115c21a403daa0e41b45b9954a804b005c0048f971f96550c7c44015a32e3a84051400fa98a0b8c004800f004e) (ReplayFast.packedGroup 6 0x4ccc20940338006006c00f8007066e0c5c00080c107060f1c014803302c65314b074033800238c4a628f668053011c071822f00521fcc3ba93d309aa2afa00fc3372382097472480370066007c237403784ba011c01e92bc803f0e0c8bc9453238209740038e490066289400e846b07ae229c20984b10e3615c44f7401b800639240038337062e00dc06080410706010c00f801a8087029c1198121168101060018317066e00dc0208047051a104c94a88f08083030400383370706392418b8041144a006a020c0c1000e0cdc1c18e49062e5d5c08280a708c6006c119830d16862cdc0b58b3a806f392412e91c1020a00dc01ec001051a560c897403784ba0a0472480a70066044c10b4033847631fc0c040318002166488a84471fd9007e0238b7c800b135435c400380060cd40038317000a0a8c019801f08de011c00a802f800240340178f7300624f0c20f4033866e066c019400580060cd40038329066e0c5c17082ab0502001400f82ab08de011c00a8001201a00bc7b98103006239ac657402f800210040b1803120cd00160008007014e04140178025008e03240028fec802f00042c88598800b00041c980a7004a50c4a0a891d24ee18e4315944d261a2d0c58a87c10daa19dc0bc400385c20cd40038271000a005c14d80b103360cdc019801f07da00040018b3111b214fc2268f6e8067030418b80b10035005e00082e108fe0a040028335062e00bc00b83951fa9005e00082e1062e0cd4002847f050200bc2358451066e403400b86d3006e3dcc2c78ded00663daa01bc001201a11440b190670b1e37b4019905e802f08fc13883170e82005a019c2d9236d005e000847f050200bc00f846b08a2499c003819b1662007475b93bb07ae104c01980171ee63d1c7b58103010900ce2b58459236e116c3ac83bd0aa100be00380a7020a085c012822b18322cfa012c0a715d2513457a400585c20cd40038271062e001414d80010182011c1f6800707260ca419b819b062e006c00f80251ee63dc47a38f5f1eba17a42c785af05b23d84028833f29fe3db49998f671c6212740b84025803e011c19b8003800240340b1906720a641542f4858f0b5e0b6482b833f29fe4184999905d0f5e417c6cf807f0006052a00dc0a7020a037c07a92930fe200a45a181f9167d0016000847f0502011c23180d9000a3cbc7f68ffb002e50540538105289a0962002c001000a007c00b8f731e8e040c0de80e6802f000400f816308220056071919d01ce01dc1b68ac08027029c57b8b81170a2d042c08b668013029c08280c915d22be42c38af2800b029c08280c915d22bd44b58aee800700040f9906680030014153802f0026000c004836f002a170c03a8027000a0304000801705460a6c137800706960b9c05281a900e254dc66c934b001e01bc03d801a802b004c0138009005e104a009c00300120dbc00b9225000600241b78005002e004c173804d002a4d2cbb24015800a004c14d800100120294013802f1cae00548bd82530f3233540188024805f5314002401580060024000803b22f6395c129967f0f363efc7db88650a0d004e1518005804e0012006c541008e14ea002c00d117a000c004827f002e4894004800d14621684002400d8006002413f8001002e003400985610f321e8495d87b3002a0fb42aa800908a2115c1ac95a31f820f9c79c4015801a000c004808704fd004e001800904fe005c05a800d801200346f485611cae104c00a87a10f66004c01895a28027002472b8003000200ec7db85f51f7d00369b38003002e1694173800924ce061413f800100760e0c1c280072ef25cbc0058015001a4aa42a185590026118c2ff88550ce100560018009000200ec7e985f51f8900360018017001206141738001007600f450a844902ca3d5a005c019012d0006000874500020a9c001800904fe000400b88bd244a000445e93990b420024002ce57013a07a403e94b30006002414e827f04b607a400b82a505ce00140fd8006800b04d42d84001804e00dc00282510f32335417280430066005c005829b00aa0054020803300b60034005917b006e09443cc898500ae1e843b0816d000200bc1d280c10f36219412196ff0ac61a84312876d0fa9015602680b301865d92006c0050016000c14d803704a21e6466a82e5008200cc00b91e323ae003424b8e7d23f5002e00280410066002c02a802f091a01641a78d951c5a498202cc041008600cc02d805522f600dc1288799130a01643d0876102da00040178497091a0e943cd8865106e0f2412187392dfe158c35086250faa3374bc78879094a1372017c04122f600dc00282510f3621943d088370ec200cc02d8043001648fc02e802f2dfe50140b693e1093e00042d484dd0a365e3a02ac0050006010400580330106478c93c848d1c5a47da021c0270066002402087a70016001401b800322f6104c02a92710f421d84034804308de11a402381c308a203a41328f910a4e493a021c03700660154020917b24e21e843b080690f3621943cc88050012104c005800500c6010c222846908a23e441d0924f091a38b49254087802e489202ed17b24e21e643e38003001209fc00b91b52472073c7474043900a00dc00b923f206e48ac02e95db293e031424f9405010d002e0138041006600dc001800904fe))) (q (ReplayFast.packedGroup 6 0xe817827b0005000601388bd0006003c00091ab01b6002400d809304e6004c006812f0d461afc155829509c60982006c2dd013258b409c95cd021a0d7c2068e510132024c33588bd0556533c31f803f029600341e9802e8027000445e8003001e036c00482e7003209cc00980148033026404994ef147d005617392a50095004e2068001800222f4001827f0012003c009812f026e4d2c15593670826170c125829504c1004e000800f117a000c16e800704fe0024335801b07da4afc9b384130b8638442aa8457029e02ec01f81f7002a2ec2000c00f117a0024001866d05ce09fc000801308260fbc0228e108027000445e8003001e00243368013235646a41559453003220eca6789ee803322f4001827f04b6001c00d8041014e037c004800f0cda00048d482ab05020acc3e1882110a647042829453076a004c51291ab05ce19ac70881170046012400c8415023a112c39285570461000600d88bd00060104053800f0cda001c009827f0cd600042098e1110760bec1f8801e800322f4001800f001219b4009804104fe19ac00d800105f60b14708847b0039006e007801b117a000c04d842306de384416e935c803722f400180fe801f008402880d3004a001c45e8003001e0e04004801b00f209cc8ad825f0059014602888bd0012008401280070006003c1c0801b00f2102401694412509014645e80090556118c06c8021004a001c001800f0702006c03c840d04e600b401f8756804b22f4001805f0049008645e8020800300040c9404d8002107a025c0010b89010e0008a2e808300044c4403f800244ba01ec00121f500e60009104806f00048814033800243e2018c001220d00be0009110805b256c54383d1005a03040798a210eea21fc2bb402d950e256c23f8281005e4c345128233045a1f0c231941301c620a40a24021803602641398003001e00b4102805f000e00840238502805f256c31e8a86805b000400d840d04e6000c00482e7005a0a6c4cb85c48043256c5438ae507a21b3c010402d80020b9c206847f29de4a942e24021a896038a00dc001004a000c13f8007001e00241f6802f05020a6c00d8021082602e49b083c9204600b435180bd225e00c41f8927c8063118c0928d54805b00044c491c100c20ae200dc001000600bc14d802504fe001c007800907da006c26c80b9006600b40188143299e44bc0a540318002000c13f8413000e0b741a58071225e025a016c001005a02942cc911500623fb401b851902fa1a841ea4033800209fc00d84130b860fb405c829b000e0b9c029828b0072533c14a912f0d8e025a00dc27f26ce00040c9819b0502096c0038989014e037c15987c310a61dd407a821b0da6011c01994c7003500ce0cd895b15ca18cc505402f804a000c13f800f00120fb423f802f017200cc9a580d501a600e41734033800206a4060800304fe096c003803328de262201bc16d014900ce0cd80a701be03d43b792f510fa160c37f85cd167e2cb41b393a8805f002423f840308f500960008003220a441c2c7827f001e00241f6802f05363fac01281b1004243ec9b083990936376c025809f0d45008601093670435009600080030012003c017829b1fd60a0488290f90076001c1f6802526ce43ec1cc803f0a32513407140258002262402581bd004900be000910704fe096c003847f018200bc010934b1312029c08281c504b100be000910708fe43e413f802f082643ec70881a90d6203e40a5402fa98a11fa007c0010006026c00783ed005e09fc05c83c326c2135c07f80090c4e0554019893707e2501447e80d1095900ce000819f00120fb423f94cf052a44bc29b866f0a86052c0bb9204805f000c27f400f8002000c004805f08ce003c87c800121f6017c13f9107030a104c9b080f91c22067c0a5400fa6ce000c02f818480170004890849b20cd0026172802f05320a8c004825d0006002c11f8033006e09cc00091ab081224940078261016e186420d89810b8900de20680088067002c0048003005e0ddc14c82a304ba0e1402f836504e6001c00883632509002e000800900060b6c14c82a304ba00bc1bb838500be00cc3328ed50cbe0de4749840d006e002c0714037800200dc005c00b29be171201bc001020a4f64073847d063205440f39057069231da019c009000600bc14c82a304ba0e1420680070002017c04b912f0016156c0ce85c4805f026c004c3850011007e487859b23710026004800305b60b9413f82a30532007c20980531c22264c0388650803f000c336801305460e0c16d82e50002000c4c4827f016a00762a180010d2a140489c91370b1e0072009c6b31daa1a0c08f400b8002062c1ee400980020b94001898901fe0b6c13f82a30012104c1a5807105710026151838306ee0b9400180ff05b60d940058009003e20449424009800226240048fea80174ccc003838305ca0d94000800304fe03fc017819b1312029c12d84630026002c01985d9082a1a8408d4033814e037c5b2871f16d100be000804b091e4402014c0df0119007e0038365002100762a180011ede3fdc89b95552249006e94280470375000e13c82e30006006c00f80c1000e0cdc18b801d08de00bc014401d8006007c7248007066e00cc512846b003a0a3420983d711e1007606980d50706392400e83d70c1a) (q (ReplayFast.packedGroup 4 0xa2c167801704e609a400986bf0e16057a00bc001009e0b9c023958d002e0c54bab84890095007e1bc84850095002e172800a802b0254181400b8006006c00a8001001a0a9400780470012002c03695ca802b0e0c1bb83650002003c023800d01d2001c0048003076e0de400a801b8d6200f200ac19b06061ca43158705002a01045268aeb00522c5a00ad4e50035004e18a89fb068d004601980370db200c2006d779001e001c00480030002004400a804700f2539413e8273001a010c0358023151e510c00f801705ce0b349ef9179024500460078047000e0024001800106ca0a8c14c82a506ee0e0c012804d0642004c01580111432115c01f802080570de406d86652e9a176c22b8360804b0d94023807904fa09cc006804300460044ac68b7080471cfc2974021808e025a00fc2b702550076000972e80370d0c025401992ce0dba00ac0270099004e01d83fd00790026004800102a500260018009004e004c040800e8027003c0018009002a4a0400982e70cae08f44cc85dd0656373c14890c7009500560a6800e802700042d283c51c8d002600180010012009c0c2802b08dd0026004800f800211ba006c03907f600d2004c003047a266415182990002061494084b70d4a060c195807904fa02fca2e8009009e06ca004c89f0085) (ReplayFast.packedGroup 3 0xe8001001a003c02380e90012000c0058013002e001c002823b26ea0b7464e881100220dbc4b383e30346525a008d37500ce510c0ed80651b5a168400840058066000407480052041001e00b800d001e00240018001009e001c11d81f1019a1d9c9ba40078002003400b804f0026002c003800f008e03a40048003004e0b7410f88112886005481086b9063e1324672401581561a8400a40178026003c001873f076e047400b801b28f208ec0ea80188037005c009800f0006009c1b7871910a9005e009800f0012000403940138006006c001800b05ce0aec006800f008e0024000801f009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37355 : (runProg 6 (evenMask 217) (s37355,get4 s37355 0) p37355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z6923,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4638 u120 120),Z7689,(R u15 Z732 15)⟩,⟨(R u44 Z1838 44),Z5188,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2744 113),Z6087,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z159,Z3832,Z7095,Z159⟩,⟨Z1023,(R (R Z4811 u72 72) u87 87),Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R Z5598 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),Z6278,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4086 u102 102),(R Z7232 u82 82),(R u1 Z414 1)⟩,⟨Z1364,(R Z4956 u87 87),Z1364,Z1364⟩,⟨Z2345,(R Z5728 u96 96),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6578,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4434 u102 102),Z7426,(R Z613 u108 108)⟩,⟨Z1536,(R Z5054 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z5831,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3446,Z6782,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z6982,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4696,Z7728,(R u79 Z757 79)⟩,⟨Z1894,(R Z5446 u87 87),Z1894,Z1894⟩,⟨(R (R Z2800 u102 102) u120 120),Z6130,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7116,(R u1 Z195 1)⟩,⟨(R u86 Z1112 86),(R (R Z4855 u72 72) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2191 44),Z5628,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),Z6402,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u42 Z463 42),Z4138,(R Z7255 u82 82),(R u42 Z463 42)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4990,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2362,(R Z5756 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3261 127),Z6666,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,Z7578,(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5117,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5915,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3495,Z6823,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7010,(R u1 Z43 1)⟩,⟨Z811,Z4732,Z7770,Z811⟩,⟨Z1934,(R Z5471 u87 87),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6175 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z247,(R Z3998 u72 72),Z7141,Z247⟩,⟨Z1254,(R (R Z4875 u72 72) u102 102),Z1254,Z1254⟩,⟨(R u44 Z2248 44),Z5670,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3151 127),Z6455,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4170,Z7299,(R u15 Z524 15)⟩,⟨Z1453,(R Z5010 u96 96),Z1453,Z1453⟩,⟨(R (R Z2399 u102 102) u106 106),Z5782,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6727,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z690,(R Z4534 u96 96),Z7609,Z690⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5145 u96 96) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z5991,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z6846,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R Z7047 u82 82),(R u1 Z102 1)⟩,⟨(R Z938 u20 20),(R Z4755 u72 72),Z7840,(R Z938 u20 20)⟩,⟨Z2029,(R Z5499 u87 87),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6219 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4038 u72 72) u120 120),(R Z7182 u82 82),(R u15 Z309 15)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z4902 u72 72) u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2300,Z5707,Z2300,Z2300⟩,⟨Z3201,Z6522,Z3201,Z3201⟩⟩,⟨⟨Z579,(R (R Z4334 u87 87) u102 102),Z7356,Z579⟩,⟨Z1497,(R Z5028 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z5806 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R Z6751 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z710,(R Z4580 u120 120),Z7649,Z710⟩,⟨Z1809,(R Z5163 u102 102),Z1809,Z1809⟩,⟨(R Z2694 u120 120),(R Z6035 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z6936,(R u1 Z7 1)⟩,⟨(R u15 Z741 15),Z4648,Z7695,(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),Z5192,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2755,Z6094,Z2755,Z2755⟩⟩,⟨⟨(R Z165 u20 20),Z3864,Z7099,(R Z165 u20 20)⟩,⟨(R Z1044 u22 22),(R Z4828 u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,(R (R Z5605 u96 96) u120 120),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6287,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,Z4098,(R Z7238 u82 82),Z429⟩,⟨Z1382,(R Z4961 u87 87),Z1382,Z1382⟩,⟨Z2350,(R Z5739 u96 96),Z2350,Z2350⟩,⟨(R u63 Z3244 63),Z6590,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4458 u120 120),Z7436,(R Z617 u108 108)⟩,⟨(R u86 Z1546 86),(R Z5090 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2538 113),(R Z5857 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z6791,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z6989,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4706,Z7738,(R u15 Z761 15)⟩,⟨Z1912,(R Z5453 u87 87),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6138,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3895 u72 72),Z7122,(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),(R (R Z4859 u72 72) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2230,Z5652,Z2230,Z2230⟩,⟨(R u122 Z3108 122),Z6411,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4147 u96 96),(R Z7266 u82 82),(R Z480 u26 26)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z4994,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u42 Z2366 42),(R Z5760 u102 102),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3266 63),Z6695,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,Z7586,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5125,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z5958,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3501,Z6829,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,Z7024,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4739 u72 72),Z7784,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R (R Z5476 u87 87) u102 102),Z1944,Z1944⟩,⟨(R u49 Z2927 49),(R Z6190 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,(R Z4010 u72 72),Z7148,Z262⟩,⟨(R Z1260 u26 26),(R (R Z4880 u72 72) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2252 44),(R Z5676 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3162 127),Z6470,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4178 u120 120),Z7330,(R u79 Z543 79)⟩,⟨Z1464,Z5015,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5786 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩,⟨⟨Z694,(R (R Z4542 u96 96) u120 120),Z7630,Z694⟩,⟨Z1765,Z5149,Z1765,Z1765⟩,⟨Z2652,Z5999,Z2652,Z2652⟩,⟨Z3555,Z6860,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7056,(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R (R Z4759 u72 72) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5504 u87 87),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 Z3002 122),Z6234,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4052,(R Z7193 u82 82),(R u79 Z344 79)⟩,⟨Z1341,(R Z4910 u96 96),Z1341,Z1341⟩,⟨Z2321,(R Z5713 u96 96),Z2321,Z2321⟩,⟨(R u122 Z3209 122),Z6535,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4353 u87 87),Z7364,(R u44 Z583 44)⟩,⟨Z1504,Z5035,Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z6755 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z4600 u102 102),Z7657,Z716⟩,⟨Z1815,Z5168,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6050,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z6901 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z6971,(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4679,Z7706,(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R (R Z5434 u87 87) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2767,Z6106,Z2767,Z2767⟩⟩,⟨⟨Z176,Z3874,Z7105,Z176⟩,⟨(R u86 Z1057 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2141 42),Z5613,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3063 127),Z6311,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4108,(R Z7244 u82 82),(R u65 Z441 65)⟩,⟨Z1390,(R Z4965 u87 87),Z1390,Z1390⟩,⟨(R u42 Z2354 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3250 127),Z6615,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4470 u96 96),Z7445,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5094 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z5862,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,Z6812,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z6995,Z35⟩,⟨(R u15 Z765 15),Z4714,Z7745,(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R (R Z5460 u87 87) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6154,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3943,Z7128,(R u65 Z226 65)⟩,⟨Z1145,(R Z4864 u72 72),Z1145,Z1145⟩,⟨(R Z2237 u108 108),(R Z5657 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3125 63),Z6418,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z496,(R Z4153 u102 102),(R Z7279 u82 82),Z496⟩,⟨(R u84 Z1429 84),Z5001,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2377,Z5774,Z2377,Z2377⟩,⟨(R u63 Z3270 63),Z6715,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R (R Z4517 u96 96) u102 102),Z7593,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z5966,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,Z6835,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7034,(R u65 Z70 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4743 u72 72),Z7794,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R (R Z5480 u87 87) u102 102),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6196 u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4018 u72 72),Z7160,(R Z273 u22 22)⟩,⟨(R u90 Z1265 90),(R Z4892 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5681,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u127 Z3166 127),Z6482,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,Z7337,(R u79 Z551 79)⟩,⟨Z1471,Z5019,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4552 u96 96),Z7637,Z702⟩,⟨Z1788,(R Z5154 u120 120),Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6015,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,Z6878,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7060,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4801 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R Z5508 u87 87),Z2083,Z2083⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6253,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R Z374 u24 24),Z4074,(R Z7217 u82 82),(R Z374 u24 24)⟩,⟨Z1349,Z4916,Z1349,Z1349⟩,⟨Z2329,(R (R Z5717 u96 96) u102 102),Z2329,Z2329⟩,⟨(R u122 Z3216 122),Z6547,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z593,(R (R Z4358 u87 87) u120 120),Z7374,Z593⟩,⟨(R (R Z1522 u22 22) u26 26),Z5045,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z5815 u102 102) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R Z6761 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z720,(R (R Z4610 u102 102) u120 120),Z7665,Z720⟩,⟨Z1821,Z5178,Z1821,Z1821⟩,⟨Z2724,Z6063,Z2724,Z2724⟩,⟨Z3617,(R Z6908 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z6976,(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4686,Z7719,(R u79 Z750 79)⟩,⟨Z1875,(R Z5441 u87 87),Z1875,Z1875⟩,⟨(R Z2778 u22 22),Z6119,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z183 84),Z3879,Z7110,(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4847 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5619 u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3080,Z6319,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R Z7249 u82 82),(R u65 Z450 65)⟩,⟨Z1400,(R Z4982 u102 102),Z1400,Z1400⟩,⟨Z2358,(R (R Z5751 u96 96) u120 120),Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6623,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4478 u102 102),Z7567,(R u15 Z634 15)⟩,⟨Z1618,(R Z5100 u87 87),Z1618,Z1618⟩,⟨(R u49 Z2551 49),Z5871,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z6818,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,Z7001,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R Z4722 u120 120),Z7757,(R u79 Z785 79)⟩,⟨Z1930,(R (R Z5464 u87 87) u102 102),Z1930,Z1930⟩,⟨Z2870,Z6162,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u72 72),Z7134,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z4870 u72 72) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5662 u96 96),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u63 Z3136 63),Z6442,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4158,(R Z7288 u82 82),(R Z507 u106 106)⟩,⟨(R u90 Z1436 90),(R Z5006 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5778,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z6721,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z682,(R Z4522 u96 96),Z7599,Z682⟩,⟨(R u42 Z1726 42),(R (R Z5139 u96 96) u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2623 113),Z5986,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z6840,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7041 u82 82),(R u1 Z90 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4748 u72 72) u120 120),Z7813,(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2006 104),(R Z5495 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6203 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4030 u72 72),(R Z7176 u82 82),Z300⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z4898 u72 72) u120 120),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u44 Z2261 44),Z5700,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,Z6498,Z3197,Z3197⟩⟩,⟨⟨Z562,(R (R Z4326 u87 87) u96 96),Z7349,Z562⟩,⟨Z1493,(R Z5024 u102 102),Z1493,Z1493⟩,⟨(R u104 Z2494 104),(R Z5802 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3341,Z6745,Z3341,Z3341⟩⟩,⟨⟨Z706,Z4572,Z7643,Z706⟩,⟨Z1797,(R Z5159 u102 102),Z1797,Z1797⟩,⟨(R u84 Z2683 84),Z6023,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3589,Z6889,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z7072,Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4807 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2099,Z5590,Z2099,Z2099⟩,⟨(R u63 Z3030 63),Z6262,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4079 u96 96),(R Z7227 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1356,Z4920,Z1356,Z1356⟩,⟨Z2340,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2340,Z2340⟩,⟨(R u122 Z3222 122),Z6562,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z603,(R Z4366 u87 87),Z7412,Z603⟩,⟨(R u90 Z1532 90),Z5049,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),Z5826,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,Z6770,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z726 15),(R Z4618 u102 102),Z7682,(R u15 Z726 15)⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u113 Z2733 113),Z6070,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z6914 u82 82),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z6924,(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R Z4640 u120 120),Z7691,(R u15 Z734 15)⟩,⟨(R u104 Z1845 104),Z5189,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),Z6090,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3854,Z7096,(R Z162 u20 20)⟩,⟨Z1037,(R (R Z4812 u72 72) u87 87),Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R (R Z5599 u96 96) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),Z6279,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4087 u102 102),(R Z7234 u82 82),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z4957 u87 87) u102 102),Z1366,Z1366⟩,⟨Z2347,(R Z5730 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6579,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4436 u102 102),Z7430,(R Z614 u108 108)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5055 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2535 113),Z5833,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z6783,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z6983,(R u65 Z27 65)⟩,⟨Z758,(R Z4698 u120 120),Z7730,Z758⟩,⟨Z1896,(R Z5450 u87 87),Z1896,Z1896⟩,⟨Z2806,Z6131,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3884,Z7118,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u44 Z2197 44),Z5630,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3093 u58 58),Z6403,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u42 Z466 42),Z4142,(R Z7257 u82 82),(R u42 Z466 42)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4991 u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2363,(R Z5757 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3263 127),Z6667,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,Z7582,(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5118 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),Z5943,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,Z6825,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7012,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u72 72),Z7773,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,(R Z5472 u87 87),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6182 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z249,(R Z4002 u72 72),Z7142,Z249⟩,⟨(R Z1256 u26 26),(R Z4877 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2249 44),Z5671,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3152 127),Z6458,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4172,Z7321,(R u15 Z525 15)⟩,⟨Z1454,(R Z5011 u96 96),Z1454,Z1454⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5783 u120 120),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3317,Z6728,Z3317,Z3317⟩⟩,⟨⟨Z691,(R Z4536 u96 96),Z7610,Z691⟩,⟨(R Z1761 u102 102),(R Z5146 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z5994,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z6853,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7049 u82 82),(R u1 Z104 1)⟩,⟨(R Z939 u20 20),(R Z4756 u72 72),Z7849,(R Z939 u20 20)⟩,⟨(R u104 Z2061 104),(R (R Z5500 u87 87) u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 Z2992 122),(R Z6222 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4042 u72 72),(R Z7186 u82 82),(R u15 Z317 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z4906 u87 87),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2316,(R (R Z5708 u96 96) u102 102),Z2316,Z2316⟩,⟨(R Z3202 u58 58),Z6526,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4336 u87 87) u102 102),Z7358,(R u44 Z580 44)⟩,⟨Z1499,Z5030,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z5807 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z6752 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z712,Z4584,Z7650,Z712⟩,⟨Z1812,(R Z5164 u102 102),Z1812,Z1812⟩,⟨Z2700,Z6038,Z2700,Z2700⟩,⟨Z3598,Z6895,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z6960,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4674,Z7697,(R u79 Z742 79)⟩,⟨(R u104 Z1856 104),(R Z5431 u87 87),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2756,Z6095,Z2756,Z2756⟩⟩,⟨⟨(R Z166 u20 20),Z3866,Z7101,(R Z166 u20 20)⟩,⟨(R Z1045 u22 22),(R (R Z4829 u72 72) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5606 u96 96),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3057 127),Z6302,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R Z7239 u82 82),(R u65 Z434 65)⟩,⟨Z1383,(R Z4962 u87 87),Z1383,Z1383⟩,⟨Z2351,(R Z5741 u96 96),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6591,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4462,Z7441,Z618⟩,⟨Z1553,(R (R Z5091 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z5858,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z6807,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,Z6990,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4708,Z7739,(R u15 Z762 15)⟩,⟨Z1913,(R (R Z5454 u87 87) u96 96),Z1913,Z1913⟩,⟨(R u63 Z2815 63),Z6139,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z218,(R Z3915 u87 87),Z7124,Z218⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4860 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2231,(R Z5653 u96 96),Z2231,Z2231⟩,⟨(R u122 Z3110 122),Z6412,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z486,(R Z4148 u96 96),(R Z7268 u82 82),Z486⟩,⟨(R u90 Z1423 90),Z4997,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u42 Z2367 42),Z5762,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3267 63),Z6702,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,Z7588,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5127 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z5959,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,Z6830,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7025,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4740 u72 72) u96 96),Z7785,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1945 u40 40),(R (R Z5477 u87 87) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6191 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4012 u72 72),Z7149,(R Z270 u22 22)⟩,⟨Z1261,(R Z4882 u72 72),Z1261,Z1261⟩,⟨(R u44 (R u42 Z2253 42) 44),(R (R Z5677 u102 102) u120 120),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u127 Z3163 127),Z6471,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4180 u120 120),Z7332,(R u79 Z544 79)⟩,⟨Z1465,Z5016,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5787 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,Z6736,Z3321,Z3321⟩⟩,⟨⟨Z695,(R (R Z4544 u96 96) u120 120),Z7633,Z695⟩,⟨Z1770,Z5151,Z1770,Z1770⟩,⟨Z2658,Z6006,Z2658,Z2658⟩,⟨Z3557,Z6861,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3809,Z7057,(R u65 Z118 65)⟩,⟨(R u84 Z952 84),(R Z4764 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5505 u87 87),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6242,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4062 u87 87),(R Z7199 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1343,Z4911,Z1343,Z1343⟩,⟨Z2326,(R (R Z5714 u96 96) u120 120),Z2326,Z2326⟩,⟨(R u122 Z3210 122),Z6538,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4354 u87 87),Z7366,(R u44 Z584 44)⟩,⟨Z1510,Z5042,Z1510,Z1510⟩,⟨(R u49 Z2521 49),(R Z5812 u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,(R Z6756 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z717,(R Z4604 u102 102),Z7658,Z717⟩,⟨Z1817,(R Z5169 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6054,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3614,(R Z6905 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z6972,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4680,Z7708,(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),(R Z5437 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2775 u22 22),Z6110,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,Z7107,(R u84 Z177 84)⟩,⟨(R u86 Z1058 86),(R Z4839 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2143 42),(R Z5614 u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3068,Z6314,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u120 120),(R Z7245 u82 82),(R u65 Z446 65)⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨(R u42 Z2355 42),(R Z5748 u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3252 127),Z6618,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4472 u96 96),Z7450,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5096 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z5864,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,Z6814,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z6997,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4716,Z7746,(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6155,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3963 u120 120),Z7129,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R Z4865 u72 72) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2238 u108 108),(R Z5659 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3126 63),Z6419,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4154 u102 102),(R Z7280 u82 82),(R u90 Z497 90)⟩,⟨Z1430,(R Z5002 u96 96),Z1430,Z1430⟩,⟨Z2378,Z5775,Z2378,Z2378⟩,⟨(R u63 Z3271 63),Z6718,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R (R Z4518 u96 96) u102 102),Z7594,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z5970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z6836,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,(R Z7037 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4745 u72 72),Z7805,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2001 u40 40),(R Z5482 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6198 u82 82),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4020 u72 72),Z7161,(R u86 Z281 86)⟩,⟨(R u90 Z1267 90),(R Z4893 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z5684 u120 120),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3177,Z6486,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4188,Z7343,(R u79 Z555 79)⟩,⟨Z1479,Z5020,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩,⟨⟨Z703,(R Z4554 u102 102),Z7639,Z703⟩,⟨Z1789,Z5155,Z1789,Z1789⟩,⟨(R Z2672 u20 20),Z6018,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3578,Z6881,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7066,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5587 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,Z6254,Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4076,(R Z7219 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,Z4917,Z1350,Z1350⟩,⟨Z2330,(R (R Z5719 u96 96) u102 102),Z2330,Z2330⟩,⟨Z3217,Z6555,Z3217,Z3217⟩⟩,⟨⟨Z594,(R Z4361 u87 87),Z7375,Z594⟩,⟨(R (R Z1525 u22 22) u26 26),Z5046,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R Z5816 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6762 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z721,(R (R Z4612 u102 102) u120 120),Z7674,Z721⟩,⟨Z1822,Z5179,Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6066,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z6909 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,Z6978,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4688,Z7720,(R u79 Z751 79)⟩,⟨Z1887,(R (R Z5443 u87 87) u96 96),Z1887,Z1887⟩,⟨(R Z2779 u22 22),Z6123,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u84 Z187 84),Z3880,Z7112,(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5621 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u44 Z3081 44),Z6326,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4118,(R Z7251 u82 82),(R u65 Z452 65)⟩,⟨Z1401,Z4983,Z1401,Z1401⟩,⟨(R u42 Z2359 42),(R Z5752 u96 96),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3257 127),Z6659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z643,(R Z4480 u102 102),Z7568,Z643⟩,⟨Z1619,(R Z5101 u87 87),Z1619,Z1619⟩,⟨(R u113 Z2568 113),(R Z5872 u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,Z6819,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7005,(R u1 Z40 1)⟩,⟨(R u79 Z788 79),(R Z4724 u120 120),Z7763,(R u79 Z788 79)⟩,⟨Z1931,(R Z5467 u87 87),Z1931,Z1931⟩,⟨(R Z2880 u40 40),Z6163,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3978 u72 72),Z7135,(R u65 Z238 65)⟩,⟨Z1235,(R (R Z4872 u72 72) u102 102),Z1235,Z1235⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z5663 u102 102),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u63 Z3137 63),Z6450,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4160,(R Z7290 u82 82),Z512⟩,⟨(R u84 Z1440 84),(R Z5007 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5779,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z6722,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z683,(R Z4524 u96 96),Z7601,Z683⟩,⟨Z1735,(R Z5140 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2632 113),Z5987,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z6842,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7042 u82 82),(R u1 Z91 1)⟩,⟨Z917,(R Z4749 u72 72),Z7815,Z917⟩,⟨(R u104 Z2007 104),(R (R Z5496 u87 87) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R Z6210 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4032 u72 72),(R Z7177 u82 82),(R u15 Z302 15)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4899 u72 72),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u44 Z2262 44),Z5703,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3198 u58 58),Z6499,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z565,(R (R Z4327 u87 87) u96 96),Z7351,Z565⟩,⟨Z1494,(R Z5025 u102 102),Z1494,Z1494⟩,⟨(R u104 Z2495 104),(R Z5803 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,Z6746,Z3351,Z3351⟩⟩,⟨⟨Z707,Z4574,Z7644,Z707⟩,⟨Z1798,(R Z5160 u102 102),Z1798,Z1798⟩,⟨(R u84 Z2688 84),Z6030,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,Z6890,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3829,Z7073,Z146⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2109,Z5593,Z2109,Z2109⟩,⟨(R u63 Z3031 63),Z6263,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z406,(R Z4080 u96 96),(R Z7228 u82 82),Z406⟩,⟨Z1357,(R Z4953 u87 87),Z1357,Z1357⟩,⟨Z2342,(R (R Z5723 u96 96) u102 102),Z2342,Z2342⟩,⟨Z3227,Z6563,Z3227,Z3227⟩⟩,⟨⟨Z605,Z4422,Z7413,Z605⟩,⟨(R u90 Z1533 90),(R Z5051 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),Z5827,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z6771,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R Z4620 u102 102),Z7683,(R u15 Z728 15)⟩,⟨(R u44 Z1832 44),Z5185,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2738 113),Z6071,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z6915 u82 82),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6926,(R u1 Z5 1)⟩,⟨(R u15 Z738 15),Z4644,Z7693,(R u15 Z738 15)⟩,⟨Z1847,(R Z5190 u120 120),Z1847,Z1847⟩,⟨Z2750,Z6091,Z2750,Z2750⟩⟩,⟨⟨Z163,Z3860,Z7097,Z163⟩,⟨Z1038,(R Z4826 u72 72),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R Z5600 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),Z6282,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4088 u102 102),(R Z7235 u82 82),(R u1 Z423 1)⟩,⟨Z1377,(R Z4958 u87 87),Z1377,Z1377⟩,⟨Z2348,(R Z5731 u96 96),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6586,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4438,Z7431,(R Z615 u108 108)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5056,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2536 113),Z5834,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z6789,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z6984,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4700 u120 120),Z7733,(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5451 u87 87) u120 120),Z1897,Z1897⟩,⟨(R u63 Z2808 63),Z6134,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,Z7119,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2215,Z5648,Z2215,Z2215⟩,⟨(R u122 Z3099 122),Z6409,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u42 Z472 42),Z4144,(R Z7261 u82 82),(R u42 Z472 42)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4992,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2364,(R (R Z5758 u102 102) u120 120),Z2364,Z2364⟩,⟨Z3264,Z6690,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4502 u120 120),Z7584,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5119,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5954,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3498,Z6826,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,Z7013,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4736 u72 72) u87 87),Z7774,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,(R (R Z5473 u87 87) u102 102),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6183 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z251,(R (R Z4006 u72 72) u96 96),Z7143,Z251⟩,⟨(R Z1257 u26 26),(R Z4878 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2250 44),(R Z5672 u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3153 127),Z6462,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4174,Z7322,(R u15 Z531 15)⟩,⟨Z1455,(R Z5012 u102 102),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5784,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,Z6729,Z3318,Z3318⟩⟩,⟨⟨Z692,(R Z4538 u96 96),Z7620,Z692⟩,⟨(R Z1762 u106 106),(R Z5147 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z5995,Z2645,Z2645⟩,⟨Z3543,Z6854,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R Z7050 u82 82),(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R (R Z4757 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5501 u87 87),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6226 u82 82),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u72 72),(R Z7191 u82 82),(R u15 Z320 15)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z4908,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2318,(R Z5711 u96 96),Z2318,Z2318⟩,⟨(R Z3203 u58 58),Z6527,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4348 u87 87),Z7359,(R u44 Z581 44)⟩,⟨Z1500,(R Z5033 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z5809 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3370,(R Z6753 u82 82),Z3370,Z3370⟩⟩,⟨⟨Z714,Z4588,Z7654,Z714⟩,⟨Z1813,Z5166,Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6042,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3601,Z6898,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z6961,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4676,Z7701,(R u79 Z743 79)⟩,⟨(R u104 Z1857 104),(R (R Z5432 u87 87) u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,(R Z6102 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R Z167 u20 20),Z3868,Z7103,(R Z167 u20 20)⟩,⟨(R Z1046 u22 22),(R (R Z4835 u72 72) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5607 u96 96),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3061 127),Z6307,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R Z7240 u82 82),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z4963 u87 87) u120 120),Z1388,Z1388⟩,⟨Z2352,(R Z5742 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6594,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4464,Z7442,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5092 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z5859,Z2541,Z2541⟩,⟨Z3460,Z6808,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z6992,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4710 u120 120),Z7742,(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5455 u87 87) u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),Z6146,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3931 u96 96),Z7125,(R u65 Z221 65)⟩,⟨Z1141,(R Z4862 u72 72),Z1141,Z1141⟩,⟨Z2235,(R (R Z5654 u96 96) u102 102),Z2235,Z2235⟩,⟨(R Z3122 u108 108),Z6414,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z488 90),Z4150,(R Z7269 u82 82),(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),(R Z4999 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2368,Z5763,Z2368,Z2368⟩,⟨(R u63 Z3268 63),Z6713,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4514 u96 96),Z7589,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5962 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z6831,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7031,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4741 u72 72),Z7791,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1946 u40 40),(R (R (R Z5478 u87 87) u102 102) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6194 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4014 u72 72) u102 102),Z7150,(R Z271 u22 22)⟩,⟨(R u90 Z1262 90),(R Z4889 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5678 u102 102),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3164 127),Z6478,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4182,Z7333,(R u79 Z545 79)⟩,⟨Z1467,Z5017,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5788,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z6737,Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4546 u96 96),Z7634,Z696⟩,⟨Z1786,Z5152,Z1786,Z1786⟩,⟨Z2664,Z6007,Z2664,Z2664⟩,⟨Z3559,Z6870,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7058,(R u65 Z126 65)⟩,⟨(R u84 Z953 84),(R Z4766 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5506 u87 87) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6246,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z354,Z4070,(R Z7215 u82 82),Z354⟩,⟨Z1344,(R Z4912 u102 102),Z1344,Z1344⟩,⟨Z2327,(R Z5715 u96 96),Z2327,Z2327⟩,⟨(R u122 Z3214 122),Z6539,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4355 u87 87),Z7368,(R u44 Z585 44)⟩,⟨Z1516,Z5043,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z5813 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z6758 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z718,(R Z4606 u102 102),Z7663,Z718⟩,⟨Z1818,Z5170,Z1818,Z1818⟩,⟨(R u49 Z2718 49),Z6058,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,(R Z6906 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z6973,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4682 u120 120),Z7709,(R u79 Z748 79)⟩,⟨Z1871,(R Z5439 u87 87),Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z6117,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3877,Z7108,(R u84 Z181 84)⟩,⟨(R u86 Z1059 86),(R (R Z4840 u72 72) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2145 42),Z5615,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3071,Z6315,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u120 120),(R Z7246 u82 82),(R u65 Z447 65)⟩,⟨Z1393,(R Z4980 u96 96),Z1393,Z1393⟩,⟨Z2356,(R Z5749 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3253 127),Z6619,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4474,Z7483,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5098 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z5865,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z6815,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z6998,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4718,Z7755,(R u15 Z767 15)⟩,⟨Z1923,(R (R Z5462 u87 87) u96 96),Z1923,Z1923⟩,⟨(R (R Z2855 u87 87) u120 120),Z6158,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3971,Z7131,(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z4866 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z5660 u96 96) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),Z6426,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4155 u102 102),(R Z7281 u82 82),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5003 u96 96) u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2384,(R Z5776 u120 120),Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z6719,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z677,(R (R Z4519 u96 96) u102 102),Z7595,Z677⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z5978,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,Z6837,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7038 u82 82),Z88⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4746 u72 72),Z7806,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),(R Z5486 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6199 u82 82),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4026 u72 72),Z7167,(R u86 Z290 86)⟩,⟨(R u90 Z1268 90),(R Z4894 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5685,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3186,Z6494,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z556 79),(R Z4318 u87 87),Z7344,(R u79 Z556 79)⟩,⟨Z1490,(R Z5021 u102 102),Z1490,Z1490⟩,⟨Z2454,(R Z5794 u102 102),Z2454,Z2454⟩,⟨Z3328,Z6742,Z3328,Z3328⟩⟩,⟨⟨Z704,(R Z4556 u102 102),Z7640,Z704⟩,⟨Z1791,Z5156,Z1791,Z1791⟩,⟨(R Z2673 u20 20),Z6019,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3582,(R Z6884 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,Z7069,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4803 u72 72) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2086 42),Z5588,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3024 63),Z6255,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4077 u96 96),(R Z7221 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1351,(R Z4918 u120 120),Z1351,Z1351⟩,⟨Z2338,(R (R Z5720 u96 96) u102 102),Z2338,Z2338⟩,⟨(R u122 Z3220 122),Z6558,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z599,(R Z4362 u87 87),Z7392,Z599⟩,⟨(R (R Z1526 u22 22) u26 26),Z5047,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),Z5823,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z6767,Z3397,Z3397⟩⟩,⟨⟨Z722,(R Z4614 u102 102),Z7675,Z722⟩,⟨(R u44 Z1826 44),(R Z5180 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R Z6911 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z6979,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),Z4690,Z7721,(R u79 Z752 79)⟩,⟨Z1892,(R Z5444 u87 87),Z1892,Z1892⟩,⟨(R u86 Z2788 86),Z6126,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z189 u72 72),Z3881,Z7114,(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4849 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2154 42),(R Z5623 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u44 Z3088 44),Z6335,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z455,Z4120,(R Z7253 u82 82),Z455⟩,⟨Z1404,Z4987,Z1404,Z1404⟩,⟨(R u42 Z2360 42),(R Z5753 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3259 127),Z6662,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4482,Z7575,(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),Z5115,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5883,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3491,Z6820,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7006,(R u1 Z41 1)⟩,⟨(R u79 Z791 79),(R Z4726 u120 120),Z7764,(R u79 Z791 79)⟩,⟨Z1932,(R Z5469 u87 87),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R Z6170 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3980 u72 72),Z7137,(R u65 Z239 65)⟩,⟨Z1247,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1247,Z1247⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5666,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u63 Z3139 63),Z6453,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4166,Z7296,(R u15 Z518 15)⟩,⟨Z1447,(R Z5008 u96 96),Z1447,Z1447⟩,⟨(R Z2397 u106 106),(R Z5780 u120 120),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),Z6723,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z688,(R Z4530 u96 96),Z7603,Z688⟩,⟨Z1754,(R Z5142 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2633 113),Z5989,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z6844,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7043 u82 82),(R u1 Z92 1)⟩,⟨Z934,(R Z4750 u72 72),Z7837,Z934⟩,⟨(R u104 Z2009 104),(R Z5497 u87 87),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6211 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4034 u72 72),(R Z7178 u82 82),(R u15 Z305 15)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4900 u72 72),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 Z2267 44),Z5704,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R Z3199 u58 58),Z6502,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z573,(R (R Z4328 u87 87) u96 96),Z7353,Z573⟩,⟨Z1495,(R (R Z5026 u102 102) u120 120),Z1495,Z1495⟩,⟨(R Z2503 u108 108),(R (R Z5804 u102 102) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,(R Z6748 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z708,Z4576,Z7646,Z708⟩,⟨Z1799,(R Z5161 u102 102),Z1799,Z1799⟩,⟨(R u84 Z2689 84),Z6031,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3594,Z6891,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z152,Z3830,Z7074,Z152⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2121,Z5596,Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z6270,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4084,(R Z7229 u82 82),(R u1 Z408 1)⟩,⟨Z1361,(R Z4954 u87 87),Z1361,Z1361⟩,⟨Z2343,(R (R Z5724 u96 96) u102 102),Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z6570,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z608,(R Z4426 u96 96),Z7423,Z608⟩,⟨(R u86 Z1534 86),Z5052,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2532 113),Z5828,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z6777,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z4628,Z7685,(R u15 Z730 15)⟩,⟨(R u44 Z1833 44),Z5186,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2739 113),Z6078,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z6921,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z6930,(R u1 Z6 1)⟩,⟨(R u15 Z739 15),Z4646,Z7694,(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),(R Z5191 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6093,Z2753,Z2753⟩⟩,⟨⟨(R Z164 u20 20),Z3861,Z7098,(R Z164 u20 20)⟩,⟨Z1043,(R (R Z4827 u72 72) u96 96),Z1043,Z1043⟩,⟨(R Z2134 u106 106),(R Z5604 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),Z6286,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4092,(R Z7236 u82 82),(R u1 Z426 1)⟩,⟨Z1381,(R Z4960 u87 87),Z1381,Z1381⟩,⟨(R u42 Z2349 42),(R Z5738 u96 96),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3241 63),Z6587,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4454,Z7432,(R Z616 u108 108)⟩,⟨(R u90 Z1545 90),(R Z5089 u87 87),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2537 113),Z5853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z6790,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z6986,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4704,Z7737,(R u15 Z760 15)⟩,⟨Z1911,(R Z5452 u87 87),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6135,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3886,Z7120,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2229,(R Z5650 u120 120),Z2229,Z2229⟩,⟨(R u122 Z3101 122),Z6410,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4146 u96 96),(R Z7262 u82 82),(R u42 Z477 42)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4993 u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u42 Z2365 42),(R Z5759 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3265 63),Z6691,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4506,Z7585,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5124 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z5955,Z2594,Z2594⟩,⟨Z3500,Z6827,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,Z7014,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4738 u72 72),Z7783,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R (R Z5475 u87 87) u102 102),Z1943,Z1943⟩,⟨Z2912,(R Z6186 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z258,(R (R Z4008 u72 72) u96 96),Z7146,Z258⟩,⟨(R Z1259 u26 26),(R Z4879 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2251 44),(R Z5674 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3154 127),Z6463,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4176,Z7324,(R u79 Z539 79)⟩,⟨Z1456,Z5013,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5785,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,(R Z6731 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z693,(R Z4540 u96 96),Z7627,Z693⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5148 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,Z5998,Z2647,Z2647⟩,⟨Z3553,Z6859,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7051 u82 82),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),(R Z4758 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5503 u87 87) u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6227 u82 82),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4046 u72 72),(R Z7192 u82 82),(R u79 Z341 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4909,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2319,(R Z5712 u96 96),Z2319,Z2319⟩,⟨(R u122 Z3208 122),Z6534,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z582,(R Z4350 u87 87),Z7360,Z582⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z5810 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z6754 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z715,(R Z4592 u102 102),Z7656,Z715⟩,⟨Z1814,Z5167,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6043,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,Z6899,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6969,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4678,Z7702,(R u79 Z744 79)⟩,⟨Z1860,(R Z5433 u87 87),Z1860,Z1860⟩,⟨Z2765,(R Z6103 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R u84 Z175 84),Z3873,Z7104,(R u84 Z175 84)⟩,⟨(R Z1048 u22 22),(R Z4836 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5608 u102 102),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3062 127),Z6310,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4106,(R Z7242 u82 82),(R u65 Z440 65)⟩,⟨Z1389,(R Z4964 u87 87),Z1389,Z1389⟩,⟨(R u42 Z2353 42),(R Z5745 u96 96),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3249 127),Z6607,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4466,Z7444,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5093 u87 87) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5860 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,Z6810,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z6993,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4712 u120 120),Z7744,(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),(R (R Z5458 u87 87) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),Z6147,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3939 u102 102),Z7126,(R u65 Z225 65)⟩,⟨Z1142,(R Z4863 u72 72),Z1142,Z1142⟩,⟨(R Z2236 u108 108),(R Z5655 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z6415,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),Z4152,(R Z7270 u82 82),(R u90 Z491 90)⟩,⟨(R u84 Z1428 84),Z5000,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2372,Z5764,Z2372,Z2372⟩,⟨(R u63 Z3269 63),(R Z6714 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z4516 u96 96),Z7591,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5963 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z6833,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7032,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4742 u72 72) u102 102),Z7792,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1950 u40 40),(R (R Z5479 u87 87) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6195 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4016 u72 72) u102 102),Z7159,(R Z272 u22 22)⟩,⟨(R u90 Z1264 90),(R Z4890 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z5679 u102 102),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3165 127),Z6479,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4184,Z7334,(R u79 Z550 79)⟩,⟨Z1470,(R Z5018 u120 120),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6738,Z3325,Z3325⟩⟩,⟨⟨Z697,(R Z4550 u96 96),Z7635,Z697⟩,⟨Z1787,Z5153,Z1787,Z1787⟩,⟨(R Z2670 u20 20),Z6014,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3561,Z6872,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7059,(R u65 Z127 65)⟩,⟨(R Z969 u87 87),(R Z4767 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5507 u87 87) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6250,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z364,Z4072,(R Z7216 u82 82),Z364⟩,⟨Z1345,Z4913,Z1345,Z1345⟩,⟨Z2328,(R Z5716 u96 96),Z2328,Z2328⟩,⟨(R u122 Z3215 122),Z6546,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z586,(R Z4356 u87 87),Z7371,Z586⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5044 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z5814 u102 102) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R Z6760 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z719,(R Z4608 u102 102),Z7664,Z719⟩,⟨(R u44 Z1820 44),Z5171,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2719 49),Z6062,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z6907 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z6974,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4684 u120 120),Z7710,(R u79 Z749 79)⟩,⟨Z1873,(R (R Z5440 u87 87) u120 120),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z6118,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z182,Z3878,Z7109,Z182⟩,⟨(R Z1075 u87 87),(R Z4844 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5616,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u44 Z3079 44),Z6318,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4114,(R Z7248 u82 82),(R u65 Z449 65)⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨Z2357,(R (R Z5750 u96 96) u120 120),Z2357,Z2357⟩,⟨(R u127 Z3254 127),Z6622,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4476,Z7486,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5099 u87 87) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z5869 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z6816,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3730,Z6999,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4720,Z7756,(R u15 Z768 15)⟩,⟨Z1929,(R (R Z5463 u87 87) u96 96),Z1929,Z1929⟩,⟨Z2860,Z6159,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),(R Z3974 u72 72),Z7133,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4867 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5661 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6438,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4156 u102 102),(R Z7287 u82 82),(R u90 Z502 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5004 u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2390,Z5777,Z2390,Z2390⟩,⟨(R u63 Z3273 63),Z6720,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z679,(R (R Z4520 u96 96) u102 102),Z7597,Z679⟩,⟨(R u42 Z1723 42),(R Z5138 u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2622 113),Z5982,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z6839,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7040 u82 82),(R u1 Z89 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4747 u72 72),Z7812,(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2004 104),(R Z5487 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6202 u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4028 u72 72),Z7170,(R (R Z295 u72 72) u102 102)⟩,⟨Z1287,(R Z4897 u72 72),Z1287,Z1287⟩,⟨(R u44 Z2259 44),(R Z5695 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3192,Z6495,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z557 79),(R Z4322 u87 87),Z7347,(R u79 Z557 79)⟩,⟨Z1491,(R Z5023 u102 102),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z5795 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3335,Z6744,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4568,Z7641,Z705⟩,⟨Z1796,(R Z5157 u102 102),Z1796,Z1796⟩,⟨(R u84 Z2682 84),Z6022,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3585,Z6885,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3827,Z7071,Z139⟩,⟨(R u84 Z1006 84),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u42 Z2089 42),(R Z5589 u102 102),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3025 63),Z6258,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4078 u96 96),(R Z7223 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨Z2339,(R (R Z5721 u96 96) u102 102),Z2339,Z2339⟩,⟨(R u122 Z3221 122),Z6559,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z602,(R Z4363 u87 87),Z7395,Z602⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5048 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2529 113),Z5824,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z6769,Z3399,Z3399⟩⟩,⟨⟨Z723,(R Z4616 u102 102),Z7676,Z723⟩,⟨(R u44 Z1827 44),Z5181,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2732 113),Z6069,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z6913 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z6980,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4692,Z7727,(R u79 Z754 79)⟩,⟨Z1893,(R (R Z5445 u87 87) u102 102),Z1893,Z1893⟩,⟨(R u86 Z2797 86),Z6127,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z194,Z3882,Z7115,Z194⟩,⟨(R u86 Z1110 86),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2189,(R Z5624 u102 102),Z2189,Z2189⟩,⟨Z3089,Z6338,Z3089,Z3089⟩⟩,⟨⟨Z459,(R Z4130 u87 87),(R Z7254 u82 82),Z459⟩,⟨Z1413,(R Z4988 u120 120),Z1413,Z1413⟩,⟨(R u42 Z2361 42),(R Z5755 u102 102),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3260 127),Z6663,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,Z7576,(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R Z5116 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),Z5891,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,Z6821,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7007,(R u1 Z42 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4730,Z7766,(R (R Z810 u72 72) u96 96)⟩,⟨Z1933,(R (R Z5470 u87 87) u120 120),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6174 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R (R Z3990 u72 72) u87 87),Z7139,Z244⟩,⟨Z1248,(R (R Z4874 u72 72) u102 102),Z1248,Z1248⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5669 u120 120),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3140 63),Z6454,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,Z7297,(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5009 u96 96) u120 120),Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z5781,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3296 127),Z6725,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,(R Z4532 u96 96),Z7606,Z689⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5144 u96 96),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z5990,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z6845,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7045 u82 82),(R u1 Z100 1)⟩,⟨Z935,(R (R Z4753 u72 72) u87 87),Z7838,Z935⟩,⟨(R u104 Z2010 104),(R Z5498 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z6218 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4036 u72 72),(R Z7180 u82 82),(R u15 Z308 15)⟩,⟨(R u90 Z1326 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2295,(R Z5706 u120 120),Z2295,Z2295⟩,⟨(R Z3200 u58 58),Z6503,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z577,(R Z4330 u87 87),Z7354,Z577⟩,⟨Z1496,(R Z5027 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z5805 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R Z6749 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z709,(R Z4578 u120 120),Z7648,Z709⟩,⟨Z1808,(R (R Z5162 u102 102) u120 120),Z1808,Z1808⟩,⟨(R u84 Z2693 84),(R Z6034 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3595,Z6892,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z154,Z3831,Z7079,Z154⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2122,Z5597,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6271,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4085 u102 102),(R Z7230 u82 82),(R u1 Z411 1)⟩,⟨Z1363,(R (R Z4955 u87 87) u96 96),Z1363,Z1363⟩,⟨Z2344,(R Z5726 u96 96),Z2344,Z2344⟩,⟨(R u63 Z3234 63),Z6571,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z612,(R Z4428 u96 96),Z7424,Z612⟩,⟨(R u86 Z1535 86),Z5053,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),(R Z5829 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,Z6781,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),Z4632,Z7688,(R u15 Z731 15)⟩,⟨Z1834,(R Z5187 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6079,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z6922,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37355 ok37355)
