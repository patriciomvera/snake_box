import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s36441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 114362497499206) (lf 57349)) (node (lf 1269903) (lf 6862963493724590800912) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 927840484519837748) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 6124949611188743929864) (lf 7181262891) (lf 7181262891))) (node (node (lf 1122439) (lf 3408225) (lf 9003056044246666379320) (lf 1122439)) (node (lf 12416524425) (lf 6641602571436743295004) (lf 12416524425) (lf 12416524425)) (node (lf 12322920481182758551566) (lf 981897974504915022) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192074449) (lf 7231790286609372577804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842263877932630150) (lf 1135014318145765392) (lf 8117513262709334491216) (lf 7600842263877932630150)) (node (lf 837769598330101906) (lf 7600842277067709333544) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12765696388745191374922) (lf 990896931314827284) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 113643749955258445950943288) (lf 8707908114877520871436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 107214866481210) (lf 12282159239) (lf 12282159239)) (node (lf 101717040857256) (lf 819749698234925100) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925315) (lf 1004417078058942514) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 129753513033766) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3522875) (lf 120960372670546) (lf 1204363)) (node (lf 10805813393) (lf 810727102059282448) (lf 10805813393) (lf 10805813393)) (node (lf 15638077637) (lf 981883682867068980) (lf 15638077637) (lf 15638077637)) (node (lf 8389533805) (lf 91268592222216) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3342697) (lf 990906273405468732) (lf 9597722763)) (node (lf 837765199746654346) (lf 9297942725255005323292) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965263) (lf 122606687084582) (lf 7583965263) (lf 7583965263)) (node (lf 8255332435) (lf 9395732492) (lf 8255332435) (lf 8255332435))) (node (node (lf 936828446616682632) (lf 107212853674012) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622771) (lf 819747499211669544) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 114359142055956) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 138546787123235) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 1080958476085788716) (lf 35738222026805) (lf 35738222026805)) (node (lf 1941733) (lf 107764957872188) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 134151828045866) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1062947375842558002) (lf 1155205)) (node (lf 125356406538372) (lf 927820693310537744) (lf 125356406538372) (lf 125356406538372)) (node (lf 981897982089117834) (lf 1135007169977679926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135037413930598572) (lf 115457848393736) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946296333) (lf 3449251) (lf 8117477227315245695044) (lf 1946296333)) (node (lf 129753983303820) (lf 837755300651417628) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026216531) (lf 1062972116733624328) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415253) (lf 8560117989505461846028) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 107213927137324) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9298086847040151207976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 11945893938) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 909808493555843092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 131954482479190) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 819750793988456494) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 1004423676336767044) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 115460666966066) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 936849882932019256) (lf 13355835527)) (node (lf 819750800968704134) (lf 1134986279256768528) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436383245) (lf 113257751363648) (lf 5436383245) (lf 5436383245)) (node (lf 16040911055) (lf 1062924286098374664) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523460) (lf 107212852977692) (lf 9003056050843736145988) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 6420241649148895789096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1099000914021089292) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 9002893890470824935436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312403) (lf 107214463828020) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 783720901215895596) (lf 35737953558581) (lf 35737953558581)) (node (lf 193522637176864) (lf 14966997074) (lf 193522637176864) (lf 193522637176864)) (node (lf 1007727) (lf 9002956945263654748180) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084556) (lf 702640714760290320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 1080959575597432878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 1098989372571549770) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 13288128572) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548869) (lf 3227955) (lf 134153707094086) (lf 548869)) (node (lf 1564823) (lf 8855211853688846254096) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 1080962874132135988) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 7231754255613330292744) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 3514795) (lf 945863679390810172) (lf 11342520453)) (node (lf 1400875) (lf 7600833263271384809500) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1080977168320561230) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419314385) (lf 8707529812508821061644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10035172900632860393480) (lf 878297595318222876) (lf 8707908152260916215888) (lf 10035172900632860393480)) (node (lf 1089973376620322962) (lf 9297942731852075089960) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733439179) (lf 1099000914557960212) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 93468420816916) (lf 8389615731) (lf 8389615731))) (node (node (lf 1515671) (lf 981891933633462330) (lf 1515671) (lf 1515671)) (node (lf 33539064422427) (lf 8855274919476792344620) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315726437) (lf 1062972119552196658) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 7674737338654227218470) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3309885) (lf 127558113624156) (lf 1089541)) (node (lf 417827) (lf 810727105817378832) (lf 417827) (lf 417827)) (node (lf 1712265) (lf 1135006070466347060) (lf 1712265) (lf 1712265)) (node (lf 110016824881924623630630956) (lf 93467615510536) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 3375473) (lf 1062970465587003452) (lf 11476787339)) (node (lf 1053944579064422538) (lf 810733700471226396) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 663569) (lf 1004384089891045384) (lf 663569) (lf 663569)) (node (lf 16846332147) (lf 114358605185036) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 878304193193394216) (lf 1204243) (lf 1204243)) (node (lf 16443154611) (lf 837761897721184296) (lf 16443154611) (lf 16443154611)) (node (lf 8389369947) (lf 860285396771553322) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 129752305074196) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 8855419034664868462636) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 122609103093820) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 8117450191423830261802) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1613957) (lf 3211591) (lf 8560172053591711318066) (lf 1613957)) (node (lf 56628540203047) (lf 1080943082922835984) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 102260219052090) (lf 5436432453) (lf 5436432453)) (node (lf 7584211047) (lf 134149546344456) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 3219847) (lf 8117504248913009967172) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 85767678853148) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 14966423564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306045013) (lf 909804095509331980) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161436819) (lf 810743593928343587) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1134999473396285480) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 14966784056) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719085) (lf 1062930883168141332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 9297978763947629002798) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 134152364916786) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7453367412465659838520) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 1134986279257047056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315628101) (lf 131948912214080) (lf 7315628101) (lf 7315628101)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 8117504252211544850506) (lf 3154255887)) (node (lf 63225878470707) (lf 774711499179786280) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 14966489108) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8707773006888699510796) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 981891933230809140) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023607) (lf 810742495222071340) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 15571083368) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 93469628776486) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 6641584550441164013584) (lf 270351) (lf 270351)) (node (lf 581699) (lf 6863008549512073887796) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 1098992671106433104) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 14764703804) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 127556905664586) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 6862972500923845558288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630405) (lf 8855364995867386429492) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 8707493781512778776584) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187977) (lf 3228003) (lf 1098986069003108412) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 774704905868115996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 1135026961187029076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837136) (lf 8117315066942334484492) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10035389081661512728584) (lf 85766202220572) (lf 9003002015344788996178) (lf 10035389081661512728584)) (node (lf 64325255864371) (lf 810740297540993064) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 7748398204264028389396) (lf 8255332411) (lf 8255332411))) (node (node (lf 1515669) (lf 113262784528448) (lf 1515669) (lf 1515669)) (node (lf 94905178124558541550600218) (lf 94563771875372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 122607895019576) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 11408998442) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 134155988795496) (lf 1409392645)) (node (lf 12148088965) (lf 819734302656217104) (lf 12148088965) (lf 12148088965)) (node (lf 6107553867) (lf 9297996782744185028662) (lf 6107553867) (lf 6107553867)) (node (lf 139104396091621) (lf 9002776794681489833992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3539313) (lf 7453376426261984362564) (lf 13624500363)) (node (lf 59926403964941) (lf 6863008536317934354460) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448465) (lf 860285394489851912) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 92364614205475) (lf 5570207763) (lf 5570207763)) (node (lf 16443154581) (lf 92364748619816) (lf 16443154581) (lf 16443154581)) (node (lf 8389369947) (lf 1004410480452206634) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 7231925398996240449556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 113262784872526) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 6715425586424339398702) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 129757338239036) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 7748569353144496685098) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 8117504239017405317170) (lf 2617319431)) (node (lf 96218610196615) (lf 8855364976076177129488) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738821) (lf 1135009369000771642) (lf 6241738821) (lf 6241738821)) (node (lf 7449927759) (lf 7748434226463977652232) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743109) (lf 3506557) (lf 8117513256112264724548) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 981870486714220572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133055068520594) (lf 1004410478438940684) (lf 133055068520594) (lf 133055068520594)) (node (lf 112434676557187077582389332) (lf 1044912086343712780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509573) (lf 107214061338670) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669479) (lf 1080956277599633448) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 14966882372) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131228) (lf 8117450179329202356244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 6198808649475800924176) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 837765196256067630) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1062958376529264710) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 111063023042616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188959098322862084) (lf 3424599) (lf 9002902921859335503928) (lf 1188959098322862084)) (node (lf 57727112241161) (lf 6715371533333206204444) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802479684) (lf 8053768256) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 62129722695761) (lf 8117513223126915891208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 8560235117180634153034) (lf 9731956871)) (node (lf 100617462112403) (lf 8043555127638289121320) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 882810540257738772) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 8043591158634331406380) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 16376389748) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 11140562982) (lf 2056439) (lf 2056439))) (node (node (lf 516111) (lf 7600815242275805528080) (lf 516111) (lf 516111)) (node (lf 1630403) (lf 8855256909476329340980) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 1098993770618060882) (lf 15638241449) (lf 15638241449)) (node (lf 3195179) (lf 108864805060676) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 120960238452816) (lf 1597573)) (node (lf 4362346513) (lf 783705508053106704) (lf 4362346513) (lf 4362346513)) (node (lf 1908935) (lf 1080962874132299828) (lf 1908935) (lf 1908935)) (node (lf 7584194667) (lf 7748299118475156291592) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885787659) (lf 3178857) (lf 990902974870536252) (lf 2885787659)) (node (lf 102815948431499) (lf 7600842270470639566876) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 9298239996915272777818) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 8117333081340843999244) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 107212853379100) (lf 9003074085033454960744) (lf 114908697043081)) (node (lf 33538930286613) (lf 6863008542915004121128) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 1004411579695415334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 9932603412) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302433935496) (lf 131954482479168) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1126004372998078634) (lf 1135001672419377196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 1004413779926663224) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 115460130095146) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 9002839868166017318962) (lf 10000343173)) (node (lf 15369412781) (lf 837748701165731856) (lf 15369412781) (lf 15369412781)) (node (lf 58829979607051) (lf 1135007169977516086) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 107761266884616) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888523) (lf 3309941) (lf 8707755023276515573828) (lf 24740957888523)) (node (lf 11611234445) (lf 9297978754052024352796) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 122604673794056) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 7231952416195958210572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1134999473396121640) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 1044940128319766570) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 828743699323617300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025429) (lf 131954482479188) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 8855247898978539700270) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 11945869362) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 8707809056576439468082) (lf 10134560903)) (node (lf 127004935774343) (lf 1080943082922999824) (lf 127004935774343) (lf 127004935774343)) (node (lf 6241738765) (lf 9298239979323086733370) (lf 6241738765) (lf 6241738765)) (node (lf 16175194319) (lf 9002812823478508863496) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3408255) (lf 8560280149878373056580) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 1004418175020449804) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 7748515293456293724172) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156114) (lf 95665565057059) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 14966931530) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 8707773011286746021908) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572181645) (lf 6862891436130552741904) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 1080959575597252654) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 990902981514461258) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292932182020) (lf 3473755) (lf 8117504242315940200504) (lf 1188972292932182020)) (node (lf 15637749927) (lf 8855193845887406506012) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 131949449314368) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 8707908112678497615880) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 107212048089104) (lf 8707854105766852788298) (lf 13892706443)) (node (lf 102816619585683) (lf 6641611585233067819048) (lf 102816619585683) (lf 102816619585683)) (node (lf 1540295949585891350) (lf 909832138022010900) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528440295481) (lf 9002956940865608237068) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237139) (lf 107214598225974) (lf 1237139) (lf 1237139)) (node (lf 101717107974313) (lf 6863008545114027376684) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 114360350015526) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 9297915697060171284496) (lf 1319055) (lf 1319055)) (node (lf 6778691653) (lf 837768492375031860) (lf 6778691653) (lf 6778691653)) (node (lf 7449976939) (lf 1062977068226936936) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 120959433146436) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 115462009143366) (lf 90117)) (node (lf 1564827) (lf 774698305040252944) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 98961684168756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 76974940848136) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 3440993) (lf 9003074058645175894072) (lf 11342520455)) (node (lf 15637881001) (lf 6715389547731715719196) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 1080977167783460942) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419347177) (lf 7453151215494289850380) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 878294296783290396) (lf 9002956978249003581520) (lf 1187857)) (node (lf 1089973376620331187) (lf 783718699776720936) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12765561280206010400794) (lf 1004423673115541524) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872528070710259515448) (lf 9003056020057410568204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659209) (lf 927848738104918074) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 9297978762848117375020) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 945860937054306354) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 134151559610406) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597579) (lf 3178813) (lf 127557442535506) (lf 1597579)) (node (lf 1319057) (lf 810727103401459728) (lf 1319057) (lf 1319057)) (node (lf 1908933) (lf 9298140896832749518900) (lf 1908933) (lf 1908933)) (node (lf 68727060930605) (lf 747672308961034248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3178861) (lf 1098992666072973372) (lf 10403029131)) (node (lf 1053944579064430763) (lf 6715425576528734748700) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465169) (lf 122608834625599) (lf 5436465169) (lf 5436465169)) (node (lf 8255332403) (lf 107761535320076) (lf 8255332403) (lf 8255332403))) (node (node (lf 936836693155233932) (lf 1135014318951071772) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973740181) (lf 9297978760649094119464) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 1062972118746890278) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 115458653700116) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 138546787147840) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 94566053740588) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 122608700391484) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1098976173398392882) (lf 13221601413)) (node (lf 125356406571140) (lf 79170474868752) (lf 125356406571140) (lf 125356406571140)) (node (lf 1053955576127045770) (lf 1080963974181027894) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399366828) (lf 120955406614536) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020038157) (lf 3506553) (lf 8707773037675025088580) (lf 3020038157)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 1098983321566609416) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 8707691942095406694412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 981891932693938220) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 92364748783656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 12819251250) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 936830091722719252) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 138551552344150) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 819750795330633774) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 120958225186866) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 990893079265771576) (lf 11208417415)) (node (lf 1035927981531660455) (lf 9298140877041540218896) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315628113) (lf 1135020364117164096) (lf 7315628113) (lf 7315628113)) (node (lf 16040911023) (lf 7453367386077380771848) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 13086752803) (lf 9003074065242245660740) (lf 1171471)) (node (lf 1466419) (lf 6641602578033813061672) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 1004393986301149204) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754100) (lf 9002902897670079692812) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12147925139) (lf 927848737702264884) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 9297942734051098345516) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585337443753263136) (lf 14765514844) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 974959) (lf 8560280123490093989908) (lf 974959) (lf 974959))) (node (node (lf 990878240020267148) (lf 9297861653864642740240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705568800) (lf 1080959576134516782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044840) (lf 1099000918181838922) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 13556596796) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 114362765934666) (lf 155655)) (node (lf 1826967) (lf 774698308798349328) (lf 1826967) (lf 1826967)) (node (lf 15503777927) (lf 98964100087860) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 7453115184498247565320) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122437) (lf 3539297) (lf 990899676335603772) (lf 1122437)) (node (lf 32438747504683) (lf 774704903452196892) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 9298239990318203011150) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107210014928) (lf 9002677717688710758412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907356971112272592904) (lf 878300893853155356) (lf 9003074071839315427408) (lf 82209907356971112272592904)) (node (lf 1482805) (lf 6715425583125804515368) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 1004396186532397094) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 7231889370199221420052) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805747849) (lf 1080971125435793466) (lf 10805747849) (lf 10805747849)) (node (lf 67624059232299) (lf 837764096744439852) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852597349) (lf 1098983324385181746) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 8560280133385698639910) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3350935) (lf 129757136912476) (lf 872488965)) (node (lf 12148121769) (lf 9297969740255699828752) (lf 12148121769) (lf 12148121769)) (node (lf 1908873) (lf 837769590544482358) (lf 1908873) (lf 1908873)) (node (lf 139104396091627) (lf 7231889363602151653384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3457393) (lf 1098999263142838332) (lf 13624270987)) (node (lf 1417261) (lf 8855247889082935050268) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1004393985495842824) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 115458116829196) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 92363272028195) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 9297996775047603634216) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869853) (lf 105014769451050) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084797) (lf 134150351650836) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627475) (lf 113262784593998) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 1080958476622889004) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 122609640030268) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 8707746001783609655338) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8707746006181656166450) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 79172890787856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787979) (lf 981886979388473402) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 801715504489578504) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 3375485) (lf 8560226106682844512324) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 1080949679992602652) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361344659) (lf 1004400582834143244) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305913909) (lf 936825693676208140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 810743594935025710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1080956277062549544) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1564732) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 1098959680723976212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 131954482544752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 837765192497971246) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 12348522552) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3424597) (lf 7674728341350577111096) (lf 1122313)) (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 6241689613) (lf 8053751872) (lf 6241689613) (lf 6241689613)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 878294295977984016) (lf 8707800062571324244042) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 7600833269868454576168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 860285395295158292) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147479) (lf 9002920912068589207564) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 1080971125033140276) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136297) (lf 7600869300864496861228) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 15839256684) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 8560054953404329705510) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 6715371526736136437776) (lf 221207) (lf 221207)) (node (lf 614467) (lf 819754092523339828) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 1099000918584492112) (lf 15638257833) (lf 15638257833)) (node (lf 3309863) (lf 15570108476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 129755928952906) (lf 1106053)) (node (lf 2214830097) (lf 783705504295010320) (lf 2214830097) (lf 2214830097)) (node (lf 1712327) (lf 927840487338524724) (lf 1712327) (lf 1712327)) (node (lf 15772246187) (lf 9002641686692668473352) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 3260771) (lf 909835981346619452) (lf 11342585993)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 131949449314388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 8560036924712169029644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389081661512712200) (lf 85766403784732) (lf 9003056058540317540434) (lf 10035389081661512712200)) (node (lf 33538661834773) (lf 8855247895680004816936) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139035) (lf 1004403883113906214) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255266907) (lf 8117333085738890510356) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319049) (lf 13086916672) (lf 1319049) (lf 1319049)) (node (lf 102816351084699) (lf 981879282807078956) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 882810542673657912) (lf 7852564549) (lf 7852564549)) (node (lf 1056889) (lf 107763548586026) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 134156257230956) (lf 4630618117)) (node (lf 15369412777) (lf 819734302790434832) (lf 15369412777) (lf 15369412777)) (node (lf 7181295691) (lf 100061195796534) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823917) (lf 97865662087176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7674737355146901635140) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 819740898383806492) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595473) (lf 860288693024784392) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 134149814779916) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 981891932425502760) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 981877083783823400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869853) (lf 909832139498405930) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 7453286327881157722132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 6862999539014284247086) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927751) (lf 134153237332028) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8117504234619358806058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 8707800049377184710706) (lf 4764803079)) (node (lf 127005338443943) (lf 927820696129224720) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480645) (lf 102262635135034) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 8117369107938839773192) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 3539325) (lf 8560235113882099269700) (lf 95118293082253)) (node (lf 131403384971431) (lf 1080949679992766492) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 891817738975625228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1098955282677465100) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 107214061355054) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 9298239969427482083368) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 13289119814) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975724) (lf 8560172037099036901396) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521223348365) (lf 6346382602065745772560) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 9297996778346138517550) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 1062972120894373958) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 114361557975096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 7674755362948341383224) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 6862945485923151052828) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052440094292082700) (lf 138546787303488) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279995991999184976) (lf 9002956938666584981512) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 107212047908880) (lf 8707809069770579001418) (lf 11745239183)) (node (lf 133602945179827) (lf 8855211866882985787432) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 1004410478975811604) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 8707800028486463782924) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 107214598045750) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 8855247897879028072492) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 860288695843356722) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 107763280150566) (lf 2056431) (lf 2056431))) (node (node (lf 10551816850932691550222) (lf 756683907872915472) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663171) (lf 819754096281436212) (lf 1663171) (lf 1663171)) (node (lf 16175145129) (lf 1099000918718709842) (lf 16175145129) (lf 16175145129)) (node (lf 3244331) (lf 111063828348996) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 127557308317776) (lf 1138823)) (node (lf 270353) (lf 9297942718657935556624) (lf 270353) (lf 270353)) (node (lf 1630345) (lf 98964100251700) (lf 1630345) (lf 1630345)) (node (lf 62129722712109) (lf 8707529810309797806088) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033271307) (lf 3211625) (lf 1062960569982206012) (lf 5033271307)) (node (lf 129205167038635) (lf 783712102706954268) (lf 129205167038635) (lf 129205167038635)) (node (lf 663631) (lf 1135026961187274842) (lf 663631) (lf 663631)) (node (lf 7852679251) (lf 9002776796880513089548) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817677) (lf 107212853395484) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524332597) (lf 819747495453573160) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191345281055680184474) (lf 1004413778718703654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 107762072190996) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 8053588003) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 927836086876094508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908965) (lf 1004423675531460664) (lf 1908965) (lf 1908965)) (node (lf 1056833) (lf 120957688315946) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1122437) (lf 3178821) (lf 936846584397135922) (lf 1122437)) (node (lf 98967590600836) (lf 8855274904083629555728) (lf 98967590600836) (lf 98967590600836)) (node (lf 99740291233317385788735498) (lf 927841584434233398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 108860778528776) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946263563) (lf 3252619) (lf 9002902928456405270596) (lf 1946263563)) (node (lf 15906218155) (lf 837755296893321244) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 882810539452432392) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7453313345080875483148) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107213926957100) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 927833887852838952) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 1062972119015325738) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 7748461254658811691028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477269) (lf 13087211604) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 810743598491795502) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 909834881834975295) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 107764085456946) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 8707854092572713254962) (lf 11208302727)) (node (lf 100617059360903) (lf 79172890951696) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480589) (lf 1135009369001230394) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 9002839845076273135624) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 3441023) (lf 8707854102468317904964) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 1080949680529866780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 1004423672578670604) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576181) (lf 8117450174931155845132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 95665565229102) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 6862972516317008347180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 13960208464) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 8117504222524730900500) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 720662262378037388) (lf 702640711002193936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 70922862567481) (lf 95665565204526) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282196226605860044900) (lf 1004423676739420234) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 8707800052675719594040) (lf 9731907719)) (node (lf 101716168335497) (lf 756690507358601244) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 1135039055815114816) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188991568) (lf 9003074032256896827400) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 9003002010946742485066) (lf 11745222791)) (node (lf 133603213631667) (lf 6715398561528040243240) (lf 133603213631667) (lf 133603213631667)) (node (lf 1540295949585793046) (lf 1004413777510744084) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 70926621122665) (lf 8560280119092047478796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237127) (lf 981891933365026870) (lf 1237127) (lf 1237127)) (node (lf 12416639157) (lf 819749694476828716) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 891817741525762098) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 115459861659686) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 6420241635954756255760) (lf 1564833) (lf 1564833)) (node (lf 5704818693) (lf 8855274923874838855732) (lf 5704818693) (lf 5704818693)) (node (lf 8255283307) (lf 1099005865245966440) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 127556503011396) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 120959567364166) (lf 155653)) (node (lf 1826971) (lf 7600833256674315042832) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 98961818386484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 6567671468958578475016) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907717) (lf 3473761) (lf 909834881834975292) (lf 9731907717)) (node (lf 15637749897) (lf 6862963500321660567580) (lf 15637749897) (lf 15637749897)) (node (lf 114912858300615) (lf 113257751412814) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 7674512144379207122956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898505) (lf 774704900767768604) (lf 8707854109065387671632) (lf 44531361898505)) (node (lf 1089971177462849682) (lf 8855220874082240544808) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12765696388745191374874) (lf 1062972117538930708) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872528070710259417144) (lf 9003074034455920082956) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237141) (lf 107214866645050) (lf 1237141) (lf 1237141)) (node (lf 33539064487979) (lf 837764092986343468) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 1004423675128807474) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445859000902036996286) (lf 1044926379994873894) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597587) (lf 3244349) (lf 129756465823826) (lf 1597587)) (node (lf 319523) (lf 810727103535677456) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 1080962874669400116) (lf 1613961) (lf 1613961)) (node (lf 7584194605) (lf 8117315064743311228936) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3244397) (lf 990907372917112892) (lf 11476770955)) (node (lf 1053937981860438154) (lf 6862999529118679597084) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843434513) (lf 1004379691844468744) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 108861046964236) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233928) (lf 878300894658461736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702591025331) (lf 837761893963087912) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241869909) (lf 1099000915765919782) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 120956211920916) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 138551552344128) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 1135001672419541036) (lf 35738222026781) (lf 35738222026781)) (node (lf 2007269) (lf 108864469516348) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 7453367404769078444074) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3342661) (lf 7674728338052042227762) (lf 1220741)) (node (lf 1368103) (lf 79170609086480) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1135007169977974838) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 3020005381) (lf 3539321) (lf 9002920942854914785348) (lf 3020005381)) (node (lf 25841409253391) (lf 927827290380304412) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 1099000913752653832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 9002839847275296391180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 1080971124496269356) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1080956277062533160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 14966734898) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 990873288056471572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 1080983770423492698) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 8855256906177794457646) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 1062972120760156228) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 127555295051826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 1062950674377441336) (lf 13355901063)) (node (lf 1035923583082487942) (lf 1080943083460100112) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241787917) (lf 5772050496) (lf 6241787917) (lf 6241787917)) (node (lf 16040714415) (lf 7748515291257270468616) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 13086916643) (lf 8117477228414757322822) (lf 1140973579)) (node (lf 32439284441139) (lf 6715389554328785485864) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 860280997248581652) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706416615604) (lf 7674755338759085572108) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626131) (lf 107214463991860) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 6715425585324827770924) (lf 66524279136309) (lf 66524279136309)) (node (lf 193522637078560) (lf 14967079004) (lf 193522637078560) (lf 193522637078560)) (node (lf 14093889000144529899582) (lf 9003001981259928535060) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 990879889489035404) (lf 6346436645261274316816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 9298239972726016966702) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 1004418179583852624) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 13959299132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 115462277578826) (lf 155659)) (node (lf 1564815) (lf 9297933711458680799248) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 1135006070465888308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 8117197971152999383048) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3162467) (lf 1044942872669356092) (lf 11342520453)) (node (lf 90068884532267570048622626) (lf 774704903586414620) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 1135020364117508174) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 91268860657676) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389073414974177288) (lf 878301993364799516) (lf 8560280157574954451026) (lf 10035389073414974177288)) (node (lf 33538930286643) (lf 6862999535715749363752) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 12819152934) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 7453250299084138692628) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319061) (lf 107214866939962) (lf 1319061) (lf 1319061)) (node (lf 32439015923739) (lf 9297996777246626889772) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 1099000916571226162) (lf 7047258181) (lf 7047258181)) (node (lf 1056893) (lf 8707908129171172032550) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 134155183489116) (lf 1409359877)) (node (lf 11611218053) (lf 6863008529720864587792) (lf 11611218053) (lf 11611218053)) (node (lf 1044949476048404616) (lf 8855274924974350483510) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057873069) (lf 8560054936911655288840) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3482023) (lf 1099005860212703292) (lf 11476885643)) (node (lf 33538124898317) (lf 810733702887145500) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965201) (lf 12818907144) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 120955675049996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 92363473551400) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 927833887450071080) (lf 12416622741) (lf 12416622741)) (node (lf 6241869909) (lf 122606955495466) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 6789203541226405904404) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 120959097602108) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 8117477213021594533930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 7674755359649806499890) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 1134986279256588304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529803) (lf 1080966172667019322) (lf 7315529803) (lf 7315529803)) (node (lf 7584210991) (lf 7231925392399170682888) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 3391869) (lf 8707800059272789360708) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 85769960554524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133055538421954) (lf 1004403881369075724) (lf 133055538421954) (lf 133055538421954)) (node (lf 68727329300565) (lf 945832893065166860) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1220629) (lf 107214061174830) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 8855419032465845207080) (lf 135802102669491) (lf 135802102669491)) (node (lf 16913244378) (lf 1826876) (lf 16913244378) (lf 16913244378)) (node (lf 141304224653533) (lf 7453367392674450538516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 1135039060579942512) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 837765193840148526) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 990900782491205702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195157) (lf 107764488110136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293831) (lf 3359063) (lf 8117450199120411656248) (lf 22541129293831)) (node (lf 31338833174537) (lf 6420223628153316507676) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315431437) (lf 138546787287104) (lf 7315431437) (lf 7315431437)) (node (lf 62129856946257) (lf 8117477194329896861704) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301985295) (lf 878296495001272336) (lf 9002947967751213940810) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 774711500521963560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 105013293056020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 7748569336651822268428) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 107214464286772) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 810742496564248620) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 15839518828) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 97867675353126) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 6862945479326081286160) (lf 221199) (lf 221199)) (node (lf 680003) (lf 7600878312461798129716) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 1004423677276291154) (lf 16175145189) (lf 16175145189)) (node (lf 3326247) (lf 15838576700) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 134153975529546) (lf 1138821)) (node (lf 4362346525) (lf 783705505637187600) (lf 4362346525) (lf 4362346525)) (node (lf 15638077639) (lf 9298086853637220974644) (lf 15638077639) (lf 15638077639)) (node (lf 9224444023324234301610) (lf 81372987424776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1384585) (lf 3309923) (lf 936859778536783932) (lf 1384585)) (node (lf 96218878664843) (lf 6641611578635998052380) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 1135039055815114836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011597586640) (lf 93467883945996) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 79724190736521) (lf 107212853215260) (lf 9003056064037875679324) (lf 79724190736521)) (node (lf 64325524299827) (lf 810740299956912168) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 122606687060006) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 97866467393556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1515681) (lf 13086933056) (lf 1515681) (lf 1515681)) (node (lf 138001260109979) (lf 1080958476085624876) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 1004410481391730744) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 111062083518506) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 828760191998033970) (lf 4630683653)) (node (lf 15369314437) (lf 819734305072136208) (lf 15369314437) (lf 15369314437)) (node (lf 6107521035) (lf 1080963973643763766) (lf 6107521035) (lf 6107521035)) (node (lf 139104396091565) (lf 101164197019656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3195253) (lf 7748524331441874059332) (lf 1155085)) (node (lf 1351139264859291660) (lf 819740899725983772) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16174948497) (lf 1004403881100640264) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 8117369110137863028748) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 107213658980392) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1080956277062369320) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 945860936517435434) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 7674647256766074994708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 13086933076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 810743594733699118) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986798663) (lf 134155384815676) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 9003074050948594499626) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 9002947954557074407474) (lf 4765048839)) (node (lf 100616656707719) (lf 9298086833846011674640) (lf 100616656707719) (lf 100616656707719)) (node (lf 5033730061) (lf 1135009369000935482) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 8560090965708674318344) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3359103) (lf 8707809066472044118084) (lf 95118293049477)) (node (lf 131403384971407) (lf 85769960718364) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970752647314) (lf 1004413776973873164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 7453367388276404027404) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836931262867980292) (lf 981891932828155950) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 1134999473396580392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 14966898758) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975708) (lf 8707745989688981749780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 6420169578360718196752) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 95663149285422) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 1098987173548294214) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391773) (lf 115461069619256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292462395396) (lf 3359067) (lf 8117477220718175928376) (lf 1188972292462395396)) (node (lf 12416524455) (lf 756690503600504860) (lf 12416524455) (lf 12416524455)) (node (lf 12249124504285802479628) (lf 119854821228608) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577312605488510992464) (lf 8560280116893024223240) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 9002956974950468698186) (lf 13892722831)) (node (lf 102816485367955) (lf 774711502937882664) (lf 102816485367955) (lf 102816485367955)) (node (lf 1540295949585891398) (lf 891817739512496148) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16577781943) (lf 9002947933666353479692) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 927848737836482614) (lf 5838659603) (lf 5838659603)) (node (lf 11511308765289750364200) (lf 810742498980167724) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990885) (lf 122607492366386) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 108862791794726) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 8855193839290336739344) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 9297978767246163886132) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1062970471157170268) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260715) (lf 114362363281476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 129756331606096) (lf 1204359)) (node (lf 532513) (lf 6715425569931664982032) (lf 532513) (lf 532513)) (node (lf 15637995657) (lf 1135006070466052148) (lf 15637995657) (lf 15637995657)) (node (lf 8389501035) (lf 9002677715489687502856) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033385995) (lf 3260777) (lf 1098989367538040892) (lf 5033385995)) (node (lf 102816082649227) (lf 8855220867485170778140) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 1135039055815180400) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 97865930522636) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 981891931620196380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 819747496795750440) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 1004417077253636134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 108861583835156) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 8053612608) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 8855364991469339918380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 1044940129259290680) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 127554758180906) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 990889780730888242) (lf 13221568645)) (node (lf 125356406571176) (lf 837748703581650960) (lf 125356406571176) (lf 125356406571176)) (node (lf 129207314800843) (lf 1080963973643927606) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152620) (lf 111059801817096) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140957189) (lf 3375481) (lf 7674755369545411149892) (lf 1140957189)) (node (lf 130303739125901) (lf 837755298235498524) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834460741651) (lf 1004410478170505224) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867123) (lf 7674674273965792755724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 927848737165393964) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 8855364989270316662824) (lf 65424767508503) (lf 65424767508503)) (node (lf 1024093) (lf 1098983323848310826) (lf 1024093) (lf 1024093)) (node (lf 114852675792889672658288700) (lf 8707691946493453205524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 138551552344148) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 9297969756748374245422) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375)) (node (lf 3260681) (lf 108863597101106) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8707908135768241799218) (lf 13355786375)) (node (lf 127005875364007) (lf 1134986279256752144) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787973) (lf 113255335444544) (lf 6241787973) (lf 6241787973)) (node (lf 16040943823) (lf 882780298319200264) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523466) (lf 3506559) (lf 9003002007648207601732) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 9298239962830412316700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1062972117002059788) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 8560172032700990390284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 107214061633582) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 783720897457799212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193522637176912) (lf 14966980688) (lf 193522637176912) (lf 193522637176912)) (node (lf 1056879) (lf 9002947938064399990804) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 702640712344371216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 1135002771931004974) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487820840) (lf 1062960575552520266) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9002947957855609290808) (lf 9731907719)) (node (lf 128105521160359) (lf 9297915703657241051164) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556295) (lf 138546787582016) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 8707908148962381332554) (lf 13892706439)) (node (lf 133602945163411) (lf 6862972514117985091624) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1004417076045676564) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 8707854071681992327180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 1080971125167358006) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 819749695819005996) (lf 12416639145) (lf 12416639145)) (node (lf 1892547) (lf 1004411580500721714) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 120957419880486) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 6641602564839673528336) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 837768494790950964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1099008064269221996) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 129755526299716) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3195187) (lf 129755660517446) (lf 286725)) (node (lf 1237135) (lf 774698306382430224) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 981883680853590068) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 6789032397843495747592) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454789) (lf 3490145) (lf 936856480001851452) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 774704902110019612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967755) (lf 1135020364117213262) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347153) (lf 7748299120674179547148) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44531361882121) (lf 774704902311346204) (lf 9003002014245277368400) (lf 44531361882121)) (node (lf 1089973376486105234) (lf 783718702192640040) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12765696388745191309338) (lf 1098983322371915796) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056315) (lf 91269397528596) (lf 2056315) (lf 2056315))) (node (node (lf 1237129) (lf 107214866661434) (lf 1237129) (lf 1237129)) (node (lf 67624059232307) (lf 837764094328520748) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 1044940128856637490) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8707745999584586399782) (lf 2105473) (lf 2105473)))) (node (node (node (lf 873778601320824964) (lf 3277117) (lf 134154512400466) (lf 873778601320824964)) (node (lf 352291) (lf 8855247882485865283600) (lf 352291) (lf 352291)) (node (lf 1908945) (lf 9298239976024551850036) (lf 1908945) (lf 1908945)) (node (lf 8389500973) (lf 8707610875103090622472) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 3285391) (lf 1098993765584617532) (lf 13624254603)) (node (lf 1053944578930204810) (lf 810733699129049116) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 925777) (lf 860268901815189512) (lf 925777) (lf 925777)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155217544) (lf 878301994170105896) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12148170901) (lf 8855274917277769089064) (lf 12148170901) (lf 12148170901)) (node (lf 761947) (lf 12819185706) (lf 761947) (lf 761947)) (node (lf 16846119099) (lf 127553281785876) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 113255335444515) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 1080958476085805100) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876165) (lf 122608834625596) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 7748515309948968140842) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8117450195821876772914) (lf 13221666949)) (node (lf 30239724216359) (lf 981863889644290064) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 927843783054721082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 129751499767816) (lf 7584211051) (lf 7584211051))) (node (node (lf 3020136461) (lf 3187075) (lf 7748569367438147846212) (lf 3020136461)) (node (lf 61026049810471) (lf 85767544635420) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 12818939916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 882782497342455820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 107213927415852) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 92367030485032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 12819300408) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 1044916484390223892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 119859854639194) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 819750797746552878) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 129754318340146) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 1098979471933276216) (lf 13356032135)) (node (lf 1035927981128999046) (lf 9298239956233342550032) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7315529741) (lf 119852807913536) (lf 7315529741) (lf 7315529741)) (node (lf 8855513644349823500462) (lf 8117450172732132589576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 138551552344099) (lf 7748569370736682729546) (lf 1140973575)) (node (lf 32439284424723) (lf 6862963506918730334248) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 12819005460) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908639412) (lf 8117477196528920117260) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10537312389) (lf 107214464008244) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 6862999537914772619308) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 15570821224) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 9003056024455457079316) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 6420223621556246741008) (lf 270359) (lf 270359)) (node (lf 565315) (lf 1135002771931463726) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1062972121565462608) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 14093533244) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3326259) (lf 120959835799626) (lf 548875)) (node (lf 1826959) (lf 6641611572038928285712) (lf 1826959) (lf 1826959)) (node (lf 14027382981) (lf 927840484922605620) (lf 14027382981) (lf 14027382981)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342585993) (lf 3195235) (lf 1062957271447273532) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 8855211860285916020764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 1080983764853276756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919587536) (lf 6789149493632830849036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10035389081661512728588) (lf 878304192388087836) (lf 8707854110164899299410) (lf 10035389081661512728588)) (node (lf 31339638579221) (lf 810740296198815784) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 14966636582) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 7674611227969055965204) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220745) (lf 1135014320964337722) (lf 1220745) (lf 1220745)) (node (lf 94905178124558541550665754) (lf 94563637657644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 105015708975160) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 101166478721066) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 129757942218856) (lf 4630585349)) (node (lf 15369347241) (lf 819734301314039824) (lf 15369347241) (lf 15369347241)) (node (lf 1663051) (lf 837769594302578742) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 8707628889501600137224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624369291) (lf 3506545) (lf 1099008059235991612) (lf 13624369291)) (node (lf 59927477723179) (lf 9297969746852769595420) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948559) (lf 14966390792) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 127552744914956) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 107213658521640) (lf 3422724115) (lf 3422724115)) (node (lf 16443187381) (lf 92364614402088) (lf 16443187381) (lf 16443187381)) (node (lf 51133398294557) (lf 882810541734133802) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558077) (lf 801722101559345172) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 1080977173353726030) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 1135001672419835948) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 127556167467068) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 9002920928561263624234) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 7748569357542543196210) (lf 1543577607)) (node (lf 100617059377319) (lf 927820693713305616) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432397) (lf 102262634971194) (lf 5436432397) (lf 5436432397)) (node (lf 7449960527) (lf 7453286321284087955464) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 3416479) (lf 9002947964452679057476) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 1134992876326354972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119860928987282) (lf 122604942229516) (lf 119860928987282) (lf 119860928987282)) (node (lf 68727329169461) (lf 990868890009960460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509587) (lf 927848737299611694) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 981877085797302312) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832844956) (lf 13154902084) (lf 14832844956) (lf 14832844956)) (node (lf 139104664527069) (lf 7748515297854340235284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 138551552344184) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 8855274920576303972398) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 8707746009480191049784) (lf 22541129293829)) (node (lf 57728185999399) (lf 6641584557038233780252) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628045) (lf 131948912230464) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186217) (lf 8707773004689676255240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 878300893047848976) (lf 8117513259410799607882) (lf 9731956875)) (node (lf 102816619602099) (lf 774711500656181288) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262509764628) (lf 122605479100436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986896951) (lf 8117504218126684389388) (lf 7986896951) (lf 7986896951))) (node (node (lf 810733704834072708) (lf 1135006070465912884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 810742496698466348) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 16376127604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 101166210285606) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 756683906530738192) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 819754093865517108) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1062972121699680338) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 16375513148) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 115462680232016) (lf 1204357)) (node (lf 270365) (lf 8855220860888101011472) (lf 270365) (lf 270365)) (node (lf 14027382921) (lf 981883680853753908) (lf 14027382921) (lf 14027382921)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3342691) (lf 945866977925742652) (lf 1138699)) (node (lf 129204361732267) (lf 783712101364776988) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 138546787582036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7231889365801174908940) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 927848736091652124) (lf 9003074078436385194076) (lf 114908697059469)) (node (lf 64324987412501) (lf 9297969753449839362088) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 1004410480183771174) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 101165002326036) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515657) (lf 119859854393408) (lf 1515657) (lf 1515657)) (node (lf 855786745484361882) (lf 94566053576748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1004411580903374904) (lf 16443580645) (lf 16443580645)) (node (lf 1056881) (lf 114360618450986) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7674674294856513683506) (lf 9463472261)) (node (lf 12148121733) (lf 837748699823554576) (lf 12148121733) (lf 12148121733)) (node (lf 58829174300683) (lf 100063611715638) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104127590573) (lf 9127297032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 3277173) (lf 8117459212916736180292) (lf 1140957195)) (node (lf 1351139265865949196) (lf 819740902141902876) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 131955422773392) (lf 105012487749640) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 8560090967907697573900) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 92367030321192) (lf 31339772796967) (lf 31339772796967)) (node (lf 761941) (lf 1004423674591936554) (lf 761941) (lf 761941)) (node (lf 68726792364093) (lf 8117369114535909539860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 119859854393428) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 810743596075876398) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 891820491177246788) (lf 7986798631) (lf 7986798631)) (node (lf 3383707) (lf 101167015591986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 8560235103986494619698) (lf 9597689991)) (node (lf 127005875314855) (lf 981863889644453904) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628107) (lf 1080966173204283450) (lf 7315628107) (lf 7315628107)) (node (lf 16175194343) (lf 8707664918298619166728) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 9002956971651933814852) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 1134992876326518812) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 1004417075508805644) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 7674728317161321299980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981046450943836164) (lf 1080971124630487086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 6641611587432091074604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16913244316) (lf 13557555274) (lf 16913244316) (lf 16913244316)) (node (lf 1153060609606910172) (lf 9002893894868871446548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682637) (lf 6641530507245635469328) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 95663283503150) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 1099000917913403462) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 120958627840056) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292932182022) (lf 3391835) (lf 8707773031077955321912) (lf 1188972292932182022)) (node (lf 11342766217) (lf 756690504942682140) (lf 11342766217) (lf 11342766217)) (node (lf 12249124504285802430476) (lf 1135026961187029056) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13577380161132323242064) (lf 9003001974662858768392) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 107212048072720) (lf 8560280153176907939914) (lf 11745222795)) (node (lf 133603213615283) (lf 9297933724652820332584) (lf 133603213615283) (lf 133603213615283)) (node (lf 1540278906820018198) (lf 1004411578487455764) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 135805928259766) (lf 8117513225325939146764) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838921751) (lf 107214598209590) (lf 5838921751) (lf 5838921751)) (node (lf 11511308769138242404392) (lf 9297969755648862617644) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 111061815083046) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 756683910288834576) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 837768491032854580) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 115461874925636) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 134154378182736) (lf 1597575)) (node (lf 1319069) (lf 6862999522521609830416) (lf 1319069) (lf 1319069)) (node (lf 1712325) (lf 98964100268084) (lf 1712325) (lf 1712325)) (node (lf 7584194661) (lf 6272640657369000624136) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033517067) (lf 3309929) (lf 945870276460675132) (lf 5033517067)) (node (lf 129205167055019) (lf 783712105122873372) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 122604673818632) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 101164465455116) (lf 7986896947) (lf 7986896947))) (node (node (lf 7674566190327676371080) (lf 1080971123422527516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524299797) (lf 8855256902879259574312) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 111060607123476) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 13087211584) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 981879282807242796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 1099000916973879352) (lf 15906676933) (lf 15906676933)) (node (lf 17249042672) (lf 129753781469226) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1044932977064640562) (lf 10000375941)) (node (lf 125355869667460) (lf 9297996761853464100880) (lf 125355869667460) (lf 125355869667460)) (node (lf 1053962173398212802) (lf 100063611879478) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399415980) (lf 114358336749576) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740957921293) (lf 3424633) (lf 7748542345840383574084) (lf 24740957921293)) (node (lf 15906218125) (lf 8855274910680699322396) (lf 15906218125) (lf 15906218125)) (node (lf 63228026200147) (lf 1004411577682149384) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 8117396131735627300876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161191059) (lf 107213927120940) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 927833890268758056) (lf 65424633258023) (lf 65424633258023)) (node (lf 761885) (lf 1099000916034355242) (lf 761885) (lf 761885)) (node (lf 114852675792889672121417788) (lf 9002839851673342902292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 119859854393430) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 6863008546213539004462) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 114361155321906) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 882806686598266936) (lf 11208351879)) (node (lf 127005875298439) (lf 79172890968080) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315529797) (lf 1080977167783411776) (lf 7315529797) (lf 7315529797)) (node (lf 16040943791) (lf 1044909887320457224) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 3539327) (lf 8707908145663846449220) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 1134992876326813724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1098983321835044876) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 8707745985290935238668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981059645553156100) (lf 1135014320159031342) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 783720898799976492) (lf 1515577) (lf 1515577)) (node (lf 193520221159456) (lf 14094426194) (lf 193520221159456) (lf 193520221159456)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 8855139796094808195088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 95665565368366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 1062972121162809418) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 13153894460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11342520455) (lf 3375457) (lf 8707854095871248138296) (lf 11342520455)) (node (lf 128104447402121) (lf 6420241642551826022428) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322785372643846045710) (lf 113255469711438) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507192107217) (lf 666609714691473420) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892968591) (lf 107212048367632) (lf 9003074068540780544074) (lf 13892968591)) (node (lf 133603213598867) (lf 783718698434543656) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 9003001976861882023948) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 12416622761) (lf 8855256905078282829868) (lf 12416622761) (lf 12416622761)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 127554489745446) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 6715389541134645952528) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 9297996781644673400884) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 1099008066416705644) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 134153572876356) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p36441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478e2328461089e43028f0cf7304e23fea8efc45908aa436a8eec3d50d521ab41cc5139844e027c148484390fa210a73bc5a7009209023e8c87d0fa139c6020823a9123010412147f7908a1f4e41587d28fe7012411f47e99ce239dc26e8e668f8b172c89c46ef82a607220b9c4ad04361e5c32683d301d20e0c43f888511ae22b43ee87ff11aa1f1445591db059e043c08886770cf20a242d88051013200ac2ff858905221fdc3f9887d11761ebc44887e9002215bc12681730dde07cc3b2819b0e0e0e728edc64d07a603a416643e18f1a0f3410e83bd07c147663c783dea3af1e5c2568562a3ab034c066800900be009a8e9c3312399474609387ca900b0fc42ad840c824f231c4024121824e07e409051cf865a47360228240a397088c8e4c0f5023d13560a484d486870f441a151c78f7620f28e2c59b047d462e1e6918aa3870fc403080ff081947061a49138a37f009c8a282fd06b146f62cd91bb857246e6020823ea36f029c22051b58352069422051b3905a46c646b87fea35f158c0e391ad910246ae46787d4a3531c6438b858481c303cc09240dd81ba005407051a7814e110a875d01d08a6402a779cef3219a468485e4ef3a1d611542298ef2a1d743ac2368ee4a34b1c6c2a58756a347067c28351a188b6114c76b519f8c9a19e28cec64d048e0b3a249c55b01fe124a8cdc0a7088946662a5848aa32f465c866846b1de5465e234846f1dad4416777910508da43228cac5952327181c31e5191843a462c8c7c563231b20d4443c889110d462e10e83e2a3131c540d0838ea30f0f5439291858caa1e128c1c6b702920c120f2c6a70dc9078e0f181f503c9232618b84e9025e05723ddc8c90f75460632d8690a2ff014c03a4555836e13f43948554a2fb1c743c2517b907e229645d88a4a2f31ccc36b47ad8f5a22dc36b51778d6a1c9c183517589c204c40ae516d842e07cc2b087dd11ae21fa8b3c3ed0d3604c426347cf914e1f3a8b1c1f903ee0b7c3bc835aa2c3196c16f515d8e3614728adc59b0479448605280d696830fcc5a0434f869e1a5603182668d1f1a3c3b586949683184c0588442909b3d2c1978f388f4f1e9c75148498e4a0e623f8c5850cce1aa43c24105827604e410840078206001c8b1916d020a00bc0168f1b00521e9c06d80a501c207647ef8ffd1f263fe42d0824306160cc4193832d1ffe3eec7e6858b0e6a1a748ad86fd0da61f9e40288c711651f965a087e4820b00bc3d3915d02091e9e15f8ffc820b00bc01680291e36090c0b480e0800f03a4082806f01d6040c071800722c5124e33284928eb70f6416e47598ab6199424b4009839a074c066821102720022245c7590ece1d6a004c0d9004e07340e99120800f001c8b6802f005a002478d428f82fa0dec0cc4009805e00a48ba82ab0572353c6a88f93051e1fc43d387e71092459c0048f7309163fc40e681d3019a0fc403382110272009a3f6c55b09251ece8a18210800f45b400347a98f661fb2210c87d1099001e017802d000e45d478d40078c2e00bc003800105560ae47fd84211f261ea414787f10f4e1f9c12585b922c145d6017802901c2036c0ec80a722e745c47f9484791ae22a23d1c7a3108d459e00380010b62092a8adc007000a0c548b35159908e2d06463889890af22b442b481787de456a3f7c8c70fdd0a3e00380030bfe0a3a245c02f005a00a400380031fea3c6c7b9915905560afc15c8ffd1f2617fc14787ef0fe21e8c3d38817109200247f8848b16823ffc19880d9005200840b7517188ae3fe25a0c5cb01b200845a0824122720c2c196833522e23f325a0c22b02dd122e2e580671fbe3ff46a7822f0b4a09947ff82dd0e661dac3b9848b0ea62d028b8c6fd06e920663d98818a2df17fc2fe8fa4a2c7458c8b6c5a707de00a41ff48638f5a218a004c009000245ae2d78402a2d3178444dc7a71135455e1f783fe8f5300bc8ab802d0052001c00280031ffa3fec78d8f730bfe09e414782410fe60c2c19883270f523ffc7dd880922cf0e1434e82ec90171eb440551658f4e21228b1c02f00563a8a8b0cff5082a3fc2210cfdf1fca10847f5515f91921f9a8aec59b0b4e168486f515b8b460ffa16cc3d905b1456601480e0a2af166c2d38ffaa2ab231c3f251538fca231c40b51519012453e45d87f2a29b16c42f0514b827e05ba8a4c113228f2214321c8ad0f8918fe32185730c7d45160c0817f004d450e0bd8179004d450638d81a90a3944fe0748110a27b189c0618474a2771a442ca8692a273019c13341f183e207b438783910e7e206c46b88ca8f6f0f341f047b58c9a129c3cb80e90436158c43f88850f6e1ed443a87c51156141c087845b0ced0c8e19186e7827a0c12371c6e70aea1b8a1b1c36306de0d841b68b2086c744e461b8363166d44e61b28371163544de1d48c48a26b07dc0ff81e0a26744cc836845520e944ce22c846b20d144c60d281a9088944be897907708da41a2897c45b08aa41ba83ec3f307de41f484d846d210941f622d8455211d41863b7876d039e07541085037a0c244bc81b831520f944be18d830d20a9418681d90610622428a896c1f904020782895c57b05f609a2894c76f0ece069c1cd51279fda19c47f551258ede1db4891c05f2243018c108511f80860ffa88ec03f02dd446e15982af1d29) (ReplayFast.packedGroup 6 0x22c28f7c659092947ae2c9927ea3d3196434551a38e1a468a8efc0eb0221476632c8692a3ab00ec11d51bf89ba3c6a8d7ceaf205e0ac47ce51a1896a1a3a8cbc65b05b52086410888aa323052435b8306a30b004c00e816e82e70f540b9516b807e475216bc3d905ad458e8f48264a27f0f5c8df47b58a4e1ed2882c6eb24a50cfe112833e91bf0f648f748dd842e46ba46dc7930ac123661e6919091af465c88248cf87aa4a1a466c45b23bd232601791ea918f1c648c243ff87e60ffa2dbc3d30b6d23061ec920a91770f348ec48ad83f6458a444c3e922d521f622691a090f700d446443e3879a0f8a166c3d305990a36113828c8523089c148443b87d610ea41cc219227d10161f48404868b0f441a2424d844a0932125c22504950b3e1e982ce85930f4c164434787a20d1a1a0c3d106810b461e982d085970f4c16542ed84520bb21efc3cd07bd0f761e683dc898b0fb4262440387d2100a264c3ed099120de41c8836904320e441048039072200a3e4c8390f9107ce44481f28fb322243ec485f9112217a415c88910f51f1e44487c6802320ac00847c190561f02407c82b101d1ebe43e87ae90cb21f443248ab915a22aa42ec8ad10b91ff645687fc90d723044354871918221c245bc8cf119921de467887690d3233c4344855919e215240ec8cf10391fee46787fa9127235c44947b191ae1ec243ac8d710e921b646b886c90b3235c42c481b91ae206a408c8d71021229e45388b6904f229c413482591762092446c8c711191e8646387a090c3231c430476591be1d9246ac8d90ec9225e46e8764912b236c3b2489391aa1d922b7c8930add223e447856e911b22342b747e3912e15ba3f0c8950add07ce3f181f28fbf1f840f947dd8fbe07ca3d8c7dd03e500463d880108f5f1ebc00847ab8f5600423d2c7a500211e863d080108fab085c2b18881119e1f540ce81c9119a1c3c39e887f11ae206c18b838e808f011c8ab438f879e0e3a1c8c3cf0721131e1f684c6a4e70fbc939526f8ab249ba933c21d24cd496613c9258a48b0f54922515d8ab2457288fc3ef223d486e1f7921aa4070f54901521587ea48528e0c5cb2381475e10d91d6a3171e6c8c551398c0244e28dac3f3236946de1f991b689ab1adc26a519b87e6466a8c4c3cf2311469e1f991a6a2c30f648b0484987aa21228a0c54b22810b6e1ec82da85c30f6417044978ab6125a94dc3f3223d14662ac8518888f0fcc223444187e6110221fc3f3087d12462ad8490891f156c24744958ab612521abc3d706ad0d6e1eb835a86bb0f5c1ae44cd87ea13321cfc3d5073d0e661ea8398872f0f541cb44cf87ea133a1aac3d706a90d661eb8358881b0fc4206444387e6110a222c3f30889134e1fa84d28a431564290451d8ab2147228dc5590a35147e2ac851ea2630fcc898526d87e249b2911c5a12445483e1fa920ea3a716948e95299808e205a94bc65b0d254a5609782eb23a20572949c12500be099216ec26104ce171416e5291806a0ff2947c15d251b1fdc1fe4815902a21ce444887290272304409528b80be0842944c65b0d194a1e1498396a50b088c0925283834e076a940c26104c6004c2b88240a4ff1b5493ec3fd24f7210c45c5279825e48c293bc7d1117149d602f926b04c949ce2cf83fea4e318ac3188584a4df06c48ae42d78f0a0b5c108526d80ce172c206526b81f603dc01343fd87ce0ff2934c0190aee08fa933c79b0ac149967928fe9037a3ab2931c3a524bd13461fa84d0a4c30eec92fc53b244949761ec80f322c1496e2b8823ea4b317048e2801304cd495e10a83a5033a072292ac4e121a1494e3c9924b097621d443b88d7119e21fc437856124a3079c27c524f8f2614ec91b924d842e222c0e487db90721f6a912c21d2449492e0d0871509761412924c091248f088c0cc52458e3a0e62921c6570caa1612920c3d702fa0d5291fc1a3004d48f610b853b24771e4c2b086ff2473220c45fc8c1117d48de10b853b0ac148d62e085f4a467114c2368eea8fe7169c3f951119eca437426f9110a4630f9c01a815b0fee0ff2268c6b709a148be9038920a45b2e2c5668ac107462a42915c1a5019a076a914c79d0c6a1d4a913cd091be6137c6e450a79e96429c26f90909d9b3ffc79584df204d13460a484d09cff3b3473f84df1d8d48963cd8561231a1eda281c19f0976140a903c99f074a26325c5d207172e0e945c5522380820afc11f52218afa007c133439b87aa0e6a90fc1f503fe06623fcc82b0ff148760fe820b0331486e02483fea433482490bc21f03fe077a90ac13f09a5484e0d7839ca423016c133520f8ab21332906c5c90b8a1e12905c29307310bae11482eaa413087c0cc5207875e0eec6274c5395aa314c1d28c6aa40b0fd409f84d0a4071c741cd51858f3a4612900c3f509a147fe2d0823f0c5e16128fec5af00a6178403a8847913e1efe43e87be8fff1704131469f908e1ffa2dbc0e9059d0cfe2db869f067e15bc12687a9112d0e761ea839ca3f70f5438e839ca3f3069c0f051f78c2602c415351f58442034c09142df87b20b7a8f9ce951d420abc75851f18b1a17828f7c2db23db198c32f8584a3cf089c04c8290a3cb47948f38edb08a63bf28f3d1e523ce114476f51eb8b1a0ff28f4c27506b209a28f3c45723cb3ba477384691da9)) (q (ReplayFast.packedGroup 6 0x158c44188851026190c087936901c607bc5dd91610cb609143c286e906a60d1c5f940098d124c9c15a8c0b0f3628a49bc896d26ca035406687b3234a358c6b2856311b222141af8643021e044c9b480e300d62eec8b080092431469629e8527185230843ce863523491ece605879b12da148c0e881d70ac62214321810f26d2038c0758bbb18260f642ad87b2a6cb1a2415a8c0b0f3628a49bc93850a46158c442864326ca043a344ca290d124e0a9b1c79b26f91a2605a9327056a302c51493790d122eec32d936303c644b498c916117fa4e3c614879d0c6a122c346939184f2474a9c7c53d074e3fa29b1c65b016a302c3cd85230ac64b8443f887526c630a43ce854b0c6a3084160868d0526166c5fe921b0e2a0684283845b271711547fe536398161ca41d38bfd034e0a4c1ce87270a991a2605a82b5264e25b434481e326c630a43ce863509161d5c8e985a50ee646a42f4868ca6c702d49938689181614f47f483a717fa087c8fc4689945203a499382b518161e6c9bc85230ac621fc42c86891852152c9b1468994524de40749327056a302c3cd85230ac62214321811110fe21648d888d925c20e9c5fe81a70d124e2c393938d85760e729c5ca2901d24d8e6109363271310c49bdc65309011a261ea806b06be25b4160828905364ad416482cd1826091413686450ab62c5411782870d1217a42c293718e420e6c984c6b10f094ad632982cc856b28a49bc9327184a4dc49bd92b516ea12dc33280ff0eb60a2498480a501b600fc15a85230a4e30849c3c1a90ff7087c0ef42b58c4a475c44087fb05694c266128b750c4a3ac430485a10c794ad69bd8a2926f24dc41ec8c25264e25b495a8c29181612dc2ad866501fe0b7c9ac8bfd26124e1406a800923661e5c9bc914911b201ac1af9218a70b46cc75652b5984a28a49bc9371264e12dc07f9359256a2ff29bdca2926f64e0e0618b74a7030ac433b537f808a090a9bed2f307c14dee05a8a2926f24dc46129327096e199407f875b26322ff495a8c292612078c8d9937b057640aa9bdc61708da122c94c8ff8a613148c2a591d71836308443f887526114ad629e86210e1e4ad41d38c0aa6b3069c9ac53798432302a9bbc429050d4dc69b88bbaa6eb4dd423584591fe54dd67fc8455201d4dce392839ca6e3309451480e91152043c321888523ae46ce29b8c1a9153302c3cb864d016a4dc45ba91b30cee22a445891b1106e476c15692eea3670acc15892ef2366476a9b8c79726e21592950d2a103c14dc6326887f110a46c445591db0cee0a2430b82c08f9303a432687c8a6df0a4c98c820123f54dae1df878f0f6d4c9e556853f14520304109932718161e6c2b188850c864da45dd865b26d54db62f99288a6d7084c3cd8563110a190c9b48bbb25c2043c1dd83a501c62dd498c8bfca6d303a4087536790fe157a9b2c0eb26c712bc6095327955a14fc51480c10426309425b91d7110a190c6059327021e0eec1d280e301d22dd45fe8bbb0cca4c629b0c04503314d7e2a0878d0ac54d7614987670ed60e741009318a6b72214455864310fe46c4074864d233e16dc1388110a6b30a4c98c93578ee60e729aac70f07214d4e30482a2a697196c0798693269604929a8c21d0f3615929a7c73f116e20ba9a6c16702c2009a9a5c27f22c14ad63cb92b523ad4d260f687c6a68f06749a2c1cb235622042af5343a3621f0a9a0c08f04464cac99fc20703314cf638a84310a0d4cee14b8614810f021c0688120a67345141ad53378e4e148299ac65b266717cc34952c9842e12b405f91d7259222140f68643021d4cc63198584a65f03440658026a65b1bc40bb84faa657023c994c22302394c9e25692e0a64b05f41ac52df8c964b7a991c57506094c8607487c6a63f00fc06c47c78f6e1f1c087531d81e2049298dc0f326330a4c3ad48d18c421e2c2a4819f0e1a10c439f88d10a0d234e39f87db8fb6234a98bcc130be6476298ac5f30d1d1f5e0e587d7021d4c4e0d08506a62303cc8fa530f82fa0d6a986c09125094c2e02d8264a613492c60f441d81ea1254349841d02494c1e3c6853d0c4e4c1695a8562a607170413253018f8e1eda97fc5a104794bf60d4851ea5f7192c24052f988360492468c82b11a14bae04891caa593085c97548cb8436192c33dd2c90ced07c6387873f03e2232c8d882cc8ceb19ec3ae8674a5ef085497852f5a5de4bce41a88870ac94bc63cc87b68f8f1f1c41a47fd81e61d6a15bc7b7056e1ff441952ef8f361eda976c03b04814bae8eb92e9a35a072a973c56325cb221c40052e381e64b02970c79b231e1eda96fc0eb09014b764558678a5b706740e552d99ff2118475652d7806e4b5605380dea5a7117c75152d1839646b42b152cf906e22c2966c7a110754b2e01d92a6a5934b142b252c7907204445dd80e301d60a4c3ad866518254b1644388aea58703cc14992c18cb61d6a95fc6650eb54af632982ce8faf190c3eb52bb8e1a141295cc883256f21c427c52b58e7e4ace45b8880a563475c8a38110a55f20d44439266a55b210c3f052ab8ff21f8a954c045254f166c12052a59fb63f342368e9ea547224c43f52a18352308294fc40d0859016602b805904214a763d787e0a50f16542fa5253829a06628a4c4ad2292475a905c1f3112d1f2608786770f92) (q (ReplayFast.packedGroup 6 0x5ca982c6b50a394b863b8917706b14afe240923f90ba22128e4c13d060144a62b092b30e7907c614581f098531e349824c25a4d60b7a610c3f507e6146a60fc0ff05bd306e3788342982706b41084c0b8ed21dac4b64bfd848a16da469c19d0e1e234c0e547d58a821f52415c2950eb5207e415881e96eb226c44748a9849e0b6c16c8779115125b612782df1153081c1ad468985260ad607f92be807301ac12285cf050d002600484990d120ad4612896d115208845ba8c1301ea196424a84090072032406780270a03068c0b081de807303d411091c903c644d40f08039040606942804b7589360022514c7770ead14062ad84950422102491f42b58d12002424c8523056a28a46128c0b25c22dd4614854b1842306c24d821d0f36304c07a86590fda12542178401183e12ec2b0888310fe21c443a84f50ebe14025bacc0b0442002424c896d077a0e9c5ba8bfd01a647d41ea81a70242076c10780ef264e04f41cd91290ee610ac3494c258012129c6125371808649ca9b1c3d526e14c9e01c8059004d2ab695985608d134d8c6058aad00124c9c614853f094e30947f4879d07760e945ba8bfd0c6a1a22993cc0b26c64c9c5565365840204929b1d36326ca30943ce8c0b155a002424c849b182619649ca92e18a464b829cac3bb21d62dd29b2c4a700114d8e2918c29155a302c1df92e1a44a302a875c6350d2122a651482b58952002208ac21d25c1002615a8115044200244b68d5d1ab63f948758b7518160ef41d18c2917fa069c38e839b23f64d8c06480cf11520a940798125042201640a08026a6c7069c1108121024601640779364a54303bc09150eb856a0454004896d01a647d409080ef01e24d9258ac1b3073504569d082b5272a2c5406580d127362ab460583a517fa1c740048d5b1aba25b429f879b11b20d7c1119143022a04940cc8201223a04f41cd4115819603448a18223022a01ec950821097e743ac7fa4b15955a302c1d28bfd00123aa40e181bd1e420ad4004812100724e6c38e8c0b12da1e6c46c93a9162a0d9c111807b17e6048c10080ef26c60e6a9d4c08f05694e869d08b74a74f15cc2bf86e4a74b169411e53a3847608f400a857305494e8655680091fca0eec605539b955a4e6c614539f8e0e0e729cec29926c54e6e0048fe5077e302a9ccc03b272f1684121539580123f929c9c87111054e3e2048494a70b0a241ce5379a28e4da298bc21f03c14b9e43b8880a58f1edc0e587d98fb220d2358c0eb021d0ad600482b516ea302c5148fe507762ab41d18bfd034e0ef461491fb0d6246ce0528bbb8082036a454c57311211ac60048b7501863aa215aca29056a1ac23d9c6210f910ad615a80cd01aa02d49bc80090f6646cc80c42b580123f94605896d11522eec15a8bfd074e30a49c08c252366002480c91d70a9621fc61088750e2a068499e8507182610bc24948a998161e6c0048ea926f203a44548c25258e1e7431a8691058219143b982890eae0b3429192e6a58f0024754937911523094605879b1fca30a41d38bfd034e14f42b188d910fe221442c8643258e4e3498b8b1504e6059c953901aa62f069c0048ea9262a18cc9c29316a71b087c0ed531781d200240238ff508aa4dec98b53858ece4e329c0c79d0c6a4602358caad181600247f283bf074a30a45fe86b117760a4c8fd8201036606bc3ad8c210cbe19942238c130862402a358ca29155a302c35880b526f24da432188850f3614fc2b153198ee64c62358c009155a03047544009801212d435853658442021401381a302c2076a9b1c2f9004d4d5614991faa54306ac99748b1833a4d52358c6b1043a302a358c009184a4e045568c0b0f2e4d8c5ba86250d6230a49b28009044225b445788b1110e20dc2b192ef0a4e4a841d18c210192033c08b8bfd0ab206a48a0871b07aa08441cd914523054d8e0048c2527022ab41108c0b01a64a849b18bbb270703cc048811ca6fb068c0d28026a6c700249b1864d0f2e00242b188d910fe22148d888ab0cee19e430b937ca703302c3cb853f0ac64b8443f8885074a0efc1dd91b111562ff46148b7518161e5c46c800927062eec98d82930c8a47ec33b819b0c2e4e04160538398161e5c46c80090c9a19dc33c861726fa4d8e0769362a7030d7c05a811911ba053415c921f23f54df62e7835f059a0b3c144824504de0b0458a8119050d4a86291852725414d9633b864b26c712c4609535587664d52993c541077e3fa23efc6430fbd216e43b885aa4e3069c8fd51a58c9a03a443f88852362190c45591db2702043a467c7690ee21d5a15ad35903f20ad2358c729077a18fc7f646898e3a1d5a1a3cead1d46114475342b5834e233c9ac81db027a0114935400994524de499382b518161e6c344800916ea0d1c35891a518524d8c8d983d90f3a302c3cd937912da35947f48563074622145fe8643034e1c74901810f0eae1d5407186ad22c2483493853638f3a2dd45dd932107462ff40d3871d23f61d5c052862b0549469629e83bd1fd11ac65148b75068e302c3cd93790a4607442b192e1110a0e8c1de864317fa30a4087936907aa1c74901879d23f6038c0758bbb014a4584609865b01b6156c3c2801706a61ac4182434798161e6c9bc8cc9198e3a849b183a318522ff43ce81a70e3a480c17193850a46) (ReplayFast.packedGroup 6 0x16a42bd8571003a012ca2382e71a7235ec6b98d29239e52041138ceb1b1613a41fe883b0f46100c2028479088635fc300809f111a1e842618d8285cf334c6b38d3927f2510c1eb83d91a9e34cc13082632502511c025801b0af216a41738d7b196200bc13991fd06be08240fd86fd28fe362a173c3d507b20aa41af820903f608a4656802f04e62c8417380750f721f0445091f10dfa0da40cc8b2523a60ba466f8dd51a7a0afca274b2186be0f5c58d83d5163208240fd819902d205345388b1d164206741d2924e85cf09cc017822907ce0d7c10483d503f601d43dc87c1114247c41b4819902d22c9453a82e701761e826a9c273005e5162699d3f9195a510c6a98cd30456517c6a18d4f005e34e49fc8d6704d6334c1158053045e0f9c6e682291ba20afc15c8db31bb2040c03987b91a661b926d9d1fd0dfa36cca348d3c9a6716bc3d1840308f20f5c1ec857b0d2e15fc134888d234e006c219944f1a6537661af82090eee1dbc0fd83d707b21b9437181990af61d5c13481d92879374610681fb023a331c02985af005e37448f885df0dfa19a403a87b90f46100c23c849d08da11ac22a8dd9096e37a26ecc3d707b21b94371857b0afe09a400d84431bb21d3c6ee4dd1805e514c44f4dcd87ae0f64009822d04c1334e6b38d391a9e510c6698dcd1ba209ac017917f1aa537361eb83d904c2004c6e64dd1a7f232b26e6c3d707b2496c1314cd3a7f2334c0178cac9b3b1694198824299a71f04450884528860ff46fa8d9d04d609d46698d9d04ea4fe410481fb28fe08240fd8da5a6c2090a669c7c1108a0ff41ea8cd31a8e37446ea86fd09c613a46e68cf503b248b46d24dd18f82351c45094010dfa35ba669c8a11a8e334c23684551ba2354c2d794010bbe1bf433491931bc137d69fc9443041207ec1eb83d90ae216942d0826304d209ac13a8233046a00746a3819902de37d4669846d1ba337f46fc8dd099a7334c66f8df98dfa50026fac20903f606640ec8df508d2358a6facdfd09c637d26e1c5790c8136761eb83d904c2004c11f4d39a8fa370c2c985911bf637e4a408d9d1a720aeca11548187ae0f6413a832f25013676a3e8dc30b2637ec9fc8d9d2902517c6c394691b5d520610481fb28ff0cc40cc547d8b1a353aa34c30d28d14fe613b93f8a8f715e431c54798b3a1b7c2bf8638a8ef4fdc34f85b6a8eb0d9c61f54738c0e469aa38c59d0e9e1b7aa37c509099951b62749278a8d71bf4004546987aa0f5c1c28bf717d2519e1b48008a8cb15fc37054638d564812a30c3d70701516e210945b0885511e1ea83d707b20984131801d288d517e1ea83d707b20c0c180857b003a09a2a2ec0a50551516e23c8402a8a7014ca295459908a1f0403a54578f7201d2a2ac61301620aa2a29c7bf00e951462d3921a9be348046f8544f8b5e0fa43d1888d111218042ff847908863772a26cb750bc1512e2ff888ca8931f440ae54478af60c223dac1a10e2a1ed2a22d1650f49360e9008d82a8870f5c1ec94418b96019c134543f803609a2a1ec01b01b116662cc8046a87712145a054398a12466aa1bc5a3223d50d635586dea8670f541eb943182921adc184542f8c0e18e2a16c599223d50ae001800505224544176542990061d92a13c4b3024950961ea83d9280d508e1ea83d926a5507634e812f283a5086175880d283f1f440ad541d86d6506e0ad92770da950662d082bf1121505e1d28bfea82b0e142ff91e6a8271aaca08c5970dc9503e0ec911ca81b1d3c371540b902a0d12a04caa7154a0e9c5575407814a0a82a02c5af2807014c20254018b5e47c201ec5a300794ffe1ea83d706060c042ba8017048100f601e9156a573139426f92b924cd4ff601d93fb8b4a09029fcc3d707b2016c13053f78c9a19da8f7c4b323dd4fd61dc88baa7e70f3c38788928f8f1e6410c87c6a7e320dc3b253ef843a086c52053098d6a4c229f6c4a914411cfe387873e9057009c935882aa6f703b49bd53eb8ed21de434652bf843603ac95f8564a2531e3489453e981de03c401353e7810a01ec01353e58a4e10c424d90e8a7c71dac89282dea7c3086c358c4a30d610d16378817706894f7e2a081caa7bb150446953dba5661d02469c3b311a54ba605280dea4a34ba42b048c38d8a48ea439c6eb27b2230c443887324a215928fbd1f70a4202b40d682a70b02009a9ecc6eb0e0543e60d181da828f479446690c108da43e20a1c147028608429ebc6250c422eba9eac1e123f2069415353d38a7a14fc29b8ad6a7a3004c00d80de94a712a424d8a52a79f0f540d38210a71f03f432c938ea79b069c1ce513b8ece1c84392913b0b09321664284a314b532269e68a65094632229e6c4ad0942294a9e4c66501fe1252977d3c91755306e0bb8c1a903b0c9c9bf439185160e8c38a81a125de0e4440e882ea79702949e353c9895a282a9e3c60905494f1638a9312a787126c64453c18952129c53253bf834e480a9dec36114694eee35686e4a77308648ed8799236220b41f147b384261e2c06087b2a76f030410984a9276b4d7c9d9d147021d4ec60d3935490c7218c26347df8fbe043a982d305035a0c029d7c59d0dc14eb6028824c983f199460f5305a3064c1418153ab896e0ad407f866523ee4ea62098496a743085c253935ea7371c3439f5395a6b6)))) (q (q (ReplayFast.packedGroup 6 0xafc349863e9a6308143ba839d1ad21db46988dc119a2368ca0c8331064e0cb46e487551af2365439a83850dfa316a195d4c9288e33a4a66832a9a770c9c183432ba99235a4195858d292a3712195cd6929923414a518def293a34ec6e980b50ab2156c21f85f70ae652546e28033065620ec1fe84dd294237fa195c3ed044e0cac44682ab0d4a20746c44dd38ab616c42d78dd286570fb43f7888d23ce1a9434d83831b120cac6ff54cda99215642ad843f0ae611b40238d50a997116c6b654c9a99235b467494a71aa211546ac54c988b63562a63c1b70a9d53162d8805104e2092a6e9cdd324da348a957c609054d33de10e879b255e0f8a671c55b0b6216bc671926d19ed36e62ad85b10b5e345c9368db89baf156c692926d1bad530e09e8306a98312dc2164d37844e08a469b8d850b420aec40e4dcf8ab616c42d78d2124da373aa5fd2c50ced52f61c2913886571ab409e832b060d52ee15d8d9ca97300ec12154b78ab2156c8db54b5917e2252a59c1bd155152c602a85b9080552be34d927722e952b602192732955201691c87048fbb21c43ee405d80ba2012a55c7750eda15643a9854c90c704c443147ad8f5a21026e1c5711b8552a62c99230a94f167c02354a583fa08142ac9468a94715642ad8441087e00842bf84d2a9430b046ce549f8ab21532a4ec5590ab602c43098446a9371ab418354998262525e9468156a92b15642ad8441087e00542b99156a9271d742b154918b4a2242a47c55928b552360ad9277a4ee1b5aa45c35906b60bcc12b8584a56b03b495a4d9d808a3672a44d4850ac54b7696e83e2a90f1e5c25691d7290b4b1433c52dda5ba20caa41c5a1239952062ac945ea8ff13a426f8ce119b251f6355920ea8d3076c2a7545f827e133a6d9c69d025e0ff441d88451082049c3e98db2a8b70fd426a544f8b424bb2a24c5a126fd511e2ac855b2693181c21f47418f1a1d02963c54909560304109878b077e4d24963542b95ae14a456854258e4e06cc1ce4347a6ea0d1aa11ce7d1e3e115478d5421895e1252a0fc5390d8a236ca00d2390e0545f63ce917ca7ff0df41ad51d1a3a20bb29fcc14324014eee18f81bd22e94d8638d8518a557182431e52818c0e110a92dc41f0d1d493e2bc8264a42b184c22251f1832a062410851c78a9a06a42ab51938a9a155c8bcc1a90a4137f62d78053080537ee18f8cf9037a22e43e891749bf317fc15891e69beb0d241334df18e3a1d4a6f4c5b1275937862d785e09bbb457c3d2486790ce1f4c0ad4dd98ee21da46eac6dd0ea5374614c81af072d373619593ba9b8f00fc0b78dbd8042037a6dbc509242936ce45382ed10f60ecc36b4daf8f2a0f7c46287029b43224c45e87049b27008406d4d8f842a4b1a6c5c1370d4a131a6c1c097055135fe0978154801b00341764d7b8c0e19026afc3a716d1231641b88c4901f0bb440787e29047049c4114d398f2a1c0c69ac8c5106e0f8a699c79507c534be1df8b8c9a570f541eb8be917d60e945514cb7825e00d4a1047a98f5221125c5c56b05d525be3d087ca849334a46b78d731a522e2c69983d707aa0c0c2bf83d9060200841548cb719ce1a5c09486171a7250cc3bb876f0ea609246978d351af634aa124c31d0bfe09243998d4a84930b9c11283d707b22ef46068bf512de09241b4888d11661b4a65bcd7319ce0f541eb8d3306020c0c2bf83d900420aa434b812927fe2e2c6948d392866353c6af84e907ce185c17382250eee1dbc3a98d7b1b1e34ac14082830bfe32dc6d788c90b624ab26bdc4e9006a0f5418f873319f22ffc60688b9074a5122699cd33171635cc69c94331a9e339c6bd8d5e97070da45c14d7b9a9604c42748035061633e4a0f88b8971734a45c58d6e9a530f541eb8d289717353c5c58d6a9aef0ae4a124b8b9a722e2c6634d7387aa0f5c19391c89a7b1bf49164b8b8b4250cc15f9419103a0c846a38d4b28320c2c15f922307aa339c6af803509d21a6c0988ca7050a359c37e8b8b0daa49dc0ae4d399a66164c6a74d3387aa0f5c6b78d298d5a0ca41814d0d8036036a683c01700420362680c4df1abd33fe1d98c2a99f3138434d917899eb014403a4cf18dfa1b52676c5af0ce2177a675c07319cb211c2ef4cdf870a50aa669c5af0bbd330e355920085cf34341eb83d905ce09e43ff4cbb8d0a4652659c57f0551329e10481fb033109fe1eb83d90ffe09fc10481fb04fa0662202d17f05d3471c1fe42e7a8a2343417382e904ea351a174c2e71a724fe41eb83d904c64a04a23857106160ba465d8cb31962473ca408ca728da330a174c3d507b20f5c131857904c2006c1549281061616a42b8804b288e0b9c66982ab1a72510c1748db71b2635dc69783e9239e52041148cf11b8e3684097869d070a2c841768dbd28b62032174c2e719a6359c69c840505d1130e21087e0880b0aac6a3944307b20f5c940830b04c615c4130801d0036012c8e79481080a33d4a368dd4880b08a401783e707aa15e41ec82a90b5210146728ced1a0e0e1434e84c3026e33fc5908cf90886111428484791a022224271873510971eb44254b218c024aac89c44c387aa0f641548ce504520bb440684210f5e100c04f8479088633e2202c57b025e48c426f84e91be10ba6017944307ce0f541ec83d704c615e4130801b0552) (q (ReplayFast.packedGroup 6 0x24c444642dd85ba1356a3e8d6085bb0b742e9858d0872173c66d86fb006a04c41fe88450fa61f0426a830b02b5135602085a50a6a0904a0c826b22fe330223dc5a5065e11ea16ec43905ba1694197804108f709d412042dd887211ec1358d4904e60b72260cc830946296216ec783041e082c3bd8caf0b4a016c26291bb05b911ee2e9858d0b9e336c37d803507fa211441e87c1113633b46ae917f085232ba21cc5cf19b61bec65f84391a2e16342608d2508f61a5c918830b0b4a1b9223dc6fb0872345c2e7872b0b1a0ff441d8861197e135468f84c7108a1f4c2ac8157036e14cc23d85511a4111ee37d84391a2e173c395858d07fa20ec4308cbf09aa347c26384c11a4a14cc690847b0e9e346c2298d2289831bec21c8d170b1a32fc918831f1a2911ee2e983e900ba5274a238d0b19aa348a21cc4d51a3e32fc37d814d0ba615642ad85f7007a107c6558d1d005a525468d847b087232042c484ff1a4634849b894a48873014c1f4805d0ab2156c23d89a718fe32046fe84c1109e45940088439111d17de26a8d1f0df6174c1f4805d0ab634942c5869b083e3474a4a8d1b08f6269c2128cab187637f42fb84c2987700b42e9805309aa347c34d858b197e1bec1f4805d0ab2156c4d38dfd1902213c8b28011111e025c21c84471a35135637d814d0ba6082c3bd85590ab60fd425c84d506ba343c68b841f084a347490784cf243a15fc010835f088e346c23d8c7f18761bc40bb940b09f1343e2ac83f509aa344465f86fb0b1a51f46928317246132fe2ac8131025e347ca2d8d108e5700d466d46fb8e5632fc687814d0ab2344c68c84e9244e1bec6924d198ab2345c6df86fb84ea133c9078017003a15ec2ba86fb0481344e0a6820b0ef6156468c8d171a2636fa68cc14d04161dec2ac84e9244e3494689c3f509aa483c90e83590af63622687ccbf0e5605343bf820b040a1deca3e8dbf1a3e16946878d970fbb00ec02d82770fb9343ea3e84e51bda169419782750dc609043a780411bde338e236947e997f1cac0a6876d03fa08142e784df09b6138468b8dc91b82169444a8d97065e09d465086e3048215ec356874f1b46004c02082651af20c4c66881db251200240de8a6f0bb22aaa650c5a5065e1b9244ac5a509721dfc10582050ef600ec02d827706821f76262823f06b2052c910882b04c11cae90d8575241e168c395859f29551cae3958df709c237b2395c4e709b637ca368c02d22fd17560ed87530aa1174e2ad8d5524da343a2d6c13d02dd15a61a4838085bb0d6416e44c5865214d21a0c32f0a6901762d485b10b5e131465f805d1b3616c42d784c5197e0d041858d190a6a1cac6eb453584ee4ff2262c5cf19b616bc2d885691bae22546dc802f068232842d685670ad61564274831707fa20ec422884110c21f4c3e088a70ba6523c6d48131098a055c26381b7033e1f742ea86d10e5214d42a98dce8ba7156c6e545698b5e16c4689819119c622546dc802f06820c2c65085ad0ace15ac2b4947d0dc636a439484df02620ff441d8845107e21843e987c1114a13142638157033e1f7413585d30baa324c2d2823d055618d43148dd28fbb01e403a8213009e01343ee84fa9a27173c66d8ca380d6365a44ac5af0b6222546898ca31bae168c90d4ca38682173c18e8cda912b34dc2088341061616bc2d888951bae168c37286ad1afa0c4c6d34895868216bc395c31f1b4d0d062d783411b7210446aa46fb86f6099a2d5c32f04ea39da1a0c5af0b62376c1a084e909be375ca3e8da88683376c2d785b10ace156c1a0926d24f23444a478da9026248c21a0cddb006a159c6c285af0b620d046eb83fd1076049c2b585a91a3216ac93c8d7d0d5a0c94182801d04ea099a2d5c335069235f409782ea8683376c01a85af0b6236142d685ab0ace15ac93f86fb0baa343c01a83fd1082229c36b835f1942156c93682750e56225440992791afa0d04190834916151cae2ad926d0e56369a650c55b194649b46504ddb9a6e36126e5cd7d24da34426d4c55b1a3e49b46e54d9b8b9e336a6c2c5cf19b636146cbc14d243936166c2818f19c610946dc948f0b5e106c6e58d970262159c9184d998b4a0ca49764d978b5e16c426f84e11b7200f46eb4d859b0a082c3bd83590b5e16c42d4921d083634646c4c095242136162e785dd829a177265fc55b197e49b46554d138ab6365c9368d129a6f06446744d318afe15d43204d03814a0a9267dc7c1109d336e67485dd8bba336c0ec85590a9d336e1958cc899b3086c8a44cd5844e1624a254c9b827a0c9c991881c8bbb177419585590ab633246b68d6508ae46dc6ac4b759ab2115c6b645dd865633ec67485a11ad21dd43b68cd507d6326c66d8dcf1a6e506491182bf06620c9c196826b0eaa37dc6c28d9b0c7e19042c5869d0dfa19a42fb8b750bb9326e66a8451193652ec94c8d30993733542288c9b28323344667c41f19ad326e3ba876d0eaa33542288d690ab20cb46818ccf19c23334a4087350dfa336427f8c9a9a07168415f86410c124dc46984cd5a88e35a43ba876d0ab233546ed8da928320cc419687551bc6366439a86fd0a4e326a67dc32b0eea1db424c944719f6340c66a941906621d546c44d0389321dd43b6844b0892336c6e08d8925321d5267dcd03089633ea6c4c77f0eda) (ReplayFast.packedGroup 6 0x1b92a8bc6eb0e09543e3c6950eaa2b0e9c387873d8d8a1cf2a89c101042153fe3c986cb0a6e53faa88d285085a03c4206550f8a7a1572a86c4b52a17024409055098d961b1c5a44439842e157c44080c7235610e2a83c0a905494b6e900852090b7370442d8dca8fb7220406391ab25b5072639e87db039154163678008aa071b1c3628b109a1f126c6874aad955a1cfa39dc8bf116e1b1c39d55019a060a94054811ca9ff50042ae530b896a17b43475293a6164a4a97ec54b25f953f63c98564a9f7008400e81008e832ab43a054e78122539aa7cc17709f149369268562a35b46b42b04cfb99f601ca6eec09b1bb91cee39d875f0e0553de3c685390ac153d62a083bf29014fe61b493f8a9e70bbc90154f18f761e9296dc217075e4b6a8c7c79b231e0f72a77c7970ac953b63cb855ca9d70edca3f547780a651dc66954e98a7a2e92a73c0f509624a12a72c145042144be8978ec31d72114c75d54e3876e5202a70c1b30356134aa6fc7730ed61d5aa6ed147021543f687e8f0108aa437aa6dc8751b8137563b9876b1ba91f563c687d4a9b349b48e182d8a9af30442518a26a9ab28bc1b28a20987b324c63483691879534e1b58c34a9a32cd41b48b1ea99f20441a254cd93ea12844f854c9814e036aa62c28123a9317e24d8c5ea97706cc1cf54b580ce09923f2c5b1298a1f942ef4a5189362942a57c4a318bd52b636394010ac9508637690989ecf088ca104f539ea631fc7b354ab8f121b1c38154a3a9462e041b08b968f531ea46f454a386ca0dbc5bd54a18b62177aa3fc21d28fd4ffe9ff9495840e0472a40d267231a0f72a3fc79b25e60f72a3bc84700e545b60ce916ca897199425b52a38e2a4a8aa10c66701ea507e2588124a83b2db45d286c717455056127835aa817093c6cd53ff8ae615c43c0936b023a304c0798666a7f31bb438253e3a47215929efc1a707354f6e3108af6a7971bb46d053bb81e60b629d9c885115619ca6afcd5f171b4ecc1dc83a117194ece5c283ad17314e865748af7074e2b9a9c7c0a501b525be4b7815ca7131b3c3658baea6d707d4100811ca1ff438c87f84551e094d7e1ce93cd035e037a6afcb771abe2d9a99ec03701b54c8e11081daa6432bcc3138b52a5d7121c8d352cb96720ec459252bf96a60ef459a527f8d3a04bc176521b96720f1c53a520f86420e6a8f7c221023937d6097832a869315d42b883491bea007418451e78346052a8cec4e1295d45f62c69230a29351f49fc4b2187d62c828a0c31d283944ee3b9913aa27f160c89f4cf18b1633c2262c525098933e618f8cf8a1331e24a0f4dfb8b1e37ea7b1c4a3257d37de32694769bdf085c9ef47b389561eca6f6c21926411f561d687d4996b16ec65a4b3b842e2cea3eec21b0fb910e629584389bd316349484ddb87aa45f26ebc031277533b62c48cec9ba70abca0a4dcf81f64f8a6e5c0ed271137060d0933c8a5f08649b445038a5e140a6dfc3d32339328e0c08ca29b730eec97b4da9a86e52b26d3c2711bd1366e0be93fe9b2f1964a104d9589624baa6c4c21526d5361610b935e91930f9c46443dd8f360f726bec2852595332e01d8cca9af30af49e54d5581ea47ba691c4af271d34862ac91409a3f07d410081229a3b010c96a4d1b8a121112082c10502dd34662dd85bd0f090c9635683250dc90d0e37683429a2f166c1434d1385265092688c0a501421d6a687c563247e120a685c7970c424f6c9d04ccd8042005c08d81d701b1332e14291c4997f06a428e4cb58c0616542c24cab80c20842651c25506b511fe07584a308fd327e11080f1042131fe27184e91ec5092e2d8824a98774c241834c138ab603d4108481582ee1bc41b082e509f2205460d4b4387e2172c8d44b3b8a5615824d3c9a708d2114c84c49a7a116115c84249318c2602c42a5844491b339c414194190d1d225632e85848fbb03a425693b323ad1e0e3cd88d88ea31ab436f472b815e144422246fb814a0a9a2fbc76b0ee61d422d5c559182515a6325948689ab087c9a0808f019e03248a181988873067c21c44c5a4964b9c2af4439842e072a202c79327b10cae34e82ea85bb0af406d41578872173c66d814d05ba173c66d86fb029a0cac0ab947d0872174c6df8131112a32f401684051b2a45fc3de87cf02b60c646d1440599b611ec13a804119a205340fe82051b46076c0de8a768657055c21c8d5104d6474c16ec03d0b5648720abc2dd09aa055c20282730b1a10e42e78cdb0df600d409883fd108a1f4c19585690a6a13141858d750f06332a202c15706be135416e858d28fa10e43bf820b040a1dec2e78cdb0b4a053437d8035026210141fe88450fa61f742b4ccb9194a0c643c14405805e174c2c686fb08090cae098830f2461055e26a8d49032233a409886fb065609ac16e843902ae0c942b44157806a16341fe88450fa648c40ab8d4d037a0c4c66543418b4a0cbc11e432b85ba174c2c684390b9e0cac6668cdb06821bec01a840519490cae26a858d0872173c19580310df604c41fe88450fa617dc3958cb50a6a0c2c6c88783837a0572395c5cf19460caa2fbc5d300ba16342e7832b00621bec1fe883d113617842ef88450f8220ec26a81310d7610e41f4834104ea45fc64f85f70f22156c59d8b430c9613c4a5a93d88bef218435084c70e26))) (q (ReplayFast.packedGroup 6 0x3fda6dec0171b791f6e7af87daaa8f1a6c36b5545964e0e9453c4f898dba3e22a44c7730ed61d4c6ea8f898db6490a7b3c3a52bc925c6a688b5092831e5ca4448b1806a13a48f545f780a601447c445bb8b763d9cabb45bb8446023c1bf94e70b763d9c3c087730ef2551432f80f328164cac94291a70932109c119822b29be0a1c458852305a6487c1ce95e70db645248f685210bee250491245f7aa8a08ccaf386db23da08ac3bc940b1ece267c4ca89990bee25ca4a0c9710746250c49f9521220a25024b8c98d12e20da43c147db9596085c3ed5545a9ce023c1bf82232a8a556caa384270242317c1159562aa8f08acaa348b182d208aca9788b0aacb085c33d5547811e0dfc2dd82230ef208cc14395472aca56c4ab1936b251557b6226845f1fe557ae7c882b11fd9446e156911b1f3d57a63b9876b0ea6375436d8894abcf3d9ca93559daa8a12c4ace55e5833a363a3edc7db18f1578e11880268cf71e5c33d47db8f261f6aac1c143099d3d7eac18a8f07462afa33dc4a70c4a19ea7a8cf5f09ba3d42ab4c7730ef255a27b3c6031ece196caea55e18f320f8aaefc53f1d59577675786fd1d65576e8058ff508a24062aecc7990ced3d9e7b3867f0cfa196432b87810efe5764049936518be048464f9371253d57667b386310c6a19fc33e86590cae024c090823101be006caebd157253d46fe8df8f229ecf180c047837f0b763d9aaeac233045618f2ae8d4ed258b4b1433a52f3a5e6462a3edcb95159657443ed8c4caba71e5c33d55d18a7e2b2aae7d4bf0abd4bd610e879b25e9560e1dd83a51711522e1bc948aaa9b4914aa69202aac70664ac19562ab9b0a4c17b9244a9cb539418455b98cc622c436d95b88d7304fc35c48b18ee61dac3a98dd50db647b2410cd85104222c262dc3a118b552ae14993cca787129c9e14ac1a9560e9c1df8ac0a9572b7c1d28c5aa7eb52ac9fa54ad8dda0d943c994acab971e4c9f18404a83f276452651e5812a0a1a1c7c3050b06450a1a1c34303d60e3a8d6c21b235944a63628539225123368f28147119a11bc23590c2a47f372c91f941ea35b03048d654ab918a52aa02ac055049927664ec89db076628daae4c6210e7d571e1d583ad159d57161dc83ad189d27661d383bf13b1551e0be81872a8d570e45e94aaab83180c31c55bf981a0d9461c4c4b8e1a312aa7ec21b29f956f629d94e2ab771dcc3b582bf0ea556e630195b78c6e1612adac8b70e7156562538a48a5171e043bf9595251609a2a6ed4dd0ac556ce3b9958f0c6a375492148058f262012a6ac36f06d22ec29dec361178d287650e94d5149528769de836f06d228729ded3bd001156c60b49208ab5f1b1c3658a5cab17221caaf5587ab0e562aad6c40900d150f6009943cab5705940ed55a98756313a556c5411559569e1778dd0ab4b1d3ca3c55a38b3a18e2a72c7810efe0504a72559d87e25672206c5c30819568622a8f54ab3f1884614559d87e65514acdc0f509215626ac48c09189a0eac565559989f23192acbc0f100d156560319560ab27183415455918442034c08e549583ee5252833c01b002609548a28068a0730c4c81c503598f62b2c1d98c4c9e73419c79c83172069563e36d9228ab1b328c89f554b87420edc1dc8ac298bf07dcaa547d9894e317a0e2c7d90389551e0bd81892a8d562e54a83bf17795626ac48aab074a2feaac4c3b707422afaaa2c57d2a89561e1db83b9154155863c087730efe1dacab055858c16110aaa3c5bb2a8d560e3c0877f2b03028c050821093e312a424d89f0aaff004c00a8100aa3f028ca8f557d85ca306aab6c0ad042155869068268a56f450cab080268bef1bb40bb956d011e03cc942865f26564bac1bf8773046217dca97853702d2549c97e921f0652265c9019105130117de04780f3250a126432f932b25d61dcc8f6955b0db6037c2fb80a30a46153ca768521110612e495b556d8ed61dcc4c9956d23d916ee2dd85c5050d55ee10f816906fe48640ef808900fe4df2abcc1cd01bd55de25a9314a6cb07d49b2557585de480c0ff8358aae7182c8d3557189362642a0fc49b0abd4a8e9518b3aa5a303d4049941e8fb71f6c2b051ad8a7e4b426f7c541235a37baab7c65b2a6d4f7e17193dea2430104890556d8db61d4aab5c53f11b955a636d86b8aacf1b6c3aa4805a9fa1bac402556582fa0df4992881d0331558e0b580deaac3058c0cc551d86f65472aafc21b09461592aaed4250a9d556e1bf816909a9538e1b794e2aab310ac09046678af615fc333482390460f22aabc7730ed61d52aaac49b1b952c5617b8b14aaa746e411f803b02415546aa88a81074a2d9aaa8c3b707422a12aa7c35906ae06041325549896a5522aa6c1af0549552e1038124aa93190498a41c98a8e0722aa3c269050d55162c086668ddf06741d586eeaa87180c31d5541834e0bbc1cd553f8c1a340aa9cc7730ed654e2a9ec87711a954ee2dd85f4aa731d4ca9bc6030c7922563308894aa6b0bdc1cd5533951e0efc5d655318f121b14381552f8032008c06f552d878a2a1aa92c3792a4954ae1288068aa530cbc3a95525849e5492a67d4cf1179549e3b9876b0ea5549617983568d6f0fd435b8584aa470b4c1435521928e1612a8fc1d101bd54761799324a5f3104c97c551b8e2a068428255198d56) (q (ReplayFast.packedGroup 6 0x1cee3c7836f117620c439d882e898f1e343a043438d36131a172c36505ca1bb438795c31022206c1a14877883a4634af0486f90ee21ba331c3d90cc61e12b45d2430d25494610b9250835b06c40d65667806e599ab44c0ab08855a1e194839aad0b1e7436f56838d521aac65f48c583664cdc26888c4ad0306cc462c72707351c064628700acff07dc0ed566d8b2e1b7a9a7c3f30b3a59b20d6c1ad004d0f7e9a783deacfb101c3308494acf7080429056798e36148299bc1b3266d1c7e38f87230b0959de32c87ecaceb02bc22256738f3a1d4ab38c5091a3615fc266566f8086029c06c566d8c0e1612b35c5790c7959a618e8cf0accf029c01356658142029c3f656638d4a0baab30c01d04aa0c02b2fc2bb278d59760288d52acb701242d38242a72753bc9c984faacb31e5c2b156578e66163c314415f81da057a8c7c21d231d4cc63169330a42b02c490a4d93802e364a891d12304d15956b2a89fd018e275ab2ac0c101862a02b25c65b22c2592c16d5653a6120c0aa82c6c52a0959465a0964d08851abe35986af0f09593e9408b412c9b03dc3ad564b81ee0a9a353c6a90d4e1e12b24c213078e02fc0e547b784320ef43db564782ca05b4935564584320e8c3db52bd81da4af2042c223010a0344b0056438c6a1a3aadbc62f2b6d590632584a50ced58fe15d88a8ac7b011411d441d8f2e107269ac79306de34d42024dbf8bb21e44074919f0d3e36fab1dc791095a10744418885117e22ac37f96398ec619e220ec21b095a159203cc65909661e74110841c80ef01e40008076ac6b164c43d869d24ed171e2e38784aa135424b1a511389ae138c889563782ce05841ec926b042206949a6563580122d1c3678b54ac670dcc649552b80fe54aab18c3ad07723122b17c2190f6d58b60b481e282bf194c9bd815f059d50a61e9865328520b3a980c17d0331042610c9301021158ae35584cca26f3fd480c84e51e412e1e89b962b16da0e845c3562b876a0e8c5fc5137971e44dc6014f25aa523fe481684e91e4958a62728ff6ac4f15c42bc863a8f8f12943e3438f82f205f41c75625a0463fec26f8f26ac473fe481084df1e4956ae0fc820101a64c8cad5816d27d15886307843eac3f181431d52f38ee61d9c346485f8bce17b48d445ef843a4bca2f4c7730ece1a420afc85f100105662f485ef2351055e0ab8d68800b057c0028158ac3b0cbc73b561b874e29ca623c1bf03863c62562cac5188e0ecc631561994ea2ce41d98b2495bb0e9c56e56178f2e1e3463d56159ff63abc22a901099f3163c67c4dfb806237ea1c8c21d072144162929104a4270a64909558f8e2e563aa92c6f32a492c563938b14aa3b1bcca8e52fd8e364bf2a5ac5cb29694bae30592ea91971294465480f8452203a779cef32c0f581c22f8467089a3b5283dd07b2c2a117c2338eb8ac2b3af4236906aa0f741ec83784611d85584e7e98fcd08c23a7ab08c46b08ba3af2b07c03b2c05583622e844b1fe5582e4e089c5097626e2b04c60b087d581eb03844f08c2430ab03cedf08923ba22ddc0910b755736ae691eca4fb165431e51bf80b657ca772c4511dc93b662708ed8979b2f345ea83a515351b662c9803509d249f436c4f5f9d66118480f4ecd9ebe46fc7665605894e52fab01c5a1047d57a6232846b1fe954a6a948f2b09c63c6aa94c4e709ca3ffa497c67f024116ee2dd892f2a0312d40904b1d86d22c722ddc92f2a0254a44979501065e1dcc3b587550a4624bc2dd82232bd212640c8837b06be185c3b9864526d6047499182bb01c60e7467b94bf18f230d46378acb189a1e4c8b6c3d102ee45b2a5fc797297e53b2b00c0f30239573e2e28262ab3b1e5cae7554596320e9453855018446525408e924701de03c4079816b2b3a4ada967d2cf2bc14ffe1779244a7671e5c9d98562a77733dc59a4e2daa8a2cd270fce351fb209c47b74e0f9c5a09bc70f4e019c1e09bc7004f8d95d239e657a836915c916ee49785bb0c1a088c08e80f32a0116ee497949527fe16ec9dd959d044649240b1816b27d204722ddc92f0b7639e4af980f1265139e6497949526d61dcc3bf876b0ef2088c16b4e279f1a39e41378e269f1b09cc1368f8ca7ff4ffca94c7730ed654a2affc46d1c7157f67fd8453202157ee2ec95d0a5e34b3c97855d9843a085c53a52cfa59e5762afccb8f15160e945c3526fa4de4a02af7c4e309ae39ca9ffd537125e088c9ff55e9925e0482ab1c5932ac556ee2cf9536aac706f48ce4935a286491a497c773125e12d449a922918be0cbc1989246aab73f347ed84531fa154461b9836b16f524d649789350b764c2c8dc4935925e4dc425a867d0cb2195ca88492f8b761dcc3b59563125e034406580d32b761b6c8ab953b2ab61d5caf791bb065e0cc49dd959d2bd2561449a81170236153c3c087732292487c29055f78262137c91855ef8b76558cadd86db0ef20cbc19495ef264a4882addd5bb125d57be3bc85c523da553c1314935abde10b2497d5630b7646e2493c935124e0da449755f581e64a4aaf9c5c504c957c681984e91e51387601791ea9bab18dc6ea4e198d361a747284e17abe2385c70c84dd1c3957c6af884e909be39caaf8ce6b09c23992af7c4132bcf317c92455e59fa63f6c22f8fccaac73754aadc5bb24453d7e76684e109d2) (ReplayFast.packedGroup 6 0x5c3c4c8849f0b0615dc1f783f107e60fd410d97210a461b3c4cb933713020fe423f89a50f1a1c3c2b18881116e176c23e899f13261b7c362873908a642ea360c0c12d55176eb90852311e65c3c4c8849f043611fc4d2878d0ac621fc1fa83f30d9e265c99b898127e6267c375899488ff0fd41f986cf132e4cdc4c088cb0f3a348448a899f0f265bbc49d863508e35c7c9c043f9ae42148c479821b2e1e264424f80eb07f21d74240885926cd0fe6479970f1322127cb90852301d6086c42983f908ea185c36789971196158c43f888110b246ac240876308e226943ce972288e30fd41f993371302148cb55891522f2264c3b392890b9e230c4cf43f9ae1e264447980eb093e086cb90852310a61b3c4cb88cb11c60fbc1f983f50182245497e9179134a264c383878d0ac621fc4408859116e11fc24085b30c9e0fe42368ff287f319a41f283f307ea11c439c83f909ba1b14360888d21e6439c44c86850bb643c2367d7210a4623cc10d970f1322127c46580eb09fa10c4367861710a611d4061893b10af18d42a6485390a6215c42c888529261202367d70f132210c4b90852311e6086c24f83f329b65c9c2b1887f110a5c94321893b01863ba43678ec8ae4f1e4c4cf5725ae1e264443a8dc113020a4c16054db91e6086cb878991093e232c011801901b60364a6d9723ae3e4602b90d70f1322008c00c83f32e3a0364b8489970a4e10c4807571f884e4a22a6dc5272e1e26443c387670ac652ac43f94db13015c761f783f3068d5c6eb8489968d9f0acc9f041c982a61b3c0e448cb91e65c3c4c88999094a0fbc1f984b70f2e232c30b8bf2897b05d425e84f88e7f0ecc39f571984360444b8bc643110a1072b8ac0c119b15c3e332970eae2726043869711a66e265ab87c3f107e603fc24b570d8eae1dcc34644c584361312b85c659091d5c260d48c20ae0f150c29689c887230fbc1f9891907220d1ab82c3ef07e62332b78c5770b020fbc1f996f087235bf40d489b7034e2614100819b0aee008c2c083ef07e6264cb8288f701a624fc153852707460e444d390a912a24b0431e57058f36087438a97051352128c973570587e20fcc24b86650cb225443da89b8ae074f849a192b4adfb5bf4b7f8964ae0303fc3ac56ff843e05a40ef56fda62e5bf44de96ff0772264ab7fd6fd137a30844db83ef07e614a4b7f89a721515bfe1859418adfb0c2c2bb85830dca122c10f941903c15bee25386212b395be610f93ceaa970efca045417a812552ca0b56f7874e44a2b7ac74d0e8e1e12b79c79d1b855bc631e88ccaddf067429f83af018e4942b76c3a70e7d2b46293853f0a6e2b42259c0f50966048ab75c541042e30a2b74c53d0a6e2d22b73c6030c0a1e12687c0ed0ca6343aa89d5812a2551ee2b8947aadb3196cb6c56e58776278ab71cb3716520e9c5aa5035a3da1614304875a95bb2b4c63494f519292afe81a8add157e0efc62c4add874a2b7259ec4a316795b862548a26adbf307c5a050cb878a3142778c32f05024ff276ed0cb1e02432c77890cb08be3b72957c609255d5b162bf96c4adbb03d40778442adb7164c2c69080adb31e7434956d793de0da44f541b98572340a096c1b9025a0572b6ac7690ef21a4a006c385001a0a42957d2af054602a416f440d8cb21032b69c0f305bd5b4607a865909661fb2b67c2170a56158ab66c609057a1beab65c36b17d55b263ce9288a7ef12ac9fb528d82fa1a52126c69d06220932002d28d0009446e88d91f2ad8f1c941cf56c5852e237aa02c0530b5e0fb40158589044e02642ff888f0fc245943d784bd28095b0ea28846d1f755b062d2823ea49f1114b5f924e8a1f183c2878444ad7f485415a8440ad7b02ac2448440ad77099c3ff805f0eb55ae63d18dfcad6f11e46fe550986165422b5ac24f05bd5ace85584e921155ac6a8e837b0666169436f56af8a761e0ab56c21301821f2297bc3a525ed5aae0ce83b3039551962b99464ad53025404889e8a8135024aa595c715755a9e0ab86a6ad4b4c2418455cd8a8a1bba978c5750c71375625292f090f33754ae6485d818e363a283c4310e2a06846e0850710f207a442e8480a8371a6c098941aac733e3c7db83851f95044e11081de821b04340f4811290671e444188833117e22acb1c8704ad4707fc1cd48698ac213bc43488808f8f03ac3e352e78a4e10c4283c56325ce141a8b8c45322e15a869d48492ad3f09b41388704aa6b1c84a9a51ad895246b246cc8d9024157263c595c8a58b12b496291d685cb0eb4172569d8f26158aab6c2a1015255b2b4dc37323155a6632694858f2e10742569484a34b1e5c20e84ad2349142e28584cc9e7b3cf426f906eaa07540c58b4f5f9ebe3ffab4bc46508c63b7ab31c1372cc5442688496971fea11548055697889e11847f951099d523a8c2248ea6a197432c230846d2211432e86f8467219546fe3bc91bf06b55a563038444ad273f7c75084611fc95a463628c38988f117c62351198b2216342c99118a7af1654b478638993b4f5c5d5862719395a3e2bc85730be95a362c085770c71570e1788354a38b4df40ed4efda4861a32623c3f711ae118422e8efc85d7311c73e81c11d4109362d8833704de178444c9155024e093400582ea917701148e2482f8576580a40dc22701321e823a0c4a72cb1))))) (q (q (q (ReplayFast.packedGroup 6 0x264c0cd81f5042e157c441887f110221ac42c87b12356120c24095cd12c22654279817712e60244147814d038e1154275428daae2264409a8119129a149c2188dcb10b221fc4c9828d096a53b44cc428d87e60fd487384bb132904d609989a509e211fc4cb8135016a04641468999129a23cc29387dc89e304d405a828d133223cc08c894d0a461f7209ac28d133223cc08c894d026a148c3ee88f3026626941fa8699132e3484278469989fa04644a6828d133223cc29191d710fe46c48ed8289026626942a787b524e22602278c0c1122904d64798135043604644a6828d13321934b8286172ba50a36278828c8b6b0fcc1fa967889e323cc09a821b0d32148c2da8119129a1a84278923f132d13c609989a50c6a0464011858107e60fd499b84f08d4323cc09a821b023225341f983f51276030c9b497030f860a2c42c89811b965c4234cd71d0b6b23cc011801901b2264c1f98133134a4bf44cb8119129a086c09a828d0a5a48fa146c3f9132107c610d810e826707c4099828d122a148c294971a83e30fc41f98499026a23ccacd9570826b126425684a3133213244c841338266185c3c6828d122a04644a681350f1a04644a681f111e603a410d8563110a190c2da80b5021d07c60f885b58266185c3948119004616041f983f50a9a189c99b893b09e30aa416043f98cb20fcc1f883f8826b5c24b828997016a07c4479821b0fba158c4cc887f10b204d427841f182660a3448a80d30c4e24ea099c6c1133204cc24c84c92ae104ce3608999051a245408c894d02665c244cb84f103e2543a278c3f309924f944c841338e5204cc27e854c89930fc41f9970a83e321fc42c81359b9612bc4c841338a7a1e343508993026604d42b18881116e1ce4362899e826b1b044cc821b096a23ca099c28d122a265c4c983f307ea45e43b986c113321a8408c894d11c60fc4247899103e204cc10d950d11e504ce07686530a7a1e341e983e507de0fd42b18d0f10fe220442c8893116e12042da873908661a6436687e110ca04cc86384551dd904ce27884c9026604d43d841f182322534146891507e60fd48bc877307e2123c4c880ed0ca6264c3bb93371302008c2c082a90352156429e878d0d420f4c00f80b503ae07640f880d311e6544c10d81710ac630a443f88810f6221541c484771f62137c78741f19302046429e878d129a24ec1d881f08d831cfc29186c10e2604644a6864d297d1cfe334828d122a1ca4b8489970a525a34815471387e20fcc24c84a12b362642360c119129a1934479821b095a5672350c3f307ea1c3cb89428d8e520a34b4683f107e61a8432c83f9895e123a146c3f107f21a841468d5513311a8610b878d0a9204644a683f307ea2644ab8856310fe220442c91ab116e372c9bd8997266e2604b55845b0e7d0fe610b878d0a9206dc394802307de00641f983f511e6036425488cd0ac6154c440933723561b044c0428d823225341f883f30f6623cc0e4c4b12b350466b8788cb0232264448a89a5051a26640e483f913021c3c310849d2dd50fe60e481191196269414689992e1e264448a83f307ea4cdc468899683930fe44658119039225844d2891501e60ecc1e3898112764c6c14982d90ee60e64177822b24410a3608c83f91196269448a828d07660f1c4c092c312750a3646583f90232245410b92e3051226941f983f5051a20844c093372586265c49d870d260d0a36b8795708393232c08c891507ea0fcc1469337132e067c4d2870d0f1a0f1410b81c913250a3646581191302269448a970f2ae21f5208cc3f9004616041f983f502320a344cb93370d4226649718635054d1a86146899708fe1c6c1f983f50a4207d44c981190a464cdc4c088cb122a085c1fc85770b0219a43a0863d110246acae689610b761ff415e9382851b5c3c4c883f907e655c4218828d133212d4805428dae1e2644ab88119051a1d1c46589150a560fe40798583004a15dc2c080190cd2192c3cb863d0a0e260498d8293118216ec77482d8851b232c48a819f0a56085c08c86172e1e264447183f9058615dc2c083e507de0fc41f983f52ae210c49f290c121de439425a89990c7a192c3cb82ab2766141c973858d0b5e2604350871305261f8c7d687f90519046646589152e1e26441fc802307de00641f98217023224ec06f95710a7e3bcc25a89990c961894ace4119ae1e264424d88cb122a14fc1fc90bb13020fcc1fa81192702266432587970a0e265c38d85210ddf02449b24119ae1e264424d88cb122a14fc1fc90bb1302067410b80f3003e15f41f983f5096a266432587970e8222048d58507132e1c6c290899303ea1bbc4b085bb05be08ac1339383016a046446e814d051d42ee0798583004a15dc00c931b052616ec16c92451dd30904127830491970fe411088cb01a65804214931091970fe40798ee91196196cb5a92689dd30fe42bb858111964974910954907f2232c92e922104421e7425a934a919724ecb8789910aee16044cc88cb0c7a18941f992fd132e10c480948cbae1e26444cc893b0aee16041f983f5134a18ec3118fed20260ec44c093370862265a461d591085247d2429c643110a158a1a8c35104cd1d763c9855c8d9f1e4c3cb89ca8bb70fcc4d993e51391127e10d95d288ff0fcc1fa936088fb02fc75043f991e6) (ReplayFast.packedGroup 6 0x4ca241c4a9043653f4061937883d3149c933887f10ea37041fc812303d226a2238c4bb29f10b3637589b48343192c32689ab2e1e254a09ac507024604d44dc89c5220a270209ac13508e25c3c36781a10e2a5c3c36783cf0246149c253855d110e0b3444b864d12a244144a942cd8dd6254c3da88f883430f3c09183ef07e20fcc1fa89b712aa15f447d8537094e157407496990c9a086c3ee887f110a56748d888930c86116c23682cd0e2204448589405217d04d636783ef08f212dc0d08119026a192c24e8483136e255447d853704363d8c3ee959d016a21f20d0c6cf0342120c4db89c511f614dc24d855d043a3d8c442959d0c863752283c6cf039211c428386770232068424189b724c6247233bc6cf026a192c24189b7123a498c0994135938a255c24d81348a0f072423885070cee192c32989568cef1b3c1e78123090626dc4e289550a6e126ca76887f110e46c42be8897026648941c592b48afb1bac4df450781e604640e484710d9e068424189c5043a19ec46189428907149c24d850683431d8432589c5043a126c0d092e688e3048c4d489ad03d344144d5412387e626ec29b8471024615f44e584a729da21fc4408875116e07a44c689212b9219da0f4c57d07e60fd499b81e90a9a343a0f4c3f507e64cdc4e3857d1396129c4dd853729da21fc42c8483024611c4938828d136210c46e592fb12ba07a4149867b128d0a362ad88cb01ea16ec14649218afa272c25389bb0a6e53b443f8875024611c41f988210cef273c97e89c71b8207244d8457d824611c44dd853707e20fcc1fa8d551362126c33b89c7266e34844c689cf0f1a543c44088b70afa5bb4099457d88e212d409183f50cee271c69089cf0b0615dc2c083ef0afa0fcc30b86271de6034ca90467787e211c46aa89b10936048c11089bb0a6e13f433b854d0266499c43f88591b96257407984b52db223fe21581248cef0fc42388d5513620fcc33b412388e20fc41f988ff0a9e271c0918d55136219de25a93e48247248447f89c7033e19dc091821708e226ec29b85830aee16042be89cb0d9e129c3a0925111ba21fc445815310b220dc00485bb119604cc91789b11b72372ca90931b12b923fe33b8123124226ec29b83f307ea4cdc2da819b11fe1b3c903925091ff263433b8921042e11c44dd853707e235544d8849b240e4d1a33bc123124211c44dd853707e60fd40999267110246ac33b854f266e16d44c6922f03fe495ca40814d06be492233bc9bb0a6e048c2c085770b0615f449080c72a4204cc933888511561e6c05a83ef07e6478c0a386170c6a272c24186768247248410b8471137614dc1f883f307ea273c2ab94f71a1e21fc4408d5510ea46ac4d887d5138e4cdc610898d03ea0804b5580b5096a048a238c13311fe34ec23884a9137614dc10d855f110a264c4ae8eed139e1e343218881116e0fbc1f983f50a5e5bb44c693370a9a4dd2776c99312ba23fc69d84710b0215dc2c1857d2a4212a44dd85370436157c44288ab1dda04cc3cd93f7139618d46f44eed91fe264c4ae84a9137614dc10d855f110a190c2978132932704643cd970f136223fc69d84710b0215dc2c1857d2a4212a44dd85370436157c44288ab0c860fbc1f983f52c824f8491289cb016a0d1c6f48635139e15341d389929bd30fbc1f98ffd08aa404a69dc4a9137614dc10d855f110a190c061936912ba5c3c9f089b088e323fc69d847112b934ee25489bb0a6e086c2af88850c860fbc1f980e9021e11b422d8ff288e316042bb85830afa548447f8d3b1396185c6f48eed0f3a11c2776d70f136223fc25489bb0a6e086c2af887f10ea008c1f7801907e63ba42a689c7028e370406c94ab13193ba61f983f50a42471c28c4de98cb61d9c4cc92889a771e5c24184a9137614dc10d855f110a190c69d895d2e1e26c47b18dd588b64f8269dd4870c3e1e5c254821b0abe221432183ef07e20fcc3ee80e926b611b422d81111ec642c46fe91591bc1347e1f2821b132a4e52687c5830aee1b7c4e589bb07de0fd44e7968d0a86188488790db09ba445a614c5bb2da52cee2c68de90b5e4ab221cc3bb0871232e1f883f3119526963c98b3a921303ac07489172e1e24224cfc1191211212e2c5884b111126662138690932f1bac4e14995843646921eec3b906de0f724c9d337131926462a0922493031e343db918d2abd25ce047924692c34dac2148d1e880b10144e1494f8dd6246a4a6d267026524eeada8880922b0efc09948f38c963752471c6a50e25232e07a849690cb1e6433c485188aa4272410c3a70265201e25596ac8ff312a446e47e181821f723eac43123451f0e10287848e7f0cdcb31880722be0152389c1370d9b0e14176915122711b060d3839688770044428843a8d43552ca0b469982e612b49ad44f38f1a37ba278c5bb0ff913ae177835706aa1dc4b5144838c9a192c4d8970f12b901562dc805489031dc43a940258b0600940be837d049e22a492088ad03320a4c69d438f84361e6c2548565110a190c254821b07e20fbc2f9842d00d620e4264838f2db2477c4a7438fa3be26ca146c221004600649df838f279d04d6293885a826704d409981c987e20fcc0e44133826a04cc4d28119129a0f4c1f983f5132255c432980ed051a265c99b8d2108fe16d44c089150a46)) (q (ReplayFast.packedGroup 6 0x5c1c361453387e60fbc1a381350aee16041fa87b10a6e189cb11863d057a373492241a1826a068429986bd0f6314dc361c3ef07ea40b481084dd1ff11af61f7813507ea3b341f993370a9e19ee09186eb026a0fbc1f983f503b204cc0b4867b09763fdc80684551d5519ee4b484a7059914ce1fa83f3266e04d42c185770dca1b7c299871d080a12ec4bd9541123a153c2a28626880b0fbc1f983f51fee4034229902483430fd41f99337026a160c2bb84050e3a0684372853312f255044df852d0a9e189e1f783f30b6740ac8b8900e8a6715dc2c186e5026a16041f783f307ea18f4a388347057a49c492293ff121a37342a29622834310140d083f507e64cdc09a85330c2e26fc29696048a6704d409185330d9625e438e83f507e64cdc4b395410a9e122a299c3ef07e6405481984531ffd101609a81230b0615dc36f968d13860e46362862120650b361b794fe851b422c26e90a482eb1dc43aa4135809e261409a89bd02ea26e40918791051a24641fa83f3266e26dc47289a5094e21fc42c82cd12a2372c68f89a9039223da166c04f130a04d44de81751372048c3c8828d07ea0fcc99b854f059a26dc48c85332e1e04649b789a929c64f944b285bb096d0a36146813312a25c3c9d889a9127e0874325867a851b06dc1c88523094e157443f885907ea0fcc99b89b711ca372c68f89a9051a23da166d52f2de105d60278985026a26f438e83f507e64cdc2c185770f3a04cc0ba863524521d5c35d86e50a9e148c0918795009e261438e82cd2a8225dc933836928010f962dd869082eb048c099879507ea0fcc0278985266e26dc49f83e502ea24621f2c93f026604d44de83f507e6013c4c29337136e008c2c081a724e25bf415285232e1e26a4218804f130a048c1f98fe319ee0ed41b4896529e625da0bac19f0a660eec42e4135809e261409187890e5204d41fa83f3266e26dc298854d0722269444088b7122a4e6a09ac3f507e64cdc4db85310e520fbc30b854d119a0e4405a819f122a4942027c405059a04d409181750f12160c2bb804f0dbe14f43d886c30d7a189c43e853d1232239438783cf07ca0fc41f983f50c3a1ccc22f845308da543c43f8391212e424c76488751126076498985b31e82218c2b74627809e160c2bb86df026a05d40918789080a1ec429e891907de0fcc43e86170c42189c39989b9127e0e4483e90850a9a3b1c2268ee901a6421c3b388f7026637b4213928912a121f60998821adda4acc93347b18f620fbc41090908f631c3c1f986c910424272364c53d0892114c49d950e8ca343fc91990c508b63b82202c175024604cc0f4c70f043a5bda0bac04f1386048c4de8175220a27220bac04f137a04d4491864f07ea10140ba8123132e0f3c1f9917903d21dc44d987930936157443f888b112620dc329895f0232502cb4d89368c9f148cb849706880b013c09189bd080a272488289c2880b048c3c9804f12fe04d44918175132e26f447383cf07ca5c240f485231366126c2ae888310fe222c45f8893106e194c325864f0ca2257c08c836927f2101436486bf111e226cb4d85de83d3013c09a89232e12048c3c9852307e60fd48bc877302ea265c1e783f12e1e123c4af84990aba21fc44984af0c9a27320bac3f307ea1c1c38a9179139104d60ba83b302461e240ce8217155a37bc30b80b5026905d602781e90cee0f3c091899713921e4c4d292a310fe191443a8dc11366232c0ba46778a9215144de41e9836e013c2ab8c2102ea19dc0f483ef07e61bbe4d3909b211e114485441e98aee16041c7863882eb19dc0118019036e036409a8617009e048c0ce8793042e46b45568900826b013c0db85572e09013e0ba813508fe148c2da819b024607a4027813512c216d20bac04f026a11fc29185b504020fd469081230dde05d4481812300460064049936b01be04cc67b836f0456242a377c3f107e6126424d8491122d05d63c9855d1106221445f88ab02ea247c1c7c4b50ddd05d64a785d90e0a467c1b9899e809f04d423f852307ea3484091838f11d21e4c10d8561111620dc027969b0265013e1c783f5026a348447489090436048c3c9847f0a461584442864310fe12a447085b503360f3c1f2891b0f620444087804f016e02f40ba87b5a9e201d21c7c1350b6a08041f883f3071e126424887118952126c47a438f82460e3c09a847f0a4616d40cd8133042a0e94388814d24991c461d282150e22008c09a801907ea348406c847f0a4616d40cd871b0246160c2c087b510fa5bbca40934511da0dcc475907d28e248a4aea487d87de0fd40608e7e8f6b048c3da91ad11dd1ed61b794ea8e2304d42da819b024623dc3c991ad0cef0e9409945078dd654f4925449d87de0fcc1fa90c121a210c4241c4bb13550e3e3ca8132859b0b3409141e9826602d43ca83a51b1d04d609181350f3a07a44db87930906250c31a849d11f6086c1c784990aca21fc442888b10b2190c41b81332d3624cc2f984af251226b44aa937b0a5e116c6f4438f893a1ca409181330f2623ec26489ad2abe222c41b838f2d3624ca24ec63502461e4c2be89b7026614dc9338883117e12d4abb96431266173c1b9870489071e4c29b849d11f612a410d84830aca25544458119106e591224ec3f11aaa26b4099849b074604520f4c13503d2) (q (ReplayFast.packedGroup 6 0x6443c439f85f20e7a2dac019011e24d22c1c02f066e0154a2987ea8b0300d42c991408afb03d4a13457783b2029c98f44ef8cfe1a1c35344c9806a525a25fc4ad1445127601a9498890707e410081de88ff576cb068471a01e11247fc44399c3239643528e7285d70bac9324405876630320dfcecb214206fc7a143f98a42146c38d855687eb0fd41dc83b715ad0fd660e83bf15510fce53b8b2f29ea2d221f8cea71fe611b480943ef8f324b721c7c59307f90c8e10d84ad0f910b3610b95cc83cf14dc3c141cb8f3617ba0e4d2e10a3106863788470828f20e49a185b6826b0efc91241338c9a0462091c2890595046629e96fa82171e342b0404f8a7233da012c70b0e12223a011c6ed06ca54c200fc6eb097613e40f592ba803304d400f84050b0615dc36f811900321264264804f02460fbc1f983f5004a4cdc2a685db02161b1422490dc803f046400c84990992013c011858107e60fd43ce801f004a4cdc2a792710e22088409980d3054a4a5c07988fe82671e7424c80230b020fbc1f996070c6a0a94aac9296804b126c4c1401f88fe006400f81190932132409a849b135a0094224849c804b11fc08c80190932132424d89ad003e04d41f983f5090643ba00fc5370269006600c8025026a00642bb8583003e1b94099401f803204d400f802502670fcc1fa900d07e6137480a410b87de0fcc1fa90c121de137487d401f8032007c012c3ef07e63fca00fc01907e60fd480681350032137c19883f31e3d006609a85370232013c09183f307ea009499b87930aba22143218133021616d44c1801908aa0e3c9f088f080330fd41f99337009e348448782170b6a066c38d81230f26157444088552356156400f8119026a013c48792290d7618d4101879d0246008c2c080190552196c94487850b9e1ba491e4019823218d4011801905820e3c06c401f87ea0fcc99b890f003e0fbc00c893923ee54bc0638e9708ee0abc0e541338246013c1fa83f3004a4cdc3c9855d110222dc08c81350b0615dc1f786df1dd2263c38387670ee61b143648739219e185c213868c804b04641fc802482170fe408c4025823204d402781230b0615dc3c9855d110621c443588bf004a260c4d6810b0a9e1534099871d028e1aec372954112ea05de37683690e05051e38e9229028e1b2c4b1954112ea1bb423889aa828f0fbc1fa814709de05347664147804600641fa8455135612ec8818ef9096a036a085c1230f2604d42c1857707de042c36f89b30d8a1c3436490dc8217013c4c181190b0615dc38e879d02161b943aa410b8f3a1c7409987570c6a24f421c8917034e5bfa012c431004a25ec0918533026500960278431131204d409180250392042c2a781a10a99042e09187930aba221432188fb02ee250c0278989023204d42c1857700460fbc00c83f30216247406c80c1028e3b6c31a84dd0dbe40b2085c57d034e5bfc08541c9809e262408c81350246160c2bb81c903421b7c2a689c90d8a12d488341c9824615f408c813507de0fc42a7891d096a024421690c90b9e137491e41a18e3a15f4aa0810b82660b344b4402588620fc41fa81230afa1e4c2ae8883117e04641f7802511f612d40489101085a153c2e785f3097e1c12012c43107ea26fc09187930aba220c438857d09f2222c41b88850c8604641f781771286009405a845b08aa0c8c42b90d4804b079c0f7810b00d604cc297969b12aa0094499417781864f8208cc04f07e60fd40d0898b266e582c0d089c103421b3c08c813507ea0fcc027898b266e271429681230dd607240bb84990aba21cc441835f10e221ac27c84ed02e205340cfc429241105de09181350342013c4c583f507e64cdc4e2852d023207241f7817721a242fc86390d70a9a1d3c22690d482ef048c09a81a1009e262c1fa83f3266e2714296811903921bac0d385830aee067c37286df240653cc1928dcd12fa05dc09992b906d23cea0e4c6eb07ea0fcc99b89c50d8a1b2c4e6896b0e3a55044be847110da21fc4a6419f87e60fd487a8449220504660d083f507e6013c4c59337138a247c0cf81350a5a048c01183ef00321e4c91b854f10fe216443a811912ae55544d781c901b223f419180c11db6137c3fc411987ea0fcc99b89c52e1e04644d794e309361f549f2896b0872273425b85bb2636251225fc13302460d7c1b78373124e24940be95b0880b19dc2a1864f12450e468998ebe86470fbc1f983f521de434422a8ef6834304d402785830aee16041f783f307ea06841c8832308fe0d1c4c4852d0c4e1b0cb11900f204218f4b6686e51b9a12fc1558fe91f360c2c3898fc28723068409a804f0246160c2bb86df2d1a0e444c743238a46068409a804f07de0fd41918ecd080a153c33d89868a670da467b4405829a048c3c8804f07ea34842da890f033607d410084a711ba02d406088f1031e0472191c523024604d402785830aee0fd4372874f06463484487813324c233dc49c8373045624a2191c405026a013c4c484bb130d068609a81230aee0fbc1f983f5266e068429986bd06461d3c202854f277e04cc1928dcd06d23f347e884531e790c8e35e8533066a0fd41f99337026a048c2c183ef1d9a153c9df813306460da47ee8fd509ba3f3235ec53307ea0fcc99b854c8a670fd41f99337026a160c2bb85330dbe) (ReplayFast.packedGroup 6 0x25fc4e58b751be634fc6628dc9244e0fb409882270132174c96688c8988f25fc18582811de239dca278dc908da37fa02ecb2112fe01747788d7080bb1dd410289cd073a2c84185805d0092596c6239437195349cc1604c47936a35946d48ce080bb35a402e897f13960c2c5ba8df319c234fc6628dc9244e0fb4020941911920d246ff883b1a4a455466a8271275a1a5c19a830296eb25fc2d28324939b2c844bf89cb06162dd46238d710d5a3bc42d28157139a33244bf8ef104d60c2c65781571ad2017466d949d0ba6356404d83eb00620914107877f05be08943568d6102621e948af93ad066a0c14010965f299527361128cdb1ad2527473b8241139a005c1828335195e35846648d590ba6369c1f681311bb9311e5908d7106163096356941096eb01044bf830b0efe083c15c82431ce215cc13a82df03712c86590831f1a992c8669b897f92fe3522125c30b04960c4c4bf831516ea2c846a44b759a122dd42ee4b21936a359466d8191281a108c2138d0519e6117c67e424b85c608a44bf830b0eea0814590812f062e36441cd8db528fa3bc46d58cb90d4a00b46128d6902ae3bc465c805104e201744da8d6528fa36ac1f68ca1281a15fc6d880750f7233541258d2c984b26d46b285a5029a07f4102855905060904020946896eb010c6cf4b2199de25fc0c88d9092ff25fc5908b751a8a311c2cd8dcc96eb0c346a6497f96420c2c5ba8245184a311c654831106360d7c022877b04160d6c6be8775040a25fc6ba4ca986be2c841858c47008a30943bd820b16ea09141ad8d7d0eea08146da830d1b1a25fe09e91c9073a0a64013841912fd311e1af820b06162c846be81fd033130961af820b1642166c1858d7d03fa36925bac30b16422dd418e831b19de298c68a4c21802609925bacb21061634945318b751a112c8666d831d16422dd618c8db49643336c18783190616169437286ad1ae92ab618b946c94c7166c13c91cc939f0dac8bf49cd939a00d40178ca8939b33cc0168cbc9397010c2ee4005806a00124e4c55b29ad271e18b9634938b104c2e649c386e651d24e0c4a318b9254610e86eb12a126fe442864303e126f652b853914c526ee2bf85750c7926d64da8d5908a235444dd89b51ab21164225841f26e2335a4ddcb75136b511c4da49b98b3e18f22e9c05100a6174a4dbc0131a1926d62ac855b236e26d44db846308de333a4dbc9b519ba119420f8de6936b26d46e2846f19a126d6234846b19b926ce1ad835d06f60c1a4d8c53d0f0526be3ce90ea935b093ca928231046621e4480894c93571bc4a7c49a98f3a18d448c86908087166c02149a78d3a163c39985ff0dae22cc3f78127001926960d98727284a0e6c4bd9183266d267e05f93b4932f05f41ae499388de3ff24c7c659095e4cca4c6c4a90a7a04524c5c78b0c424fda3f0c53f0fc1262641a8987910e10724c2d1ab2c91260eac5880092ff082c107806880cb0194655497d8a7a1d024bdc0b10c260a924bcc3a325e925de217897581fe1994b50496b843e487c0ed496981fa009a4b3c1a90a965bfa4b2c3bb0229258e25394ea92c3086c894495f929e0a6c6ec858492bb087c0ff81db12af032406788ec92ab12b410d92b085bb029416e40438506473a005c0a70086036c68e859f0c0e190403c863c80030004005815a8987130c20149538b8216fc03480268f431c6c3a945ef8eda1dac12282e7042244940be88ed1a2209a22f2c0a32af1178e3868529112621fc0854349864209d41a482408b8f05842f745678bca159c2f145c38b86171a125d15504961e841618d828cef19dc0d0495186de4fd200cc0192069253e00c95b6929b00646124947803256e24a2c0192d89250e00c96668e3f006438f493f80323bf20d6c019035924f600c91c492730064b45493780324df249ac0192b55056600c815892670064b234929803258da493c0192671217e00c885e924b00649984923803224d2490c0191f11247e00c9488923b0064a45491b8032578a48cc0192b65245e00c939c922b0064833490f80324ada486c0192af5225600c889489ab006426a490b803232d2415c0191055242600c93e8920700649a64901803247b247fc019227523f600c932691f7006499748f9803249d247bc0192485237e00c88de91eb00648ff48f3803245aa478c01923511fc600c87f091df00648a248ed8032450a013c019004d161600c858491d72d04b5f96092c991a7e34f919e9067176441948e9825e1a7440748e78ee61a4a3e1c2030f8520863c7882089e7085c279467b8f1e19ea432c64d10c9239617396a691c312646234877843a21da465c0fb2a550e7e0d5839e8a171acc285489b8cb65ad243ec2192bc121e60bf95c290e71e6cb0b486f803249aa436c21b29b9218e379958c90bb1e3ca8a48578d5645223fcc22716411f56379913e8f930e84ae347b78b8a4a2a3d8c0fd2b591c4e3ca93f88e230ad4a6c470b9fce135c7ef41e786be079a384c4a903cd0c8e3cb83228dd31e342b246cf9f7e0e147cb46c98f1e1eda361c19d23590fbe1b985d907dd14c6387853108624c4a35ec21911e519ee1d3962e8cef21bc925464f8a82342a313c4a70a7e04522f7c0190446059c9a693e90192047a03dc019044617bc03d93e7265e4a822f7c01902424a14078932e8bb7)))) (q (q (ReplayFast.packedGroup 6 0x46c08b82109ddb07e4671828e9dd337ac2ee4ed187b2177416f8deb0b92099a765c37b26493b263bd82669d8f17743bd8deb04cd3a2e2728cb89d1332e427491109d0f1c842c24e8393ba290ca7a8a5c9d03290c52d8369146139fe52e8a2314b628c41728a3898ef149429c8c76937b26f4292852914b939ce56a94f5192d39b62508a4e9c33137c2748ef89bff050c9004df59d023a2c26e8e869be756847ac4def9d023a242298e829bd71bd4379858494a3129c528460f8c1e1772528c4a914a137a627484e721b5379e37b85dc9bcb4abc16d4de39956052a6efc14b10dd3776ad78a22837306e42b991b89bb716843204dd583f2081c67181989b9707ec10681249b9302a40804dc58ede1e043464dc1a4ee057238bc6410e2e16126dac185031a0842126c6fd0b1609326d8cca5188e19024e2c9c511e136ae37b8c469b534dac9914da5884e0482102c39d0e4a08126d1cb411de5367e057928086a317241a84d818f3a247c3464759896e104c3ac4d759b0235d26a8cd511da10d4e12282e7116a0d4c65285849b230c241994d8f8ae222426c6c3f90a9d0a7e14f8205846608126c1c1d703a208426becd7d077a0eec56b4d81877a5b926becc6d078e2b1a6bac9db078e293225fc4bf183135c615a84b69adb486c1dd83bd14f935a617a80269a8b18c43ce84ef0e86351217fc2ff0b0935963a486a69ac3125c25b4d5d8d4e1612675c0510b6233aa485c667121535660c381930421354637e8ed291ff23fc1ce4d4d8ef609a26a4c9b501b535163bd85848a0b24dc10844f58e621cdc7f741eb910621fc438887509ea13dc3af81eb0a0934fea518b6528ce2da269dc6531ec527fe50189ff06d2282a69bc1ad0a3934b605980269a4b1c7c28c4d1f8ed21de4348451f8eee147a68ec3e907da400a68cc8b50609345634d87f89a1f1c7c28f41b58e3606d2686c1af1a1706ac01345b9807e060c0c589b50b7203640e680589a1323f49e84d05846608ac3204bf397e633f6af6901308923ff20bfc17f029533ce1dd8c0c823f242408f4cef83f24cfa674c3d702fa08420d8c021036245dc2904ce382c605ac4374ce1844603cc1084723887a1c8cb3d849699bb0decad84cdb853a06bc9ab875a8b7326d401f890301b1151e2a385b899af53441b994d299a3018c02f8210999f0ae4a4846d184e61b42664c58b2299331601d96c090f7164c94847f789d221ec3fb838e9983041465ec1cd042132e665c8cbd1ec2138c7a74cbd89ae13647ab4cb99ea23d9265ac71d0ea932be05682109617110c220860f0a391ade0d9839d07362d0435b933680cb0d8c585800906d22c3a02ec05d00c9170e02e85c289df01742774cab80ba594a654c05d2a25329602e96e6993f0174b7c4c4780ba5bd261dc05d23e12dd602e956c955b0174b52466380ba198a4e5c05d2b05272602e8c3a9253017449449b580ba5602357c05d0d5d1a9e02e86a693330174891410580ba041247ec05d193d23ce02e8d18918f01746ed48b580ba4c223f8c05d279d050e02e81428fcf017447e478580ba4d8a02cc05d00b10b5e02e82d68eff0174463477b80ba48323bac05d11e51cf602e91868dab01743f845dd80ba1e12108c05d0421174e0d4854b262d16e63c4873c888f39b4731846b1c15002e053800b2501082e1b98cf682af162c10586d480bb111c02e84491ab2111c02e846108be511ca5b8cdc80bb111c0ab842b1ad21634214818f00b915662dc888c80bb33f402e95f71bca51f4a478deb12fe36021adc6a505d9083e2ba85f4841745a445a41fd8d3a0cdc6fa87e72cd1055e0ab820b0ef607f42ac85dd008a298c2cd824106b61dd402e820f084e17cc94285d28ab3055c90e41fd82ae082c0fe8199136a35942ac81690a9d1dd60ab8d488ba728746ae84ad1391156e1b98ac082af055c135828319b6111c6b4858d006a32bc2e9855b1ae21db62749459071d156e02e947d2bee3582223d4511aa10816a9a858482af156c3b684470efe336c6b489cb00ba07f4102832f2c3a055c0ed8cd11b46311c65e455b8eda2ab44e5855a8edb2ab43ba876d1331111e55687750eda111c4ccc041139a26622eac2b91ce1111e5568447198211b46524447955a2dd466e844708aa377a223caad1396111c2adc9b51aca1dd43b681fd040a15642ea44478ab2156c4e68ca1002a15fc2234c4784e206f45374b758efe336c671877f1ad2336c623855916ea04a42678d6096eb232442287d3006a01744da8d650ab22dd2623c03500ba26d46b285590262137c46488450fa62dd6a63815c96431a6c66a4aad9396488c4da94a51ac9273619793fa8eff108c3bf49998ea626d4a4f8d649037014c40d477f8efe272c190832f19d235446b88d4512ff164c55647a98af61b923bfc1fd0b36090402089cb040a076c3bf801722b639dc3ba820b0ef60e041ae87a9060e0e7415d8d511ada11b466447a9936a35943ba85590af61ab42fa92290aa11dfe107859b0482004c8ad877f0eda4c0c3ad82bb133248d2125c7a900a901761258b2100ba51f4a478d8c80bb01741258d4480bb2c844bf830b0eea08142ac855b139a0e7402e82830b3639dc1208015002e0104183949b0afe33846e4844708aa378a02ec9cd16420c2c02e80b516ea0124654965a96eb336c0188c471ad2) (q (ReplayFast.packedGroup 6 0x3d968a182109d1305141084e7985ce09b46564e6f85ee0e62705cd6b08da331a6a6c0f11a113496566836b15652bb67b8826f1fd52b1624d8ac51f9a117467b4ae595da2b92578cb2516320da45944aefa24a41b2576d619077e0e945954ae594fa586c53a48d9a3421e3e02d82bf2a190f7e10a878f07bd1126ad4800881271124049957685ff0a6c17f839a8127024c15f805a880b10145fb481fa1d2432422a8eee8f931f2486548058d5e349239dc8f720cd024ea8080930893016c2248381096a26a22e1c635234116ee2dd8e0b08a638422ddc46d08aa39ba2bec0ad05511126224835f00b612d4a86809129ce179c9b280d30aae4f4c15c88ff1fd24f4c2ab90190afa126c562457da7a633da259d1111d12495465c4449832e468a1d6c78d1276158a110d15923c6112203cc53d0a6e31b202dc05b096a08841118079011e4c040be83d7250a048407780f1007e12ca02dc4b5044201e4047805b044616ec94280ef01e233bc7b28d3e80f312d42dd903515d2016c03c8af506de2b8c0be83d704460884a86809100fa49244da8f6480f316ec81a8ae91cf2016e02d85f3206a16ec57a8ae9075a016e1108079011e0a1c25a805a8967240c79d405b84460884347928518be048402d85a101de34244484079896a01e481a85bb15ee2bd41108ae904460244986807d18be2bbc0778cef12a23424481910282b305642ee4221896a088213dc79d048a0b9c863422184420914173822300b612cc13d827d06fa4a149b2868f11ce03cc6a696f3133112ce11091ff04421a3c8fb80791b85016e12282e700b64d946684221896a088403c85f3044201e41af90350b761cea03cc0911b96088c03e950d00f21e7434788e726e2170a03cd6d1096615f403c92d68e772ba457a83ada06a16ec2e794e715d6087424d880515dd088625a82210be60eb481a85bb15ee2ba457a85bb206a2b8c4a88aee84430eb4110808f11b108861d690350b762b8c11083808a63087439d4221a06a16ec57b868f0c2e239c92e950d012202d46bc822126ca57641ce9220875b40d42dd837b06fe2b9457b90350b762bd4574835f043a5084576439f96ee3e145b442e383962ba2110d0350b7608842be8aeb24ba048462f868f11ce5b5409280cf1af251cc1ae890905c60e7c0a48ae722f20eb45788531103e462272fce5f2a5a2e62910caf715d229ac573878f27b91cee1dc873aa43b2bac90dc49b03954836284854ea40f4a341118cd119c209928ffc5c123ed43fe12282e704464d9487f51f7844612d4afa930ca3e31e743ab5035a3e209ac81a51f5808a0c9c11d51f3a6e210b28f8c09104d6468e25a91a2a3db0dc48bb8b96a3bf02bc22051c599a209928d4c5ed0b09469606480cf004d468e3479223024146361d98b84a30f1a9ca08517786da0dcc004517195220efc5d74d2f874a34ba7c2c3bf150105b60b2816d004d397e1dc83b71525388e7118e5f04da3e12711c27304de388a844c4e909c242228b5c16b02c6009a881cb6916ee53d45404b81aa222e5c1b38b80a15b05ac8ab508d848a098c3bdc2e70ef51cf62bc857f0dee1cf281fc53729d116ee15585bb2206168425a95529e8f42347a390ad12fe40fa8afcc49075e2b1a8acd0c923c63b6a28fc2030a3d45460ff80b311dd45368548aa7077a2aba8a4c3af154d0e561ca814506112a961d183bb1549451639392daa28706b4b3a40ed81da50a2238c47120314506232844b08ba3b5289fc2ef1d9544ee216929f01e24be289cc53f0a6e29da2e1c42d0b864a7a894c6a70dbd39ce7398c6aa24b584483c84611d7d0d8e1ea821082ff0bc40bf406586c60192881c4b522061a3a891c03f0209446e3628b2e94e329ec538836914e92b662928ad8a22f491c684963c99d709c46754c21847a08ec2b88c20a21f15c42bd86dea2070aac2dd9035a01e40d287fcce12525433e053851108812b0e8678ac315760ec456750af855e3a5a847c3d70b0a37ac45a954ea0834bd459c4f49a15e423c7a4897f208143ee11e823b0ae6005422150f5887e11042b98015047d0196032800906e65b2a591cb2316720da45aa50f38a7e1e0a878cfeb1c6e09c47b850efab623cea875cf8f1fb60abc7e550e79d3e3f6c1598fcaa177446caf591f29a13088c7b2924695870e8c1de8ac28b77426cabb94190b4212d40498dcb26ca317c02082ab1a1217cc85d85bb1b86575a86ed0291fae1bf481650cf87760f1c1d78c50a18f095c85250c59a4e0abc6b550bf9d5e0acc81750bba5a25b4411092d499e70f1c67950a9876a0f041e18acea14b18ac31888f11dd10f963ce83e48b771e742dd869292731e74318893899cb339403b509d8b1a16247fe509b8126540274ece9d2d863f1a849cdeb06b141f66f59324a0e716543204a61885633ba512ca250d8e2982833c6150b0940d625a955880fb01f498e500f8b3646e2806c7910e093ec605384969f37028c6da4f89830a3cea7b2c16b121d3d865668aa706ca2aca7acc11b0bcb00fc2f24e8787aa177439e8e869eaf1dc47ab4ebd9d7a41cc22c9078889311247734f578c2a37aa7a8c72729753d3e3ce868c9e7b17342c24f3b936a037a787c6a7275d3bf635792009df307ec106811c91cf1d9c47341018042040277bccd104c13bc658588cc9b1b01148a58d8c8237) (ReplayFast.packedGroup 6 0x2e047c6530ba7b62bca984c0c701862772983c451202547163bd91c488fb0eec23e52fb83b2037297cc4151ac14bc6b6b89f6a5cf09cc85f51eda2ee47b45b452e3892a03f498152e191e6161296fc64b16594b7606380c313a13a1e6f58e86a5a7016c06e52bba6e61612749c0c31c0f381c700ce0104e609b474951e98b825aea760c02f00e13a3e2d291b89c0f3b0470382711d1d44960a08308a18f431c93650db808a08fa85ec83707c141ae32695d29e7b05141ce4ee582820c1a739c6252641170e2e1912520d5342e44a848e957f12b44fb439b87320e6c14e8d0a91af2b9455f88d70bb2322a56cc53b0a722b62645d2bb189e0ecc63e43f5ab4e342c1cb43c587ea0f14601463b8afe18ea470cc8b15ae31b41d98c48848f30d459a824717b1235e5728abf0bb22b0240fc8d711c2207a645cad7077e0e9462a481fad2e436c2338eda8d171a2c8f495848443088440f8ee521792b7648082e1052e37ac79e49c19382290a52acc8b094212b452a43f39ce62b742ec83f2a3bf06b48ef50e98f062e3a54cc64d0c962a627d9d1011f6643a44719050a59b182c2c28407087d0f7e6018bf9183a2aa4350870f0a820f7a961cb8f077e2a2a5a4c9f31692263459752bb95822b32772c46b1dc94a3e0ff967e8927124c9364cb999723f62945c1ad0a4144ce6a78ce71ade1fdc6a14f578ef23d5a75dc3070cce2722645ca670946322a744cf191fde0c5c7dc4df3806a4a3a5cec49b173905060a08e88997319c47ed4b0b9e323f7c7f787f71f7112ce2598cb909ce2c2a1c8d13307224a2c2288eba9bdf37bc6f9845b08da3d3221fc60b087d4ae62ab89929e473c6c26b8f22a4d30efc97a4363828a05041b183029d63182c22249939d623a8c4c98ff89d6349a4234846b1d6149a681591b388da3ab27a9cb4107e349a41f84c7f9ea631fc8d9460f8cce1a9a305c60b0c1d4ade56984ad13b94ad62b996dca56727a42568b12a5474a8c79252b199ee300a951c5091d994a8678e9009063e3f8294bc509099d47de8fb8035006639f285eced708b242f2949c4a9094e27d2948c4a729ad304624d8c10a4af303c2508c188cc75194ad1434f8cc60d3c16b4ea7a4ae281a227d2911d4e113c7584ea788ce113475352919d52402c22d901c889f113c809528ba2663ae263fcf5318fe139488a4ee987ae3ba2696c9371a593d6e8508eef037a3d6a6d1d3c91b4549deb409214a4d349a49c58eb0a4eb2d04160526988a649a2403c791100d49ce2148beca4d7143c2ee526988b63a8a932c54b03c516069328ffb20623c9c2c08fc499670e4c6598308a2f70a5c8bd40b181620b02932c26f1eda3dcc78385811f05497679084e7203d495e2568ba0a4ab4854b409454a4a33fbc78c84e91fbd49369008ecc841f15ec10752499fba3c5c2748fcca48f2cbc5a483bf14ed490e91e923f04de589291fcf071ee6137c7bd523d9f9a3c5c26f8fd4a4670524a188299004d2b5e55e8ad7074e2b1a917ccf7148518ee2ba863aa44f47cc7f24b3da99a2cf425694cca443225424a51ff92020b7a8fbcea300623c6a8f9cea91e4206f48d151e38bb23f628d9d0e109ce43628d1cff51f7e407c3fb8f20a343155c79251898ae259aa8bdc25d0b0945666f58926a2870dcc64451418afe4bc2890d4b50b961c42888cfff202a115475950a98de61bd449293ea935b3f4474f84551f9907f618e81fc86f30de44d649b382fa26ca4d3c315134d127626f849c9253087c494422189320882552caa52aa1397e8548e5e954b0ed4552490b8cfa242a3fbc0350fed05de3ca81768b0313a42c049458ae625124e3c4e9138d35560228d549cf339e46a34e6f8e4239ba881c2b922411c8e15c91b283730ae40dc465d8cba1c8a66dc0f719b533861ec8ce099bb05f466e50ff8f2648da465c4a525bd0e560bd88ca811b1ad41ca4083811a020c01350d78c6218ac2c2477b848a1dea21dc3eb0875432e270941a9a6b087469a47e584e21f92863c4932969426e94091089387128c0e5492f8c66249447b85cc8f1f561488444b5a2e22e5a17fc1ab05fd024e4e18c3306d631aa03dcb4909e629da02dc4b5012605f402d950d0f1e24bc03d801d213618b431982bd1bd64b8c1ae94b5260602448f9509b812605f43c7892f0d1e347c992835d0b82065c87f507588d24062833c7930f1a31f281ac8ef06b13a2e481938c903f207c110d14104411e3e25a878e9aab0c9ca61857504812c2e26d8e8b21ad1e3e3c7868f00b601ec0498021028a54340be822308460f5c60980d302920bf42f688f7135e155c5858bf297db2fb475892d31d512fb65f68ff508da40725f6c46708c23ff258ec01b04c90f1663683c5158d2bbe9028520925f024c1eb805b02fa088c047837d033255dc31686331bd641f46cd8ca3027a095c47d807b124a24bc34388b491ff00243ae887f10b223fc1b48bed26f62ec247fcc0126f62ed246cd17b0c51170e8928aef08ca3ae2049c0932aee016c15f909b01250f965a38b1d165d024e02d85c30126034431a84b526160f9412045c3aa0210ac02d85c3012723fc25a809300ca016ca8680cb11b2088c215807d18be3422562c45320e90bfe17f839c91ff12d402d950d11b20ae406980930846179c215841926ca3f2c7e98d5511fe2b127c2d1a717e5))) (q (ReplayFast.packedGroup 6 0x4c042798d3128e237fc69d4d75ab7e31f269dc2871d9a156a692cca708de087c6778a71036e13cc6988fd91f9a3c5c2c6849d1bfe3f52538c4f3050e29c25a4cb491be930ce5f78c3306ca31aa5a4ce191db23b8258ac16102ce073c4378db494e329c4237896b160305a4b1e4a7188de087c0ec9209260205e453880650a9a44742578b1523723a3c2ba8d9094e311bc0ec8cef223a1264279805b1c3e45847ed8fcd095e114c69d468b956e29c22adc09307c911be2378d250c6218ac9a5855b09e635d45a4805b08de3494318862b269618d42ad868b09e60a1c5c083471c4e1264257867f1682593c7008b009c4f1e74473956712712d262378d250c6218ac9a5855b09e62d246bac28700c92d26279828708de1e742798b49095e47625a4c46f1a4a18d42a7855b00b618c4315934b17021a2c2798b152c964d4c7009338962b509458a8b411691349627982871a4935b610d89da8a9315240324d2589e611bc2ad8d8100ca4fac9874b4983665a0417a914495d7367490f96868ab713cc143846f0d16156cb098aeb0c6a016c74f84af25ba484a575c68b2c26104c575906905812bae279846f0f3a1a3432c868b15d52c8e53a80c113dd156e2798e1e8a9342a4987446f8a9213cc143805b0ab62d242378d250c2e18b4319934b25e22c8c538853d0f1a576406088d315e2436c9b14d2588de2d242ad84f3050e1a2c02d866927d64c3c9788b2314e214f406085571db63a4477d8e0d26c6163416187e488df2d2424c854909e61a2c2578fcf0d1611ba5a4c55b09e60a1c345805b2daa4c3cb0992f1164629c429e84a90182155c777455b8a9213cc143868b1c0e39e470f93131c4e0aec3168633269601942ad93571cde50943b887670aa624bc96683468a9313cc345805b1a4a12646ba82870a9235b483d855716924cbc8204d759d26349427982870d1639e470393130aae389c343867f1b8635d42d092ff2252490474382ef23ea3dc470095f89c4f11b47134e939a4a13cc3458f6e9a4b13cc143868b00b65b54b09930f1a4935d61438ab71f1a0baa692cb811ada388c2ab83e51aea14dc7674ab79a4a0dcc1b38ab69aeb2e0497880bf14e111be2ab846e8a9329ac57b854920bd35b66b68e931ae9417e5358af715d20efc08a499f8436267a345c68b09e60a1c911468b89e64d8434584f320be1e74b86505f99de487c27982870d16016c881868f22c24bcc9f5839d261e417c2ad9362a0bf387c572905f20c54d8e02d8499095e2c026e2c0a11b894476279868e8d17016c06e84f30d1644749b0c05b263e02840518dc59b8a36d295dc0a11b691a2e27992d30d16447631a85568d17447405385570f3a1a2c975868ca23b016c683921f0aae153c3ce87a10e36330c29044f3884e13ca821cd0722393d2e3c993e30dff1e4c37f4bef8012300c1b48bee9e5f3d2c18e83111e5d3d2e7a5830f20851e163c2931725754d360548db4a1b70a4c8cb507fa6c233fa571cae915ea0dbc57149a9887a153a48fc8f10ea513ce2f984f2903f1e7448f86908b873a847f281071c6d13ce279936320fe4d3403289a919fe207c15d91970bce2494737855b0b85207e279936320fe4d340328cff1352155c40f507f8b36436c279915b17da1a0c33e8ca712d63b0c2f390d720fd4d8eb0984f3816a403c91182b9262226a49a685e926ae4d84af2855b15ca29c45918af1033a13ca2adc55b1ee14d860b49344a6af0e741cc8327243d4d3698786f30b7a249468f534b9bd64c3a847c0651a8d170e31686830b2a19f402d85e70aae423c2e192f114e2030429f84a91ddd4d1e9968b3097472b944708ac106e60dacb484b7d96fa2e8c1b48b8e99ff05a44b5455b9582156c1b58d2519fe30e29a2c0d5019a4d0e4769208a67f14ec67b533993e22c02657c0a9195d0b866ea82e0a5771e1495d53379f9a3a7c2358fd6a663109c5f6532f8a863ab289ec489042124ee89e842f2e01042e3c6893b02154c9e4e984a3151147d626891f509654c8e7f78fed0e623fa27b8cf7104da38da990c21b02153ec60508fb0a55f181c8844e878c123a1c9574fcf8c6a387c143805b1f9a3a7c15d919708aa34ea7b7c4af08262bae70f828700b619a47e68e351ede3f6474f8fcf0b1a00aca3b87e5058611540618aeaa25f4a9489782870d1e12bc24c93eb1b8a387c02d8723232e556c21780a708861dfc69d515183b24c7a897c4272bc9383e4f789d1077e27e2700ce011c460ab47074ebf8ee2249a69dcebf13621e344f78aff1a762cb283fc6410c0e155c1104f6b840e4542707ce0f04e609b47b54ec3916a1a9c1994ebf93f22ce425481ca88df11bc75f846b08da41fa75fcec308d23afa83dc0c3018e4bd44ed5069a0f644bc2578b4095d72bd457089e520d22baa98ec1e31b3a122a90eca870182280a837d3cd284a5882796c57504852b1618a831f1e59115e837845708d22b1283bc7710b9941be837907f08a241da909d21d15d141b667b8b2ea0d31e4c69d4d69a42635a41cc4b0194e24bc489c95d90182157c8a381f127c203a45804457a0da115c8344eb9936a0362237d06f20da11bc75c531b820e3b12832c6a72cd9417e82f846920c94c5e14d8584a62738e41368f72a623010495348d98b2223641fe4c8b836e0012560cac119153e3602296029703) (q (ReplayFast.packedGroup 6 0xaec1234ab9986230e41d28ab8979b311c1a34b31a38e3a2c2ab4a99a42a472a123c2bf048d24d606680d5004d1e163a187490db6253a331c60f0dc9098629b907a848f198c130949526d63be41af8191032a08ac1bd932919c2304c77b832f126a4ca4077936b292a338409084990c2e4a043c281cb068e148c477824715963c1c0de8e8c91df52fcae8864d11dd29ce4d58b3091df2f6c2ec8afe8f0b0d1c7f78fdf1e3213a4641466391de0984090949526d63be41af8191032a33848698c130aae168424c866328f64504ae08bcd0f3e1e1426684050966343a477c261024252549b58ef9096223bc650874919c2183a477c26126d6434c47743a1874229ca477c19104c20484258936b23f618bc24c94950c2e0d7c9948ce12dba0d1c291854f07f23dbc54c88ee9adb300c62483ab158d2a66ac49103297e085c54c4d0fa8fe2b4442d4bcd8b4251eca1785571a1d1c2e6f5899684c3098419782610b3a185ca0686e50d5647748cf835f093212dc15a819103c60bac5e696230e16440c10e8d6c979b2f3489e50d1a40a517c2bd8d0ea0ab51fc6014f5fa88210b2426d1211ebd127e27284e31099098624f82612d260c8419691f306be3f3e8b0911284c3127c19685a104c25704a1791cb14ae212e2ab834684c30d7c24f832d096e0ad42098499046e0c8411586170c5e49141308f2510963f3c52b928f00d224dc8694fcf9e4a153c95181cb2222508cb0a84e91c723dcc75182711645212e3a687470ef60dec13142618e5211e4185835f10962f3452b928f032a0dec9c6893d226209840344bcd94722f3410d81cb20d631a2425cfef1fd638dc7dc8fe10d3a014c4254f5d84ea470279acf5d1e6a0c7c82a4f5d86260c547ae4f5f91be15ec3884dbf878a101435984b2893f0d7c0c88dbf1ede3b3430b8fcf093e3d7c8b0922f0b860c7c8898f20893f3b3424c84b7056a072c5218c69093e2f526dfc5a11b7e4344a179108a1a336fc0c8924506be43440db81e32346148c88950d191de562425391f29b7f06442d08dbf0c7250bcae088492396295c2ab840505d62c2a6dfc4b7056a12640c8861706be18bc9228dbf0e8e1d348685207a8460c7c88850d18b42434411682750c2e0d7c0c481950f6224f447791f5a206072c8f6c2171ad923be7448fef1e323f7c27488eea1a309041c080131bd63ba4af989969b7f078c1758f251b7e4344585435d9ba20d728e5d3a9096d467e8b092d920314586af48ea308ba3aa289ecea11fbe11ac7f4512f9c2a38e471987f71c9144763508d4a9bbf0b6410082071bbd320600c8a57840207e40ed46bd9902295c63386bd191d1ae616d88df05b21de43b9886f027a1ae288ac86f0eb5242648493289ae302ac94047c9856a1f2411184b68f9358046b846a187aa101620294090d421f22250c4a1095a2902130d4b504c2573c02f8496880b1a842029408912f193444b4a5594aa1b1c64451138952129c67b8a4892d303e44b4510d894e5622883c1411559440eac481cb2ba619345da8bcb07562a5a0bac76902e944069038997932e0e0287bd26f2691253e3bd894ea1b71cac89e50d98aae471c869c191271943465e695890c9a4342428c8511da507560ea81cf0421434651c90d1076e0eac624485b98ce2f54624885b18b943465698ac704324b3a51cca4313ba0e9451c4d95948629741df89dc9907148c6ca906d19ee320c63587d92bf54306ab48900a0d3288c6018bb718320864834480780122aa45118bb7100e306284bc0c111b923be85490968d6b1ad49e6435d91de0d72296c52d0ced42ae88990aa94fb411c7d490d111c643022a1c5450a8629f2855d0d309b24382732d11521b21374886428d851a42aa60bd5ef1cca13647354529983a14a460b50858a4e305a22cc45908d64212864d63118da0e8462a50a98a7e2aa2611c5250a72308a84bcc030f06126425f91cb24ad1acea12945b07320e5c35994e0a0f75acc7a250698c9a4b3a82fc5d90ce93bee86c8efb08aa43da820c5d9233d3dc6880910709ba432264cc4ad19312cbe5978f711689320e634921b19053f3e6018c191ee3129c0e54f6f9ede516a53bd2b714ed3dbea1291909ecb50949824f41a5662c4c4f48af9093f193424f4eef90aa11da770c0c102190d8e1b183049db3181c2448f649b7f2edc5548c190fc2288a53bcad515a62ad454d89dd1b7e29da749d6951d23153c1104e87895a3252713c4a72dc1389651e83a513c12b8e8f68ae29c330bbc89f87710731380612282e703ae07446688d3a9beb240c9044dc583a6352269dc1d703a232a20dac24505ce098c1308ef70ef6006c00e81b494e324dc6da471f961a29bc1d28b0e8a9309bc1398e2489e71c7c290446f89e611bc538828720fe15242378a7120fe13cc1438d3b02ce44bc31982409b235424a8180089a7729c42378d25a68a25aa538c4f314e23494143963c9a4b11bc4b58a7109e63642538ca7108de13cc0b4896b1a7618c46924d3b94e213cc6c04c3f88a63d0426f9096986730cc5f7836f06c230fa692c287237129c6538846f1a763492538c46f1a4a059c538911d1b8a087c89a81e1225a24dc20980689b8b3494279846f02ce016c0e68dc501b536461438e709a4b11bc90c8a7188de29c46928d3b82d25122692ca711a4a11bc653821f19de) (ReplayFast.packedGroup 6 0xb5616a95068c73506431c46778a6e4212296c52d0cee14dc5c38bef20a919de4268677039600241b4897917d121365f792b090970df49804805894e12a450446398202512431c46cfa9861b9c0be8c9e8c73040497f938d1376080c31f81e30e9a02544b5837d0b4218f4a9b8db10af21bda296cb6716de2db45b8852d16c9116626983071d9a2e1c5854101a5661164080821f20fe05a401d8081057e24f22e2c6fd19911166959845889b31b3c7f244598b8a450408082ab0c2e168415f82bb0c7250bcae08605279a1fb40b094c3240245e42a6912d08b2472c52888e309b11dd684f8d0f06364442389c24505ce1dd235cc3d9162918deb5c883a8b8b4acc31b81010b8a0afc15d87130fda0114a2886b88fdb087c692922b21f21fa604585db8102009a2e2c1010c6e18bc2ed8e27057e0aec93887131a4a520c2e2907d213e12a450e4713812a513a2edd45102020aec93882bf0c6e18bc30b87130fd202544b585d30b8a41f42ed85230a6e2fbc99b47e982021c4c11682bb24e20afc317809512d605840c285c5206e12dc2138969050e091417381d51b6a555c89891ca8e27513ca418d248bb700242ed8bef143a19dc10d83690e25176e83487830ced17160b08167043e530c8e4886307ae06940f08ce90e9a03e475d42e1843628820dac7ed1e69040695981010b420aec0da8e77289e520c17089d90c2e23ba170c2b505c212dc42641b5857e16840da942f28a2212a0dac1b5046e0aec15f8101256618bc2ed87290666168430b945109a2278c766855b07ae37ac70c934b2a3a1fa412288f50f26171462382eb256e2a6c4ee8df715a5176e39492b3036a0aec15f85a102020ad42ed82e1096e2944199945109a2278c80f8fe520363b3437e8c528fd3314c56a8c930c4e31aa3e4d1fb06110b8691a820f11bd06d615f85a1036a50bca53884a836b529c15d8327248a18bc0a68237057e168408092b302c6063c0c2818d20fa0b843e481b51a8e3a7c7e6846b135a584c7eb90db096d06d630b868b0ab6151440281b51c46381c98980c11c4a335c2ec84612ba106d613181b50af61d3490087e904e640a23e4c5f5246a54ec2df842723f229447bc8ff520023efc71f8fd30b0709b42c142e18f920b84426c84d085923be0048e271e82444c10588ef1811201e29f9714900b1a2c578819d10090b8691a953b05c12016949897125e21e5c84b4459ab8250bc8e587ec85b344348fa410185760b649598101045627641eb92b3294e06348219185045e08b4082914b02de0804010813d0faa4c9483e83970ee218bc303840515de155c8e08ad105190b6615d822b25660404b1f80090c2e08bc11682d9100e455c7928ecd0aae1344317907c85b308b415f822f294e444c0b7813d0276490483e839714c618bc3038557080a11647eb410184564acc30b8095020233bc15f82bb28a20b6440289d9a12a2762402cbb110090b6604a87c905b2094415a827904a64a7a5d8ce270012287410d871306d23d8496c8bb48e272ec48358bf08203025411592b3230a529c8218185031a08bc15d822d02de04f409d83970d72040438984b7084e0a1c12282692ac20b9ca3d85c9188e3b62389d037221a170c50e8fca8203410ca5391850c2e444c38985cf050e0914a2082692ac20b9c216947b0b92311c0808ed99db20d1a35cc7c9056a1ae49368a630859354625b8a511fa51c4e0048e270eba220c45f95d117e21c4c6044c17956a2b541b48ac68817305c3f4425988160964034491d82fa21466f5891c88b321446a886fd08b23bea797cf2f1e7119ce3c88672a1830dcc1b58a2ea1470114082509f9f963f7418a8fb6a12b425479583191fdd425618d831d1e31278e185833309a23f2c7ee8e9f1e2e3f348fb95631fa927667e58fdd063e3c5a402cfcb1fba3a7c78b8fcd09d252ca35ed0c10eb513fea0f89d9147e0e944f144d9a142428c84a909f09b213fc35e4661880e198424740b3834a02ca28fc57b0a3e201296cc7e1181149769e6955c9e6b294479a42d385a65582783c2711e0d0fd692e9018878b0f142e18e8284bf39bc1fa825f0b094b3e4b488950fd94b3680f87352031070e5288d5a837f070c0df52b3a8a2091a33bcbf7180e2fac33b8c04a50f390c0838eaca1a3517c0d490d09ac314e4434482b84a220aa471c7ed14a2407c7df900b202e3e5c18a88e2881f103c6b0526f9f92409c7d088e3202938967128a4aa4af342c528521b9d4211847ef470b8e160e0252aca552521091e0cb8246a427129c2548a66a3f325a424a51f387aa0c028eecffb1e4e40c44bf8fc48943128452451c1878a343a890c969128612427e7cd071285091e7e7824722424f5a0e1c1c103863a127e7c2bf048e36947e751a380264a9a499c93314ad4586213919e9f9f0afc12391210b2a0d7c943953b0b7a109c8cf8c471f9e356a89ed6df28a944861418246a22714dc854503b90de0b627a1cf79203609c471f4f359e6a3d0c85183172075440e29c902ca07b2d542a08a7a9e8b26fc2ae4f37a07a40b47a283151e6d40f6816831f062e40f2869c7930e0542463f08b0682034614082810102dd343e7508fdf08aa3f8a428c851212115f60f091f90af933867fb8fff09b23fe2249c4930859176e2ed936e99070ad490a97009873588c26d9628848f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dea175ce0304e23a3215ec0f90c7e03e4b018015095e4a041a380f92c0600540098b30837f0f9c1f490b0836b115422340f981f218d417583d9036a16740df82bd0dca35943329451096e1aac3a790f706b90af631786352ba906fe0da80f90a321674175851d07b218d40df86e500ca35943328d50837f06d407c85190b3a18bc175851d0c6a1d3c3c286db128e307c8ff88df2ca212dc528820119c60af4b7f81be85d706d407c85190a3a0bac04a87490c6a1d3c2ce82bf045651443729161050e148412284b711ca121c1a3451d8e921d0c317859d20fa4d2c356894e85d703e431a8519036a1d3c15f91d303c60bac3458fd71e2e514453b84e51f99146607c8635256509a63bd826889ff3edc7e583131e2d0bfe01082ff0551102e47088d72c4903e607c9479036903e60da840b01f217cc341867d20ca51441ec83d70ffe13ce215846e81f306d407c86e286bb0afc11040f9845603e20f0c7890e7103e60da86e3036a474c0da840b28a2167436f951d0d5250d4887862d09e610a40c9841b0116484415d9223073639bc2ab851903c213fc1ae8e9301f2365a27fcaed2c462382279c46f048a0b9c2ce86df221e13bc648842d0576470c960440b88161b8c0da440b865e06d21aecae513e24282130d10f286a13ca0f0c53f0fd106d60da8635020106d608081e1085610a44738425036a18b415d8d05244608dc0c7819701021fb41998d690aae134425993d311c23fa20f0c10106ba179c492867d0d0a06d43168d0524460aeca8e8e6f084647a4237835f065a4364b16826127a60782130c4ff04c23a0a1aec1b5020218b4682922305760d7428e942528a2153420586e713d627cc4f789f913ee4bc4376821d2131102e080862d036a341415d851d284a153435994512446102c373d62d15a207842579349068d102e2a69451137a3fa4b168d950966102c732832d04e64cda319cfcd1f1e3f447ee8fd52db6345228ec35d020218b40da8d05244614742ab93d3149e12642578fe911c213fc560902d0f262e8c36281cb18c6314455c8acf18e603ac8b6451d836a04043168d0524462ec483f435d836a08dc15d81010c5a18cc6f5851d05de097c1ae451d836a04043168d05244618cc373892e8a33147469b8519015e348c2214a4f9fd2078427f492f925e155ca2893d305d63fa47928ad6925f0cb4193907c8dcf33740da43c5893612a452741e1a50e40620dad45103c2040431992ed03c206d40c882bb244643645d88dbf196506d61e28d250aae0aec6df81b4878b0784a4142fd82c21c4a0f0d451057e040404a81e105fa1b9c1af90d917623c941e246e79a4a0aec15f85571b7e5a4a17ec0950be610b4b6a8191030a08b4143944324da019c2e582bb056a249429091630faa0bf407c8a7102dd0786080867f0d0e17cc20f841303c20df40c88cc906be0aec13a911d1a5a22d449787710dcd34b62ab8dbf1a5a0e643b88721125d34b62ab861704c20f7e2ab83df27a63cda664c2bf176306443bad0d903c5078620f8101095e19fc34380950be618b4319828705760afc66481e10fda487c2ab8dbf0eea13447b284b315a230cc83147758aae36fc30b83971e5e09845d841e1850e332412282e7057e0aec116818d030a07842ab81051ae20d1a0f0c77503c244c41a347758cba091417381d51ae21dd44d680092c2a1bf48884cc9a0fa095c1a94cc1a04213748164cb3a7a63fa25d8cbb1193314dc29e8c1c837f3af40df868a851b2b941464c91885a52d42374b0d961a2c5c1d38b0e98a7078c89681651a59308e2928539193114a6611852897df149c29e8c90976330745fc882118050a7e1eb829e971b18ac6a245c584de17125b2d43d1f9d269e5a0906e8faf02b4659460d855e269a1e1c3c317190b5630682d48d331e5c34c472784261f5a261c3e909850a7e3ce90a4840b0a7c10246b78e4e1ada59dc03f198123a618b88e8962b0fa459d4aed95da3f2a577c1b3228924e649c868e95b342ac814463b8c76587c3cf8de68fd32b64a15439b83b643e44b581a50fd10bde17b839a8fbf03ac3ef4ad58a562d3a260c4c1095a39b255ed0d10aea481255dcd7d2585298e1d18abc93c70b7c4bccde50402480a47ac93703c10ea61e08aa507522aea1e1c3b507520f0c62846e7860a3cf418141bf837e3d6a32ec13d0dce1ad418045219ebe0a1a0dac9d922263fa20b5d1bf29c904060da810102d616843f99223255e18f20dac10102d63e3425b8413083e040431f816b231226ec2d088f5244618f4a9b80170c0e48048e5865d14ae153c1a3416b836a040404a816b0a4205a4a5380dd255e5752290c37f0c7e46244dd8333243e1684aea945109a24aac47886070a4225e406e8e9092f325ac66e863882d712dc4f1816b02c625a44bc49e3812a0dfc67789798b425754a9b860723950d667b5835891df2a1c547887713a5238e0608a068c73364c06e927106110b662549594856f072c63541b58202512408092ff0c7204044dd8617036a1684121965b002e493415b41b5812a26ec31f8617036a0d7c1be85a104ea18f495588df11c6212416c8e88836b26ec31f8cef243e1684121863d2a6e4aac00b860723f6472c18381b491c70c14181814523f521365528bf722922da215bcaa916da288c60c8c032612084c3cc83bb056d) (ReplayFast.packedGroup 6 0x109c150c22305420a1c968926d06c6049403e8c5f085a03bc684965a86c703cc150804101be029c0528223050e09141738f3b030a05f40ff841f022e12649688363046611441948857072e0fe42a78ad10c1e588c671460f86063f5cb118c9088a30d8c02080df014e088c12282e71e7605f40ff8dbd00b6114419984d10f920fe42a7848b09662e945cd8ba115162e7c55d88d088a3010406f80a7044609141738f3b02fa07fc6de805b066613443e483f91d9a153c2458d7d06050d8e02080df014e088c12282e71e7605f40ff9491112215c42ba89991bfe336c1fc89d90a590c0e7f48fdf08a23f8a150c0f3044606241be837f0082596ca0c9491112215c42b9857525a244ec1118499022e0d8c6de8f3b01be469c90082030ede0f543bb83f90a9e2b44296875314ee36b214fc3b716d903ce0798303292a088c08e828f81e203bc88b40f38446047407980ef26d60a3ca8382a10c22483c111811d01e60a3c18193a2851f06441af805b02420c0c2138223023a03d407880ef09324dac307830b051e1fcc190832f072e2bbcb0185a10c7e4a0400b8729053e0d1a577d0bb19c6264c1f8920d1d99183e1818223023a4dacb2d92ff047608f400b85730aea4804b6e83f90a9e2332181c223023a03cc18195070ae6183c111811d01e203bca4a81991a124dfa307c223023a0c0c07995070ae615fc07793c712f60a8407a936b06fe596c121801715de48042a78ef08aa354149c48b768a3314ec29c8a928607088c08e80f501e203bc090949526d6107c18181991a120114a24937f229615ccb6e8d8d1de10c0e090841f0446047407a80f301de3be402d819106fa0dfc181863f137646242d092810dee54dc5e6430386be048420f936b1df2016c1818ca10dc61aac307874b1de10c0e9b5851909a215441808303170f005c79645518aa23bc228cd36b072e42ec09084990a3221345c38aa5245a53fc3768b7a8a333a2428c4c4198da31041b48c9690cf219c8b346678286199a691d225161d34662b8929e9a2b02bc2214cf3848a0b9c980921f1331145e28b844499c757e466446679bfe199c77e45498a9239d41368f8a8f5315c43d44cc9a5ea2e3a648d15f0776305a2a8c9a523f61542628c87311b90ba67ef82e91c6d1fa64f882e90fd2391a608d11917e243842c790de97e316242c590e294531dbc514439f9cbe0e7a56bc53d15ad2ec61b0836f18850f7ea338bf085d33b0401782e8873f0f7c1cf4ba3863a51aa5cecb8507562a1a31bc63711911eb62c987ac87530ea44264b319eae3b2a595c36f27852b7e8b883bd07762b7a56bc53f155d2b3e2538c108f9318fc4dd92ab0f912b062538b9c95731ddc3a947d787aa352c46b8d66828308440a087d694ef10146e88e5e8c77550cb13863a94e33bbc4404a4f93ea18844fc49f19ffe3e4c7dd860d1ff9278e103814b12d1271642f92f2937f40ac8d98ff892f33fa47f684691fbd0be6b40942505f20bec5a08aee929f3f7c7f6846d1d41251e0208240925f09c4818492587460ef459548e588ba3ff23ffd0af1dbd1fb63a99077123d1fa67148e371c921834719478f9ea60b023c4ce5708d2394a370ce691cc6116c704459d8e9e040228fc0dd03ae3522277c24f183d12863c18c0287bf33cc8a6402987be16743c4802901f21b821efc0290201088625084ad295d00a601483df0cfe1e24110879d131e18c407c88910486005484d43df8f1200a4110879d131e18c42f980f90d261e3c3f483df28922244121801525021d5465084ef0a3e078c5688d628fd309d4014478f805217cc110879d0d2612643c4898f0c6218ac07c940d0e8e3ba413a94491122090c00a801725021cf44f1954d0f1e481c744478f8a5a343c2a5884c8e7b47cc68c43df8ee21dcc4e288e6844303e41ef87670d0e1e2469885a1112219041218607002e08842a691c725b50f7e0c880f91a621e249d780290c2e0d7c2d088910c82090c00b837d0e7a0c1490090d9176212cc1ef478986fe00a23c2d64f0c0e50fc221474981ba00fc6e246e7937e53f2316c4e309ae409a223ccf716d1103667b8a20853f47dc29189bb231218f490082670c0e111a014c029081a0a7c31680f925fe1d3c36d9189269e11fa370c9bb0dc91036080829f805210342ce829f0ef2196c33e88f70d5a065c21686e1296a265a370c40d053e03e4301859d1242190214fc40d005203e4373829f0b3a34c437046e7881a00a4373879d0db61a4c2f390d68dcf103407c851d8b3a34c436f440d832e03e4014851d0cb219f421686e70819147628e862d00520a7e3ce86930bce0a7c1c0451d832e18b428e885f08320644911862d0f3a00a41af80f90eaa148cb018321002a489c84d970b2d2a4a8c254922e8a3b18b43ce80290a391b9e00d89b70f1d18b601480f90c5a488c5d8462d81ba155c8cf451d885a03e43498659081a006c4db909a8a3351fc5b442bd81f218fa014d22300520af407c89bb231204043a7934f068d00a615e8429084e12bc33f86310c561e741af80f92c064bfc19091cf0026005400b8029065e4a0428c834706161ca429187470a3a42342238efd1a9e331c22a8d56888f3b34223906c8a3b0f6476489791da11466318862b0f3a0f5c6f58db1068d111e68796152222508c2c582eb037a44bc8ce835d84e2)) (q (ReplayFast.packedGroup 6 0x1792065c08700f613540228161019624240bd91a4810f0dfc043807b0446048403e92d101a651446c7929e819701ec0b0816701963d6448440cb80f6034c484408783120644209807b010a033c08d87d7126d02166d4807b812201ec6e5807b05ce091404880df00b6109c0428ca7050e3be415f91d306c5021603d841f084e037c02d8247010e02141b1408781be016c20f8247010e01ec3bb876f04561d5c35093d31b59021e03d809104120b9c12284132b2e109c1eb80df010e0a1c06880cb1a12423a068c0911df201ea043c5570a9e01ec20f876f01be016c1238087010a1e82043c05b083e109c12381910122082417382450826565c3be87810b9a08343b78203265602d447d822f0492052c2658ca1123d01eea28812501be0474043807b01a20244065892311da088ca73807d1a12041208ec07b2a1504168e692a91a3101ee06f8125010e0244111805b084e104c258811d0196034408b88ed12460414487821100f6565a131c7930f2e2d4203dc19b029a041405a849905560afc15c91d30c2208e403d826309160a348d391b70a2a21243338cb2851b2cc422b8ab70126151462842638336153c2ab85110a1a1e8459886bd0f0e098c2d4828d2ad62ada146d6390c6501ee0cd80b50542122c03d854305d2150c8d391b70a2a212414642e99662115c43988dd0d150a860cd85230a9e155c28887a116621e1cab58a750d161e0a0dac5bb0dc104760da8091044612c4092808726d6047415080ef19de0114a41914b1de106d60488125036a0a86111811d292a03bc6a641b5824a021c048822326d6047467791cd256a3632092d451024906b656a8a7a824b0494048936501be0624111812500b6091c0438211035a5a3c1c841ad8312088c10880f11826037c092805b048e02442d541258962109c02d80df048e06240c8835f010e088c04281b506420f9417c811702360ae40d690cf25d6122c3fe879f024906b619080df046e0214258842700b6091c0c8835f04460ba40d6848b0f3e0a84092c12509660fcc8ee41ad80b6037c12384272232064404881030a9e14340d6804b1d9a1fa2174c0df010a016c123842722320c8411b819106be3d1c7a482e909160fcc24f907a85d30244081854f0a1a06b402582e887cb037c0438085036a0c84258842700b6091c0c4819104463f7c28d811702360ae41f2848b0f3e1144150c75b0ee60e641504451824a12cc4f843e58322016c06f82471fbe153c2868ecd13e102164e6808507c906d611181b50a36045c04389470aea37fc2588573234e037c15c81890236016c1238427223212640c8835f0a42114415c851324ba3b34307452180b6037c12386ef032202441118087128e15d46ff80df0572034402d82470206153c289925d035a3b940258f4905d330fc174451b8962037c17cc05b048e1e3a0dac05b01be091c0c48191010e088c0da81170236251c15c85751bfe3f7c1af82f908a3122c6df42f98a46144c92e8cf71d9a35b20dac05b01be091c048822326d6047416080ef09622d0406f80910446580402d8247119a021c1c084b11682153c2ab83f905f21e8426882a90ed215e48804087a8a2024406f822325a206d403e80e10b6a14842f8930d01de317c684808719de16b48a5936500b609e43ec86e32822198c2bf874b2dba146c2284857a0a241e41868fb28fb3024462f8355261a33bc9b2822301c2016c42b8acf0fb2427a42bd0371fa630cc29b8f711b1a10bc47f47d9959e2cac3ec45218a424a7c12b82868b6b037c02d92b30b69206e91c900c8f930fdc5f945b5836a0a0ca288091044601f498692d10b574a7c2bc8391adba2fca0dac0df044608ac2d5822d036a032c08b91230b6906d606f85ab045a02444848129265603bc11593410b5a452c9b5841f0826088c968826b0556040c3e48d8d07f23bc41c88ad10576215c40d81b51c19206e03b87b90fde206c74c8eb51dce52f4767481b805e0f9c22a90e510363eb242bd08b208e0c3453e47c981be4cac11192d11ae249d22d5c0df0122062420987c90b5623ec3ebc2752b2d16ae0c487c90236045c06f80d100b6107c123819106be08ac24c822325a200740d585ab0286477c2a78ad10dde588c30747c981be016c20f824704464b443c747c39fa6406c1378f7880f7491c03d4695866e2c6228bc487015e145c3e1466791ae2b644704611808a0c9c082460f839635b22a4cf271e0e3852289c5130a9d0f9619789cd194216943d480130afe1ab4132870a8543235c63f88e0851f3e748188fc51ff640bc79384e90c19049610182010ccd037e04880de81e73c647f384df1fbd037e11182a10c1e037c0928c5f051d037e079811709320a848dc8571201e0104307822307ca4f4406f80a319d2099c5c08e1f05c50f960798117054246e42ba85730ae2403c73880410c1e088c1f28e7929ce37fc06f91a721de028c0be869507f2153c70f8549012614ec55b43e581e6045c15091b90aea15cc020860f0446016ca738dbd01be469c90080a307f233a42a78ad11fae0f944b8868b24c24b7cab2460f81e6088c0c4860f1b96010479d460f83120a84079822300b6109c02092231d1e3cec1b1c76f0eee1d4c3eb42a181e6088c1508363024a317c07780f119de34246e34471807e3e22150c28305411146568847086c7) (q (ReplayFast.packedGroup 6 0x13c22a2c0df034609f4160854b242a08b440b827d034614562138ef28a2708ac06f427d8b2e037c2f581a30a2628a406680d504fe087c04a890d11da1b949d396830d561ab49df8543004e145413e871304a233ca28ac0cd01aa23b42a1802701a6466c04a890d05561ec425b8a510506145433b8fe51fa60c347df454382c2479a28ac09511da243410f92191bea2cec213841900be0e543d8945d14a2215c850451381be07640e8874b019a03542f5859704fe08ac13c8283050a333c37293a703ca1aac3568ddf194e1b544f188ed1b05068e07c80d30122369206fc51501a603e40d1827f0a8605a406f41a384fe108c28a80d50a8615142cb80cd084e5a3ca9d85f50a2610ac20c92170346077c0fc84951f09151651481d9139a10ac65344818ed212022a1c51504fe4664b47919b084614862138bf28a2b166c28a451b809603e228ac42b0a2a4a3c52b827f043e482464f922b21f217d491a820f0b7a254c4d98237070114663a5874511e617d228ac1692551144e3a587450d4e4b821a4c0d522ad09fea2885130f3a217c91485ed0bce17cc28a85852b1e1ab4953931125da004c94785190e1609fc981834927011466849826708dd145632a8427135d144e42f92290be6474a288c5e92ce505fe37b84cd02fd0be614182f8834708040d1895289e3087c2be44d58f5216946ae44cb89161d5c3d485a511e112c679984531e61127e2138286893b33843168cc088af25a46da44519cae392c3998e58876b0edc1da80ee87db0fb459044319e3a127480143e58b42488ca0c804108620f94b668609014a1c7417b8c2901b50bde128825305ee1612218c0410b4210c4688863f00b6036a218c65b2a850f9602094190b4213c46c9956f22290ea621888ca81df0ea454380ef1506072c1b48a9081df2a44543804b13a6086c1f28a930dd2222c41b887f236203bc547969b07ba29ac540837d08a229fc074867b150a38642758289048a0b22228c37d049e226c43c8eed011221ba1f2ca8707ca29ac0e5837315211056315863110a10f960778a8f150e072c1af9351110a190c3ce804b13a60f9454883691506105453f883900d617cc346827b050d10565488a8706de0da45408379150503be22b84151522012c4e9821b29de2214455887f0cd22a1c47780ef06be0dbc1b48a81150611440be849f10ca58ec33a8a7f0d76185ca0a8dd90ed21bd448f449f950a2a1c1b48a8306de2a041e691b10f2e012c4e986f906f229fc32691db0716224a22bca910096274c10d94ef111620dc535969b150d1056548804b13a6086ca77888b106e2a4c20a8a8107ba2a1a20aca931522012c4e9821b29de2214455841514d6188482f4415882a2a0c5498a910096274c10d94ef110222dc5458519150e2174542845186f6012c4e9821b120e241434c84eb049e29fa20aca931522012c4e9821b29de220c45f8a8b0d8a05dc54343f38d3a04bc6e043e59522105402593271512274c075821b07ca0fcc087441588f20ea454884150096274a20aca890cca29fc07486e71512199453f80e90cb22a3c3c886450ef2086c54694fd2d32220c43f888526b6174443891b10c8629ac2db8111048a014401580751b361ee454187a308064cb21f9c7930c8a3d8c54594fd10fe46c410d86450ef214dc22d959d150e2a3c10581cb06d2196c5358a8314fe2ff46cd43e58c862214a7e43a9894e12a4547805b13a50d5e1ab86ad0b090e462ff829086c711fca39919e86a3174436943498d02461a181d14702190be613c828508dd0a9647682a485d3059c0b08027126e4d32152c2a7054a21bc64f42a1862e49fa146c05b0051088eb2d8028838f18d4123414b8402278a092c41f0051047e22a8e3c823b084c06081c682374d1c58d411799a20d42089ce732615041622283f082073acc2368ffe81eb2b7c63e83c7159903c63388cea81df4bd454340e1a51e2dd494787f081a3072c5cb40cfaa662e52065caa507522e7442640c98e6a13d4819408fa0561ccc8164085a31a2e6203ec58f0b1240c203dce052d86395a025c08500f601f40b4804b07ae51848474085811e012c10482e7048a01ec03e8161010a4694acb80c9082a372a064c08f00960b9c1228287032201f2042c08f010901f6048804b00f6080c9c680d300fa02d40db8dcb083e0924747913280fb01ec0258203271a034c10481b712e60dfc05a945129220924899404b8096024403d80d101a60324067822312ae37d449190ef01e22cea025c04b00fa01ec06880d3201d01f60c481910096109c048807b01a2034c064822300b617c41bf837d01c24d9403e92d102264694a1680cb0c761e7c2a68bf3134a1424ac28de28197152c8db8bf31216032a068c0d12a15037e107941081a3109c025c0910095021e13a8e70809701ec111808701a2012a043c07b0446012c0b4808512ae037a025c223009601ec4ae81988097012c04380ef250a03d4078807b01a6514468c955281df012c09040df822e2cea025c1910095021603d91ef26d603bc0788e8a8097107c042811700f612c404382230826062461d8c9f1b06068c0d491b513964694025959700f6034c06480cf02063a3c91191b9069212cc2c38573054e1fa418140cb937646246d5408780f6088c04380cb2bce03460b381610b8e047c0bd88fd01a6) (ReplayFast.packedGroup 6 0x36a39ec3210df61f5ca28832f065a3cac3ea873d1d9a183239ed4511e563c2c78884dd0e791fa6a1c857f28dd1f66792860d1e2611a478547d7865a0c8478a473d8e7a3c5237dc2b90c2649dc37d455987d215623eac32d1e311df6196877d1e311f1e36b927b11911df619682b30efa39f43d0c04b0e451df61968f19055e3c223bbce5d055e38aa3a4ce1b1cae39ec3fb8e6881c3295c07042cf8c9a0b3a39ec60d1e11126e560805b09351c56055896908851c4e80884531ff64044226841f20351b56097869d29191b3e2a5945a8d9b0c7c097869d0d991a660928b3a88e3049423841178efa045a32fc1690d9d0d363bc834c87cb0afc1f2454382f2150a32ec58d17e10b7602582dc837f0fac0df403f807e035c0e981251979184610e804b23d9178e01b91208b731e342f1459f8096279227ac31d2951134e14c82c0899702d4436449f8436043c3c98852893b4b7407780c113c9103e0488ef8871b46c4164434b8b3e35ea084c7990211050ea1c85090afe5af42698ccd02850d2604880f885f30be43474323824a00fc0ec86108387340467340c9884611ba023c04703860372047d3230192023a0e2c469260d070e0b487230386011c6ce94190996076424581d3039a596c09281c5042225e41d886c106961a620e2c047024a081c3a441c3831e132c0e981cd008e4dfc73881251a2e334495d8902827b3ee47f783111f95011e0c88047041a08ac8214047808e0834115812505fa16e414380df0dc5011e32f820d0456103c15f80b503863f2c7f68fef027a3ee4188804703b2122c7f484f51456309c6068bbd09561e646f64047807e0ae410681c3027a0c8c7f78fcb1f720c447c8822f0456103c05a814d02de04fc7f381c509ba011c7ef41c597f2288c6018c1915520e343cc962f04320712191c22b0da904f6106822b057204f401f83228387083411582b9007e070c09e83238b5a033432e873d0645070e106822b05721b543ab820d04560afc0e18bf918060e9c1d28c1d1552076424541c38eae0834117822b05720afc1a48f9f20663f1c3bb8715070a070c5ff873520550d263ab820d04560ae415f82ab06923e847e48385093a122c2bb81c324dd12762028bff03b21cdc81643498eae0834117822b081e0ae43998715080a28ac5ff8c2703b20d2424e84ab027e063c26c8713093d1c56106822b057e122c0ec87148f1f12dc5f9465f841a08ac3c7457d8cbe15f23c7d043024a07340e980cd120601741ca425f9092097c275420d832208323bfcfc5205e3e743069030841b0834193803f027a0ae46aa89470aea0c140b7873d807e03349e682fd1d7d083601f820d254e05a4265d31f024a02847cd420d841a474c20782b9057e049405a8185031a26d426587570e7a1b543bf915109151dfe2028b0d05fa49040328e1e8dab1b541cb4777a04a13740238ffc8eaf427c186831b1f911cf6092803f02d21842265ce371f963fac7f782730dfa2d4459b89f7224e1e646f687c7160e0ad459f440f881e0644092803f0b721cf4265846e8e7b39dc2d390ac881f06442078717824a00fc2dc828709970bf4308440f8be60ae401f92a702d2058c20785c111f24b04a1e9302881f166c0c88047041a11ba191c863060d083609285b8838704fca0741259aee070c1068523016a092409282e707aa0f5c1ec8d431a96349c1c2804b0322351c19b8bbf185a1f74516429180960372106c0b5038609246a78125052235dc025876f0eee1d541ea83d91ade350c6b18d271a96138c39a83850c1a28fc62c832317a5070e265804b038605a473b41c3824a1e04106966f263e103cb3281c28997064421282e7048a108c14341258f021dbc26586930d1a016c1738245024a107c0c7846e89970b9c122842b08460644237429180960a446ce82bf06621dbc37184cb01be1c56683940e8523063c8e982e7048a064414340039132227c3f787bf0522000c03a470b85ce0f541eb8d431a960cdcaa28b1a8dcf48b46a546e180122fd41b48c0c8dab0f540fa8201034e428a12bc257269513262d28dcc8787132479043b187860ec46068b7707462ffa1d8c7291abe0ec41de8bf68d7b3eec78d83171ffd1a9e10f928324561a8606a88ec886310c47f8449b8952126c5024699834e19741cb42d5891e0b54248468189a2405a33bd0d521c613847aa410d816a0432333c6071371198e68691fa8a0f14dcb0243cf879e141a322cdd91bd518ee49293a0869b1da41a6873c8c6f12ec29281eb24cd18ce98c88c08a0f1c54283462d8e9e34c4a3846058c0a1c5a308c04b031a061475c407384e201ca307c4e910f511c60c684708be309e48d193028bdb08e411b82950faa45ea078c10701e10a3614682468bd70a0c95345e98a1248522f2c5ff0bfa3eba2e3c05b084600a22decdd3070a16ee3fa8827079116d68178e470c6e401a2d5c4b70efe110a2cccac520723cfa2c3d1cb17e515f638c933a8a8b034c69d4513a5ca476a278c9012b2509fe24581d520c22ae213ec21f1395068ea938f4e81bf037c14181a304fa122c13f81d901aa0334476842b241109fe0d1827d09160b04498952704fe13c452b88c325f2068c13e848b058224c4a288bf289e3068c13e848b058224c421385991de509f613e8545225a068ca6f80df0582144c13c82df274e)))) (q (q (ReplayFast.packedGroup 6 0x1ce1a8845d00f600c40dd82a1024e1bec1978c1105da04ac185807283770bb403d86fb070a026e3d08faa80e7010405a869d005a04bc3e588b302ba1b5c0db83c7025a3eac3ea87a725a900c603d845d0d3a0bb41a8812b005a04bc11486fb065e0c2ca288c11006206ec0de859121be142c3eb815d1f561f2c3d1807321720fa402985af1bfa25bc4468479086e2d04861407386a20bb40de812b005a0c2c03d812f02ba1f343dd845d102e0cd437d809b0f8a43347c3810700a201ca285c6fb00620c2c1a8807b02560bb422e9451065e30442c881bb025e0cb46f4867710a23bcc33b8de9082642e486f81bd005a0c2c285804b21b20554b3987cb096e1e8cb5b409b86a20bb40de845d025600b403d812f04521bec18587d7102e05747d583350f9e50ec3e290c31f0e0fac04d80510f5516460dd81bd025e13a46f941bb8d3a00b40978f011dbe13a439a8df307fa11440dd883b0e5e234c426403185da117439986fb065e5144608807b0d3a0d44196830b0b2200c42288e970ffe16f430683851daa139c5a488231db606dc90645bd9d2e1ffc36640318e6606f41598dfb006216f44e384e71f4e3ea4428845b1f491646176845d0e661bec1979451182201ec1a8832d061616440188789254648523c4d4510df60fc23bbc8a32cad1646176845d0df60cbca288c1100f60d44095830b0b2213a47514749882621222c8c733005a1b522b6d681248a154a22ec6fb065e11748194555855e0acc74d445da8a20d4403d812f065e0cb41858fff0b2211a4816845d0aaa37cc7668d6f08a611b480a81431d65155619794511ffe012c1768351036e06f4759804101b2029c1a1445da8a20cbc21ccfff08be407a1a1c45320290bb61978fef28a201ec1a8897f1fbd06d624291a6825701ec0cb86fb06a20cbc0958e7b1cc206d4717838505422034421860f28a239a20dac6fb032e04ac730835106420cbc19681b528a21d220dac1b7037a04b4708412b832e38dc03d81970df60d44185812b05da1a742c7873308a20d0ca288e09037a0acc01885bd09ce38ac73385e903690d0e185835105da01ec34e873308a204ac0cb8343036e0704a2884391ccd114601a84e90f5910e60968e2b0eee1b349068e6286870bb4399807b032e0d4418587f728a21e847158777070a208a176c197065e3922096c04105724ba2095c19706420cbc1968439025a04ac1768e1308da514473542ed832e0cbc1a8807b061611441a1812f05da20343e882af0bfe337c0ad445180f6065c197838506871e84718412b865a0cbc0cb812d00f60d44185858f0e6600c4095412da8a2385a095c7330b1e0cbc0cb8321087201ec1a8830b0c1a1b5c45c88430c1e04aca288e088257065c3d094511c5500c601881bd07e501ee0cb86fb06a20c84197830b02560a0c096834308a2108c7e48e4d006a13a403d87ad201e15b421c82ab11b2114c3c4866908ba393a1a1c12b08460d0c1908fba88bb5a3ca1c434386420cbc7e4835109d200b4096858f07fa2104453834310ae1ccc67c81c108be0c2c190832f1f920d4427487ad0d2e04b4095842720a2413ca37845320990d0e1a8812d06420cbc7e4830b0b1e13a4002412d8df60c847e3412b86420cbc0cb86fb06a20c2c2aa812b20ba395ca28904b1f92162c27488c91076218442287d31082229c0969059005a48c409492010d2e1eb43948c8b0aad04b6016834282575144190832f10ae155422e819706a20c2c0958e55209200b4025812d08da3ada096cd871f921ccc2c780412bfa029c06c81b70286467482b412b86420cbc42b855508ba065c37d8351061604ac03d804b0082393401a8cb11f921ccc2c784531c9e029c06c81b702864674728412b86423eec42b8321065e3f241a884e9005a0c2c2c783fd108a1f4c096845d2d863504190832f1f920d44274802d07fa21143e0883b0f46126418584131f7a014c6fe9231000a3b0410b812b0fbd215e1908fb88aab117419086fb0aa91e263c48e4c8aab3f1c20f8fc308d23eea22ec3210aaa1bec22e885728a2411c231904490af11a422f905088bb414c82d945108ba412a2aac555064251447dd455586420cbc7e4835109d21bec88c80350616183c41d8845108221843e988a706863f0442887c8868704c4aa383430aaa45d2428d297004259c2411c8230541213609382a0909309d486347c584ea1f1241cd01f020e3aca413c13110cd205e34e92948ffb2d240de9089214d1fe676b81bd210d1fa610a8d328fb343b4885845b1de91f5e0de8031025e1a741c291d102b91f5630686cd21851f1e34e87ad8f5a0e3a3bec1bd1a951cd62c5873486a30cb41a886fb1e511cd639a84e30f8d1beea2884b1809600a21a8c4b108da0cb41a88e7c896312c437d80490b4e0ffa37dc32d1e3512c61a8832d0c2e37bc1a8832d0962113422d841f1d0912c61968f1e86a3514437d832f065a3cac3ea877d06420c2c1a882830b361cf425887d70bfe0e1434e858f001a228cb2b86690bea16a43fc8f1e8faf3c342298f0a86a31bec197832d1e561f543be83210e2612c43d0869d0e66163c18587d71e9a3c2c8b78385001a1fe445188b306a2595a3ebc4531e3d00363f7812700191cf614191bc801b1a7400646fb865e0cb479587d50642514437d87d70fb21fa439e47f58096) (q (ReplayFast.packedGroup 6 0x346c11d415d812e09ac1238e1f001a39dc8f082bb119221143e98271005e16944a382eb069a3dec09890f1037a057418983251ed90d3604b8247036a387a15dc097048e387c15d854909d2137c1c381b504750aee04b82470322387a123c27304da3dfa11dc35d204506d63558ca0812f003c722826b1c4209bc70f81b51c92273402082eb001a4e9473b8e390476391c04b824708c238fc343867f1e1d08ee722826b1c4209bc70f81b51c92273402082eb04d608ea0dac1b50796391a0dac00f1c8a0e8c2a481b500820bac00b801504d638841378e1f001a39dc71c84e925fe091c15d90f11c520c7c3eb8e33069a118422a846b1c7e38f472186870cfe49aa1e5ce45074615240da804105d609ac710826f1c3e08ee00683ca836b09ac7108e4504de387c0068e771c7213a41128241047615cc2d08e4707a2380c15c8e290bfe117c22984691c7e38f47219439036a390471d869b16290f461358e211c8a09bc70f800d0482168472383cb9cee57fa1d1c26b1c4239141378e1f001a39dc71c94831c8e00c41cbc46d05d500c6018963c870f39244978f8285ab4f244bd82d486a319649e492e285ff1614154872105fd0cfe141812a855b15547da82ad1e090cce03f8198865f030429f8a710abd0cae31a81a286430f341e98bd485cf4c2447180ee858f31b43108c68858b29743108a5884930f4c44b420985260e5c1008632840701fc0448d0c83570a4c66d839d035608b401381fb84a240ea09ec7570279070e80d8fd3203e2e8c7904125a03616bc8004087801a021a084c00d0665024632d944a8053169c88f400fa8a20b9c1ea81fb04060f5c6a78209001e351c0148249198e350c0928d77066e339c693830f01220cbc6b78d4b070a2fa4615822b16f243141dd83bd156230c43a781de8123070c0358029198e35dc69382e7001e351c1248d43066e082413785cf0f021dbc1eb83d90122488c1908b1b15f627ac3468385058a042458f41c38052331c092800f194d00a610482e7001e351c13785cf048a07ec10180b500520a1c0e18d6f1a52474c0ed870a8053070c6b780291b3a353c05a809101f2382a014c2e7001e351c0e18d6f1a52350c19b82c7016a082413781fb0406339c18781db1a9600a4385822b1a55070e6a78033001e351c104858d05ce09342e28d43113e50cc6b9884303860ff2163c00f1a8e082417382ab065635bc163824d1ae6350a195c2ab016a003c6a382e707aa07ec10183d71a5236746a181db1a960d4419b8ab307462ac2163c0b5001e351c10483d503f6080c6b786fd03b61b9a014c0b503f6080c1c3400f9a9e003c0258d4f058e0cac0148e0a865702d409280dd292209240db9132858f012c163802907a10b1e1af82e7041216c46a7858d0b9e0f9c1ea87810ede0f2c1ec80b5024a35dc1248ce71a4e350c0068197057e04bc6568d6b0d1a352c02882710bfe0e14189833f17ee203c5d98a1f17f61a8c16382190cde4fc4af042ed8dda434a104cd671a96082417383d507ae0cac05a81251aee09246738d271a860bb418983851a8e0cdc6158be904562c641b98c2e865708246a78e0b081e03e2104cd4b0656359c1f5820903f6331c09282ed199606621f5cd4f08aa11846ab8cbb1ab50cae1ea83d907a202d4a038249218a359c17383d507ae0bb46938d430656351a1e8ce0b1a9d0e1e0ed80ef06a31df467342ed85060bb2197c4e903f90cb60258a1c86570cdc1c28b7886430b9c1ea83d704de1a52176c3d7001a0e02106c7450e961dea0e3c6fd04e63782095c00d22b5025e73b81c725fd01ee00686e280e7251c160403180960832006c3210df6003c0068ffc801f11741768351025600b403d830b09d2164c6d9400d80f6117434e82ed06a20c2c399832108a201ec176835108ba01cc45c87d1061600c4141859b001a19a4007812b005a04bc213809703761fe40aa41bb88ce3a8a04bd1bd1f2501ce185835100f60bb422e80310506166c0068669001e04ac2c78733005a0cb42e7869d025e08a41af8cf90dae1b4c274879128a217d4b4792350b5216fc0dd8427012e01cc2fc866d0c9617dc26190b2812f163c1c385fb11d101ce0dd858f0d3a08a4197832b101615bc2fe807300a608a4197832b101a10843d784032806025c23c86eb088636ec6d0432f87a24f2a0ddc3e907d601ce0dd8fa2801f163c15783850bfe0a84404914f0722003c2fa85a911d1003622e82ed00f60c2c03982af0bfe00343bb407386160d4403d845d05da1ccc34e832108a201ca190c423006101ce0398f92837742dc85885e9216901ce018873d0df60c8420c84271de6368c92a403180f611741768351061601cc0dd80310e66163c34e82af070a17fc150800d1012228c459914f0c521b4c1c885d1001e23a2018c03128a20d4422e830b00f61a7417680730e6611447c940318f4200c20ddc1bb01350cb6399858f09ce07041f941bb85da1174039873300f61a741a8830b08a1026ea288ffa80e7514422e807b06a201cc04d82a1101a210c307409b80f6117434e82ed06a20c2c22883b30fed01ce37d832f006201ec22e8351065a06ec150880d00e637a433b809b10a20d44095802d00f604bc11486fb21860fac3d7805100a63e1c3a490b881370cb419786fb0cee11741a88de90df62144861809f0135) (ReplayFast.packedGroup 6 0x87c915851b2332035402b82410ae61114a288bf301aa015c12085750ae2175402582dd0a36122c0e883cb06be466406f832b28a212dc15a80fd099a09947668031165d0b7606f832b00ae012c0c0cd250852070c4ec8e2680af003402b8169043e0e6a0b6c4232661018676690e880af0104006805680b30b744dd863880af012c023805900960424911848b2a4e1c8c2a581d728a249c402b84bf0a3e1e742bf919b0b0d015e91194510212122c367854b009606dc10380a109a6037c1958c1119de10a402b8027025201849278bf280c300c49498ff51d9a0f0a02cc04b030208040fc82070bea0dec0b6810903be0bc4269945112d221bc06f80591c0201820b6c0a103b205b40ba805f124d17d601b8cdc830301040c085e982fa058a0c0c18108c2488c24545e398723c8cb1145dd8b5e3dd22edc0f90c59174609f92968b9b49f483985e70f3a435c33e83928ad719fca9b45198b260e3c8f5883d0ad645a2152c04b020101660eb81d100b214620a0c70f1895018e0318255028102a60b38161277e49c432f80a90549171600d82e88b7f44c420745bda192300c5fc83a7183916ae679846e80ff022403f816289e716ac5ea43518832108c1a884f28b5716f42d581ca8b7b012c2548a148b57012c50a84a917be2f541b9836f06d22c0c5db8bc3012a337454d853f12ca08ac5af45a9aa3a38644af913e8b230ef497a4581abf20eec531456f862a1c6c21b455f8f164f722aacdfd00a633ea2a4c77b04d216144808614842b03bc10a82131405151679586fd1e4d050e35d848a801f003c0a1451f801e449228cc00f0a89142e0078cae89ab003c26a427d801e09f2282c00f0a31139e00785aa81c3003c07042e9801e0ba2269c00f0a3d050600781408983003c75c41d5801e075225fc00f220d122600790da88d7003c69d4461801e360a22ec00f1d85115e00791c488ab003c77e4451801e3ac221fc00f0c1510de007843e8843003c894440f801e36d2205c00f1ded100e0078b8c87e7003c66843eb801e36c202ec00f00b90f660078caa87af003c65443d5801e32921e8c00f188d0f2e0078c3a8747003c5564399801e27221cbc00f13690e4e00786ae870f003c479435d801e22d21a6c00f0fcd01660078058863f003c8b14315801e1772108c00f04210b6e25692f48577003c763425f801e37fa0e9c00f195e0aa2042cac301de34bc04240d3857208dc11c800d05de097a030d34508de074c06980d5019a41fc4768df50d321ec403094c0833f23b40cf428d86260c547954271801e05840b381cf08ad064e304804b01f219020c5c0f92629060e36d86dd0b09058e007821f0a090576415894c82b318d49f5800f0c6a1e740ac868c828b003c479877b050d02b620f8ffa801703e400540318062065c018826b0076051460f804b015a5b0407c84290f861a3c52840ad80621094018803b028a02040ae8163051a307c02580ad232e09c421484c10f8502b60ae8031007609ac0a2808102c60a3460f804b105e02b401381490852490c3e1868f098102b600780ad01ee35620b1c00f0306062c0b1916b195e40ea0aec26b006202040ae8779261e4ff40a2865b1cee307c025818f08520a343e1806509a248f4260415d84d600c48ea93fd289e0514025806b05b60b7c2ea8293052a038c1008aed1d161014195848b09025624291930f12aa01948f18e24828b00c4212800f028a09ac01881930076061cb01804b1a920572138c4d11d9905769398030828b003c15d827102ba00c401d826b00960d343e1831f008e0a34040835d0326061c4da8ca9028a009a1aed2231822012c02389d90836020402585e30252052476684bf10f2156c7e692311e2d0c7e18f804b01f20baa18fc00f02ba0d343e182bb04e200c401d826b0096064c0c7828d13b20c7ca2782c10726016448b92331d9a12fa18fc0310076057415d818f051a012c17a808101f2134c01342eb858251541f842bb8b4a0aec36f8031083609ac018804b00765b040ae82710b4a4ff46cc82bb01f20204175834d0f86495ca2a82c112860c7c2a189672c550d362148030863f44f45b282c085d70bac01882bb0b4a09c40ae804b0ee21dcc39285850b9a105c2038a510f850bae135803100764ff418f9686857709ac018815d1b322bb401d96c127fa474c138857f0d521aac36d82bb05d654d418fc0811a190bae205821f2456078c15495a505810aee01d81b90732102c10f922b0a86176a146c5811fba3f3478b897f1f6d09c6018803b04d6012c214868f01f2580a123c00f1a9108ee19a918282bb065c0184097801a39da018c00f04d6025c1238e1f001a39dc8f082bb0062057475794190baa01044a3902f21e227342b985750efe1c4c234845f234e466c8148f43091250947728ccd060d0576018809704d6091c70f800d1cee0574817828d25fd057604b826b048e387c0068e7708da4782018c09704d6091c70f800d1cee4784138815d0a92520c7c0839704d605742a48097048e387c006803082bb025c13582471c3e003473b91e10576232441f88a504e205741c3823b1d1a50642ea8e711f0243c47b482ab0e660c7c2ff86d90bb2595a11dc15d070e025c13582471c3e003473b91e10576232442287d304e211b422a846b1f023ddc7be85a10c0e090487880151bae))) (q (ReplayFast.packedGroup 6 0x52442d286db0a924792030c061203a2394815406180c23fd42318ff880c3117c83a40278a36037ca2880570096087c030922b004e174c0f182c1251e295c94192150b4a1d2c04686db1b0213c48e58ef2811b4e9c26a81d301223bca013c061043e48ac06a8027011a24dc898805701624e9a046c8ed043e015c0ef82110a961d2c8cd845108824e9c2bc857f02fe25a2013c0570a360ae42d2804b043e018491580d511da037ca2880270af602cc0ef82110e9608343d4893f11be0034046934308d610a433040b381aa009c02b8937043e018491587a9016300340409342804f015c28d85a528a2012c478802704020744a6f91f10b0d009e06a806100ae146c15c85a5009602c42c286db0482087c91586ab0d5a150c01388ed066611ec1af81fb04d61a5c97e927101be51440db81df0422278c02e8523011a19a417c8499037e02cc91f9625044a16c484e85df086222643d18559296210cc8098cd51f2902ce3c1885a8163015c28d82b90b4a012c10f80612456035447694510af215fc38c857d0e761854a6f889503a2118404683d681533c6c78f84531e51023607e878e80c3146c10f80df28a2015c025816902c2059c9d38061011a503c06681cd29be23b47a7821112d21e3a046c16702c2015c16091d309924efc046890311da0aa407d81d529be0572046c5c50581018610f87152262084447680cd0161016618683191f7e132479040578096016407c805700b2018406f832b045a5144025848b2a4e023416089311de612dc1388144811b08ac38b818080b302340b480a900b2148c07b804b016613cc5b68a23180603a406184a90f363d12054c08d00c202a409e40b380b202340ec854b01ee012ca24937f0ae602a49df82a3217602ca054d37f0aea15cc05494c281672dc44fe8b6716de12a4262408d80b2152c29180f700c2012c059808d020226ec4ec8159099a596c7664159983213cc5b68a2301861f72080c08d0166012c03089d91c4e549c02b81010b3608d40ac81c28203023403094b9112225aa046c0b300ae08cca9c804b01660164030945100ae08c4046874d0202056625b8145833e02542098fb112d504065f994c917d9023604680570466012c05981010ea61c6448e408d809602cc080804b021237c43a983a3011a364c9c640b380b2018402b879d01660424111874702b24ccc1ae90d7085205120acc05700c2514407b8657012a087c2d540b380ae17cc0d1805900ae17cca2880610f3a152c07b87470b4218aca0c93972732004c00a828704d25a54774867f2211016624580b302b203dc0b285a10096555c0f188910082042402c879d1b260e8a0b2d2711af2078a0acc48b0166015c0258159242e105408041598166122ca0c81e28167122c15280f700ae012c3ce8cb50be6555c999868d0c624d4ca248045008e12bc0ba875502ca44b489a856f11e202cc629808304b103de07b821f02b2015c11695570a02057207bc15903ba03dc24541dd843e05640d39271053a32d40ef8dcf120503de16e80f702b2555a07bc21f02b2018402b804b1bca1d6c1288201040e03dc4948df503ba022412342dd843e056430496cd27a90a3e2d0801882b3015c0ac822b00960a3c048815905ba018402b839b12660b7c129824f24b20f0c3ac879d0346117486b43c382d20562147c15900ae0f0c14795270c065752147c15900ae08ac16e804b00ae0f0c0ac9451073608cc779893325561d6a0acc05702b20a3c1e1c79d26690a3e0ac82dd051e012ca28839b1de646244dd94490b4232021cdc0411b260f94391886f2a4e1d6a16ec54b12620a9e15a88ea851f1ae402b8061012a34920acc54b00ae012c048828f01be056416e428f8932152c030805700960a9c3ce8c0b096e0ad464184170e4625ac64d93bf051d0a9e153806128924e641f2896a85bb12dc2098c82854f012c02b80910932152c03084811be225b41ec828f827a14b2111c5f303450186030805705061bec0d140618446514402b82750506064402582a7093212dc23c8061045e4664245952705ba02d439181d108261fb43c383cb01c6122c291800d28a2015c141828103220d7c135804b036e0e6c76692510d9e0a3c8978f45081a4a8435e83fb0aa90e6e7a2922e85bb0b0452b8a9880c3012c0069451054e015c13a84b7183e1264111819105ba122ca93926514ae018485d897b23950186291800d28a206441af827f00c10b76a28804b036e010439194c91122364c93892fd0aea1162153c22300ae0a0c13a8281032209ac02582a7087240ca153c42d054e3fd47bc8e3f005e0b743078f2085bb0144a2c42a794a210245f68cfd0312010424681628447003402592b3044509fe2678b87099908f6212927282570fc420f844e81c3059c0b1405781c2015c13f963c806f4c040be803709a5038613f805725fe087ca9380e10256295c3ad928f04fe015c941850b054e15cc11e412b84fe015c73840e184fe015c738827f00ae038485d8ae300ae09fc24585230096038485d844713b204ac61081a30062201417140e1843e038213fc27f05ba037c195804b096e03e4138848a84ff0b740b3816101be0cac02b804b073625a428d818504fd0e6e5288fe52036407c0c88fd30dfa0c6c00442dd81be0caca28804b0a36122ca9382dd14ae0b04498858685bb) (q (ReplayFast.packedGroup 6 0xaac18583290e6e070426c83c88093016479094510092185c0498bec80930164790901d0092024e02580468093012480f80591e4200f4a2890171fea1374000901b00863f4c7f2831b0b3638fc017869b02421064800838f1c3a20ec42281270f82273cb318fbf01f2207202cc04903c6108c15e4049a02e024c02480591e42137ca288ff480b34a6401e8fd303ca13247df91d304d64e447bc841920021cfc02c8fe48093024c80b81911e42137c7fa85a3223e0122049c14904d6024c0c88f21001a16944a3804985fa0122049c149202e00f47e9817f08463fd404983291849024e13591d31e423f4c7df830f0d4a32dc19a809282930524790929903223f4c0fe859727220cc417c41fd807a0796000901a8293052418581e328221ab47df83131fc9078e01e81c3a03651440004149a02e04c401e8e3f005a056c3e687bb0292406c8be917f044a3fd20a4c03d083209dc71f41398846406a01ec197084a3f4c0c78f211fea10ac80d81391f7e00f480f86fd038500f67e9818f1e4204e47df830f025e10ac7fa803b203600f40a496c103c6137c89b90170d56012c07c828483c73fd48be901a82933fd401a826b03fa078a01ec5a50076090429a803c827304e480f80951b3104e67fa818f1e4210ac80d858d006a3f4c18e86fd21961a02045c7c910a20182000cff51c7e173c216808b000204e4790814903ca25fc7df41e5919221143e0802f0b9e3d747bc803119e905267fa901f036a405c2d2858d064a3efc7f283132bed04e604581910001022e2e7842d1fea022c79080450272407c27184dd2032405c0c8813b827e133c28684d11f7e407c7e9824d1ef249b44b4840e8273011419891d328c61694264816f03ca405c0c88021027604e481a84d7050e510480c86e316861d2c0c682d68117173c7fa84e909be407c80b81b519863f4c0a481fa80033fd471f802f1fa6173c0bf88c9108a1f4c3e083031e4201d404580008607173c2168fd31c7e3fd4464965d1ef2172c033883b10c205fc01781e3008a0c0c80f8d9d28c6169480b84c903ca3efc6c584fd02de008409c831f0e22124c14b844482df05bc01386e286071bf428c831b1fc9078e7fa81e31e420c2c2c6800d1fa60c0c80f832924f23efa01ec03d1ef10c0e37e851883c70c2c7fa858d07fa2104453832706623efc80f869d001a33c47e94049836a405c75480492032136c2d2800d029a3f940f1832515520c4c7df4049836a405c2d2800d064a1b8ca068fbf1fca009c80e83131552137c7fa804907fe116c80542fd9d5206f47f242bda03e405c15e8ff50b36003414189471d52183c42287d31bae3f9215ecff5202e137c09884f51fa50a16a378bf284ef45fc800424b807a3de413c945103f50896208900083f7406c7df830f025e05347fa917d12fe137c89b901f202e1aaca3794710f9100f67df830f025e09ac19b803d1c7e00b402881fb28ad00f6142901b1f7e00f4126901e807b173c1af8245050e07f47df833704d600f47fa824b044907f62d281fd007a3fd426f90170d5650d4a3886e5004e08ac15e4225883640020fecfbf04ee3de4142901b05023f4c0a681fd044a00f489b422585023f4c13b8f791f7e406419b814d05fa08ac7f281c10606009c0778ab509d60892181cfe5045609dc7bc82811fa63efc19b830309d60d5490b80848607243455a42fd85023f4c142901b04ee3de47df81fd0b4a3f4c17cc7a918664e9c0f2835683fb053480f83f503f9022e18c8fe4810302040458d0c85bf030406180ee85bb0bcc08442a5854a514431882df05ba23dc86b893907a21724214846e85bb016c3a787472452009c06e863105ba15acb0942dd8d2e1d3c16f874d0e521a4c1c9835d08520b7216fc74d0e8e1d3c3948387054a108c914867d0c56435c21585cd0d2e0d7416ece351f9a3f747ea909f005e13743d642a58e9e0a9215ecbed25ae2fca151c7690ee21de49e6839884b7096c2f6429f86360c6479540f180561624078429d9fc63f7c2298fec84e303e41a5425981f2199cadd848e8147028c05083ca84af0c0435a8304848f12a416242358c7a12dc3039700844b16048af40f581ea12d2111c59d0579077697890c103b9083631d92cb274107ee8aa812717164eb20efc00d0bd507764fb8a4b06ce28d20ecc1050c7d07362b8857904ad070e34e8317116106fe7908e3f203e406c800802d0b1647f20d2c79b20cd068e3a2874b0629067e25785c706a1062e02d818a830345cc7fe417fa03609cc71f41758ed61de41ea927c82cb4bd45ca403f85fa00fa0aec30329f905662de86ee828b25148ac4105804e0372080c39f279a0ec201fc185031a0e5c238803f00be240a031c05f00c503f65378af916261f8402589e881ef1c7c07b8a7507562c9207bc3b70741037e14f8b8e81634a44644836f0441015e03f95b0806f27148f84027806e009c02b8cc51b3a0d04747896a806f009c02b80370e9e367405881e28167486490b848300fd023679484e5205500de02b8027006e0234058c90d2921023601b8027263900de01380570a9600dc6ce9451271a4a3c52b81a500fe25ac1bf93a7020900de02b8027009626dc6c99437006e524448d80a70a4100de02b8027006e0dfca4840378082012c01392fb043e00dc02b89b70e8a1d2c9c780db014e) (ReplayFast.packedGroup 6 0x3864b480e0816302542f9816102ce05a402581850322109c20c816b004e05bc0eb8001016229547ee41d7830a05a42f8816102ce25a43d8816282d70e5449440dd8da2211c66940db80b60374020805b29925144125802701b65064979938f26be075a06dc05b0082036c05089b7126e05ac125825f0d1a003410f82a30af615d42f791e523710a8e020805b136e036c05085e90496097c979938f279a364c023830902123a3c119824b04be05acb42868c84bf009c12f804100b61a1c9118dc31a6234144db80db07aa02842f486f684bf092c34792230b4251440b580410d261e7402d868f2992364c4db8dc31a624b3c04a929e82d7092c02d865502d6169c92d82a304bd05ae32a824b25a6009c0b58ddb0d1d05ae3b9865b2a7e4b4c9e680270082016c33f94c902d6075e1d8829c82d7016c15e92d30cb654fc023800d0212075c0b580b3237105ae2419217001a1dcc9e6865b0aea08cc10f816b2431075e02d8047057a04243b9865b2a7e4b4c9e6804109a6075c10382d70aea05f428f42d780b6010496981d72a3e011c15e8109001a196c12591b911ee0bcc3db9376857b4b4c01387730082016c02385a529223a3c47b800d0d5653248c980b28547009c320410580b60412125c5f3201d045e08b824a837f15d40df41e383c644fa01fc04b007d015e1bf8056850b1e44820427982f60cca13bc29f0b31097e07c80dc82eb19f40ba419f8be6067a12dc62f0af907de10381f6839b0df40e6424d801a5312125c34f08ad0896006825a841310fc28b41f783ee097a0ffc2570546328a0fac2ef06a907961a4960e837f15fc356907c835b12740cdd5dd1d3d04d627088268267267c6c281ed130a2202086c133021a04d2099c10d14f604cc5a88263037e079457a804b13ee2afc59b820926aa344c0cd81f503fe2d3c0d696cf0f062204442835f2356190c770811d00d6494a104c13300962d444fb810d212229ea0fec1e32ae907960868a7b0a7e04cc1318b51021a29ec10b81e5111615820f2c8371b722cda0dfcb29166e043453d813316a20e943134133821a29ec5a38b37026606fc004413382662cdc0868a7b0f36016c4fb891903ca07f459483a50d8507f648c958f118e078c2f386f683cb04cc31a8f4e83c71bd42d4413380b627dc0868a7b15ea12a429f8965166d043659b810d15ea04cc4fb802716aa0ef44c64133966e043457a81e5004e16445aa410d821a012c4fb410d966e009c5aa810d160e078c4c6410d966e08740868b51004e04cc5aa41fb8a7a567a0f1cb3716aa5b8c1dc820926b2002417a80fb126a24ca086c05b13ee086c0fd802716aa1ba44428643166e078c4c696e30772087c004907f02d201ac086928283f7079425489f683cb016c2538b5083c7016c4fb802716aa12a41af89b1166d04d653d8b3716aa40f409a41c789c213e20e1c3bb05b507060a687fc837f0edc92f41bd87824b220bfc41f0001032621580c882e74c44347415b8c42157a0abc42900010556256813e829305cc8eb413f827e05220a5c14b29aa4ef4004414b97822ed41b28bda829330d4604836518f104fe5d883de809301244c9413b820640ca09ccdfd1ff501265f6804907e104a62f391a8824b196c32b8659163a5612090c7950f222e52045c7630ce501662a8941c80932d043098488807b342c24886ab0d5a052a000d451000210640fe4001a8a23fd4024805903223f4c000803d1c7e400404582791ef2160c09c408ba002012402c9463203e51447fa8593007a38fc01781911fa60004135901b0dfa47f202cc0491e42000402c8fd309a2092a02cc001007a0a0c0e140018092016400084231fea022c090901909c6518c80f412181160c8c00081210092108c28d91090c0e1732090c1210002083c02d808b0002108c0238bec82430004024842301163fd46db87c8811700042118ff500b20124790913709d2407c35585970291000602c81251e420004045901f09d210447fa408b80921aac2088ff5226e51c40454001824a00040908f2080030004092803d1c7e406c8008f21005a01240da85a51fa61b443de8cc309a21f3c09481551fca06f4754911f03f5000601e901b061639dc00041258322474c02c80491fa604ec09281388277407c022901b009210447fa84e302764062092d1d3203e0c4434e822920361bf401e817f0b160114024813f1c7e400409283e9038e513444e88a70da63f949668733252e4074805882f0c023e5a02cc03d00b23c840ad901b03fa025c20891d31cee3f4c092901f06160c9c0bf86fd02ae1a747df415b807a38fc02c8f2108463fd401791d32552407c185832702b63f947df901d0e661f1a0adc51b1175016602c87cf007a38fc0168049037e1aac2d286e506160ca40ad812f1f7d06fe0a681218242012480f8ff512fe04e62688fbe8243407c01e8411012e108c7e9901b02fe1bf40df4059807a38fc016884100b220a43e881390616056c0978fbf0652407ca2881208273012401e8e770002048480d9413203d016642087bd007a38fc0168059203e0484208809720023f4c368813882430e3c7fa40598f7a012435585a500b204840fe8149a8221b7ca38881f0a09048602481b51fa600f471f84230822406c368900080b3406402c9451233d01662d292232372251c8dd8fe5203a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e540e58165043e000c0258a090a720e9c5c49283175602d4299837302ba2dfc579806b109502065d08ba7036e2e540b280812d5d04f6035815c8217214c77040cf804e2eb2040cb95076a2dcc3ed80cf01de0204a798b7f06d22eaa040c35f040206cc0d78ba90a56020490f916b17562e8410583690c6e2bcc5bf84011229041e13b8f2e81db084c060815a81c30dcc2ec83ef07c61d8c38040b1a272009cb74407780061fea031c0e501ce1ed202fc35f00bb000c692405581c6132c52b4047801257140048c5b18f900fe1508fba80674f6491c88da804b0a3418b8f18804751442374003804a008c001816102ce05a410f804b0482011ca418573007e0614019403f8006059c0b482410ae6520c02580471cee058446687150b7d00ce0ea82c110de074a012c1910046012c07c80230096009402382c0804b05a401386e30046069c0018161043e0a64481834d00ba0fcc0198d91004900ce9548030804b3f747248f83201201941368335021a01543f587bf1cee4aa42ea917f1ffe00cc0cd40239602000e0c8802701c205bc001818502d60094011803f048a05a4025805f180628841708bb52a0a14e4a7b80e9021621fc38387610e1a1c3c8d88c0717ee0b440d4938480bf05a402f8c9919ed017e10e8793048a05840b3816900960da4031820112d2017c6e48077055a541429c81e902164e7c50f407780ee13cc0768c0e80ef0874a82853903d253dc085887f0e0e1d848d893cd0b6e2eca031c18502ce05a410f840f02c61fc40d4825517d214a4410403f8046009c012879301c206140b5816f048a05840b38169009630340e7896900ee058c12a824a8047009c012879301c206140b5816f007e09140c781690dc605840b3804b0046018c6368a4d17ba31cc36580b12b7e09542f4896901da318a058c21b027a572a031c04b02d2009c012800300461b8c1b7807700c61b2c6ee89c3190d018e1b7804b0162420a011c0250d8e012c0b4816f048a000c070818502d61e4c29881070a72018c52286eb028228bc50e94cf004505060258a1307a605840b382550bd224dc48182e912d202ac520865302821ce445b88d482831c1c386870f148e072451b406382d2009c0b7800301c206140b580250a62041c29c86c70f261b8c0b08167029a086c99084c70216220c3af870710d622fc38184ed061a12e47e4806304ae07fc9e685e91206050405581b0820f009c012879301c206140b5816f007e063c0b486e302c2059c0258107064213cc6328a4318661bac10d82550bd224dc48182e912d202ac4e08c5d29fa194c43f88930b724fcc3838c671892072696d912b1ea104f698d8e5a804b05a40258025016303e4a24402582d2002400180270dc60092031c21f00c60ba2012cfdb1fda0c6c819400382de00fc012800301c2063c0b480270dc602c4135813d020e07243998731290107268388e5b21023b14029802b00ea072c3e088a119d9041e0258a43180631ac10d86c71cb63b1463281072b9504f60b495051fb90096001816f031e05a401386e30096009409e8c6d181a2934365821b18e6396cae5803f263504f601380250f26000c0b7824501c205a4025818502d601dc0e7813d007e059c10f805f11ea148c67b413d843e06140b78169004e1b8c0b381630fe2598409e407781c206140b7802702c2059c0b4821f009625a420781630fe206a412a8d9700ee072c7438e7e80ef33dc0e58c23137900960018027009629a463e8709192d000e0b7824502d2009c371816102ce012c0eb824f04aa00fc48185e912d202ac0018077034a07240e782a3191a29a463e8be7004a128c18d8dec85471b2c01241c98006012c0b0816703ae05bc12a85e912d2093c1228027034a07246468a6901da2f9a0e4c04b02d2009c0b7824503ae093c0b0816704aa17a44b48003034a073c03b8903015605f40a6836f0d96293410d846d10d2148c63b8abd0391073e60a8a2b177a03b64c192bc80ef307464b836f18d9000e025816f03ae095448181670bd202ac0b08969031e0ba401f824f048a03840b480270dc6053400181a500ee0024076846d04be358463583b9039d097e10e821b1495073e64292f481db54143998731244a31aa03bc16102ce09542f48969049e05a403b80ed2a0a0a8a076c2551206059c2f480ab007e185c2338651083e1f6203bc169029a0dbc10e807701da303a03bc21d06de05a40a6804b00ee0ab4076d5050a7211b44344077807e185c12281692abe260443f91b1257a13cc0e78b56804b185c7758651083e113477a400382d21b8c058826b029a012c0d28003055a541412f8ee31e06384c74d821d27de0fa42d7858900ee089c5258a130f761be401280ec855b288c52d836f1485000e371814d0436097c27980030e661cc42b0888b106e58bc63582a38d8e300a001c6170bca3b8c7818e130b1214f40298e9b0fba334c76982ad0b7a0e0c001425faa0a14e4775845310d1075e0b780e1031e05a401386e3016205340258a1d1866086c0d2824b2a0a14e4a7b886910fe22141fb91b10c8610b40c2849902d6052c9b4804b02d228740748c330c2e09140eb8d3f05620b220ebc0b5039f05a410f81d7039e0fcc17482c084971b846ba836106de31120ebd505220503860b7818502c2059c03380e124d905be0c780b1050d) (ReplayFast.packedGroup 6 0x514400b867d0026006624c8067085a02540f240178026126400b93330f3a016c00c8a530be6146c37d851d0aae4f4c86e401780261264033801728a2079200bc0130032126400b40198a36004c24c806700b61964b85849505aa067c349820103f2239c3ce8271085a063c1ce820b03b6021490d40138266055c0bf86fb08de146c00080130cfe1a1c2d0801907d6172434280db00b6176c08f8d310c82181c3b891930aae07cc0fb801c823f1bec315827b004e0a943c2854f1a1e1adcb0a8d3d22210076010801d1be9006628d800101b61684343867f068e181c6cf9349250219048ae802108a9004e000851b0b42036c11f801500261a1437d9281135a58541398e39023e380a009c51b0b4208fc00a801301b6000428d86850df611bc02d92810032009c20181ad0219006637d86870cfe11bc6988dc303261904132826700320d4c10096c7041a343a033c6fb00ce106c208926d08dd083e2f9828680cf106c10786fb0826146c03385a10c82181c6779676841f083c3b484070df61044237851b00ce16840c9864101b6011440e87110c0e0d64a20420f8832104c8ec40678df618c43ce862b0822083c32c841b08de019c5a1898f0575083e20886fb24da106c237420bacca4cf20f2c1e50859082624c8a51082209620ffc51b03b1010e0538042828b08b4117824f028907ce3b4845483d3082468a40a9a54602a20f0c0271599077e1d687610231075e01783fc83ab107c1f841d38a46025a0e7c62118f904863cc8121172d072638990fc82bb04dc1ad407b80f64c5c1834099813205720e2caab011201520e1c22122862cf20dfc0e912a9023e2ab808e836307cc40082ce83371e0c638415582aa28720c0c74b0dc5002e213800a82eb012c68341738b8217cc946416ba322265a041cc691926020c569816b00aa0dcc0b9416b9926020c569804b14b205ac0408c6907761e54b178835110e14fc0258a5901062b4c109819b0ac505be29f8f4482d731a40ba8c9302d620d4443818082d7020c3f48ad2810705ac6348c930096296410d81b10a46066c3c68563111620dc39483dd183231a40cd8c950dd2020c44590bd0101020e6348083033605ba0d8cc690096296410d879b095206bc64785270ac6222c41b8027192a0f845d0804b14b212a43cd962f13620ee40418c18835f000c9c3419b809612a452c418180962964254935082eb324c1b7822b183105ce29f8cf682df26c40b5c027192905a6001920881070d7c0268c69004e017410f800324565ac417880832c6601520b3c49b000105964e8854113f1058607b8d228113000c10f827912d6022449e415d8c4216ec1c84133895e000207dc2b509e5035604b91a71325034e2d28750812f16cc0e2818080ab2d140998a7900aa2d34292804b13ea086c10f8003166a025c5a9870d021a236c0f489610d8a220c59392bf077222fc9418af3162605dc0698b1e812f04cc04b4055966a012c4fa813314f2086c001821f004e2d4c0d492930dd2222c41b88850c86076c05a878d168a14e429786c9160a2bcc689922b01aa2c9c47683a70422463c02a80fb06be01ac6fa4133809627d40db8133164e06741318e2d235904ce5a5810d0dd62d1402589f5042604cc58986cb166a0edc1b78dae826704cc59a8b450a76498457981e312e24eea099cb53166a0efc4c8412985263862061c5410265025e0138a78809b156c04a812916fa012c74080c31866156c119812916fa013461e80db0462057463585f306be33fc60b816118820a1c6c08ea12bba18ac3a1915f05ee025a0b0c0db078e3a820aec12916fa013461e804b1d0230cc1af80db19fe11f460b4129986608ac2ad4097812e012c7408c3306be03040618c1720fe2df204bc35f012e305c05fc00312d5025e0258e810952086c279855b186614fc1158b7d26d225943218c6b110a5a72026c04b1d020aac02681c3182e0b6c1de8027188101360258e81095a086c635879116fa025c60b80bf0c4a14fc9628cd90bae3d14197804d000e354c1fe4097804e025a07cc027158d025e620809716fa188c0258e81043612b4ae9409796fa31043118c6b00963a043b084ad083a220444288b7115619d437e807903c1002e00580178846005c1b18060802f012c211842b002e165425880f902ea088c2f3868308de181418a80970de6496204bc5f30252181c9119108802f00045288001084633f45f69573234e15fc2b991b70aee1a441e296852545002e00580010846012c00b809719fa2fb4053816102ba2eea0b0c4230096005c04b8bed000233f42bb8161050600349884161883229842cd922082bb029c215820f02ba0174025822d01b10576141820e801717cc0058350812f067c111401780c211fc07c819f2329002e00585f3001a077c2f89311002a005c213833f0b8e0b042f98d1f0702265c03d8129053626ca03dc57f05f60aa2005c4270015010e001931e801701ec005833f0be6016c2e3842b23024d740068043012e05cc3ba835f080a170c9288e8280f701ec005c4270b8e173c288842302ba17cc988800b084e207a0aed331001712c4005804b0bb5002e0ae84230096107c000846508963abc005901082bb108c814414591520a540a2415b801a596a0a0c1bf0dc9020604080cf80962012040c08101de033c04080ef1742)) (q (ReplayFast.packedGroup 6 0x4ae2080d3d3137d02fe0099274815b004c952404b8a121532021c1730be6004c0218eaf205e11b405640438be602fc01b8013205e064c02187130456012a021c0bf02e617cc20f803700260aa40c98ffb1fd640bc3898469014e2d042208043205208ac0d692a30b7902fe0c985f3002602fc5a081aa817f05ec2f980bf05523fac01b837f020106ae389902e82f717cc75785f3035611b4009817b0002107c2f98ffa82f71264a288edc817f17cc7ec817b017e017c0c985f303561c4c5a080bf045a004c16081c9814e03620d5c5f3002640ba05fc0bf02bf107c0b940bf82f6057c06d80be82bf05ec2378245032617cc00982911dba072424c842f168206ac10882df05760b7c07785f302be0ce4168926906760bf2108c2910be63aba0d5c5f3002646ba0bdc42902e5055e24d8156827b3f342128e34823f1cac24496890421006600c81ec803b047c553830d018200740b88c09094a03ac3cb816e803b05c4604830d095604f46008c050012047c553817b061a047c553821302e230243c88665083a220c440888510e246ac42a864303562c3c060801d0802032a0d5c11f154e05c4604830d09de2fac4d5932d08025c0421780c10a7e11d423986250c3e2da4afb86892ad606745fb413d9802002408f8aa702f6307c6018245023e2a9c87f8883102606ac127813d17d506ae170817118120c3458785d902f105ee0b88c09061a1f845da4179a90a53bc3b1881a82e305c43c9800882e3047c553830d063e064c60080c10a7e03ac7a2413d868a301208fc31f05c200246028c030f261bac2b28883117e04f41af9531023d04f618f813d02ae02fa09ec0b500120c3418f813d00121e4c170831f0aca2214321888110aa220c4388c030a6e02d460286eb0006087c1868199260205c40bd817917d613e427d8935034212e42008b69180e4da49f08d21176a300449d8c0c819712b4375939303de033a032c71d0355016e032805b0a9e1ea49d3879d05ce00dc00985a50d6e0bac065894e80b71e7401b801329be233c02d406580ca16940a040338f2600ca042c213010907a621f81e880cf0ecc03341218cd20482059c0030165009635d80248677004cb64432f80061a9a18bc00327190bfe009868c85cf004c9b642a980264bca010c02105fd0a3e18b86d483f7129c0fd42358d8215b2111c003268507c6005841f02fd076604a80c883630f4c19d833d0361033e256971703e103264258d3e818f12b4b8c40c58a36032406780270a360a440ec80c5044614ec0638eac8447146c14882e72bbd03160ec80270a360a4400991891376033c0628083065e0aa44ca800109e6083407f828e818b004c37d86170a6e3f5c75682df018a098c25385070002574432584290826390c80282730aa907660098222819f009c28d80130c2e020407781d9042e033c000906b08260b442d0823483b3009c28d801303b203bc111853f05be3ab20f6c8dd03da3d120c9c4af03250d862ec900c809751948d340438096010a0aac04b02a9070e02581c282cb012c0b2425f8096097a1aec04b29f50d6e0259654848f012c1234235809608d2111c04b04450d6602593aa842b012c10a42c580960b12173c04b05cd0246025809086af012c8e543558096139a1a9c04b149d0b8602582e086a3012c75342d980960b621a7c04b09810d3602592128697012c7134349809628e21a3c04b16450ce6025921c83bb012c0ee43378096383a199c04b13fd0cbe02592b68657012c512432980965322193c04b263d0c9602592928647012cabf4321809650f218fc04b27d90c6e02592ee8633012c9e040d78096035a06cc04b01b10c560258a108623012c511430f809628aa186c04b14410c2602589e6860f012c4e84305809627ba181c04b140d0bf60258a0c85f7012c4fe42f98096280a17bc04b14150bd60258a3a85e7012c51e42f180962802177c04b146d0ba60258a3e85af012c4f642d580962752168c04b13f50b3e0258a0e8593012c50d42bd8096284a15dc04b14090ac60258a32855b012c52f42a980962772152c04b13e50a8e0258a5c8543012c51842878096296a141c04b148509ee0258a4884f3012c513427780962862138c04b13ad09b60258a2e84cf012c4ed42638096277a12cc04b13c1095e0258a3484ab012c53242418096299a11fc04b142d08c60258a448443012c525420d809612da0dcc04b1499068e0258a4683173fac1398e36820b14dc5f74073870a3eea022c045064e000c2d6405b834615bc4664037801606e408280730316004c7a792eb004e016ca1e92f30f3a00dc2a7822f045a24fc355928a83730cac082407380261e74082928903723d3ca938d810b4a01ca105c36d06de043201bc013006d08260be81db02d107fe00993ea83f3004c025820883ef004c02581fe83b3004c02581d883e7004c7a741e5972e50845c741db885610a40bf41ada84a4f342a9419f80260b020c9c00b02fd06060c093a709a905fe009868e82e7004c98a413386523dba08fc02718190326009863e810b030435840678e1e151a031c24505950076375821b018214fc770810f04e6038c0f681ef1e96125c08e84f9085e04c427084f508e500660a8814f00c5005e07487652416200c19c85b68027005c37d8013085603240b981688027004ca288018802f) (q (ReplayFast.packedGroup 6 0x40e0098be08203004c13d40fb802609e2079c01304c503ae0098aca81b7004c61a40d9802631e206bc013189903560098be281a7004c12a40cd8026090205fc013047d02b60098bce814f004c54e40a380262f12050c0131885027e0098c6e812f004c56d408f802631ea046c01317c901ce02081c880d3004c4d4820c80c300a40ad404b8b6245541f68da704763fda021c0431ffe276437d800f027600a402083290685011e3d081028087108c8188f2b0616109473b965b1c9209ac014802d083e000441c81f9001e01f433894770822402201ec013069500de009820c80530afc01b8029004e0104a2881c9008d00a601b8029007a1694020804303a209842a64029806e00a404994510b4a012a01ec03701a600a415f800f0b4a0ae4020809305564a6c01e804ba86a178a01ec0a70a46153411a80d90a1206dc079804b00c200f41c280688097012c7c94069802602d462c82f509521e340008f4525d6038c074875b179d01860348fba807b00f40258061070a01a67e084df1e29018605a862108be0ba400080cf0fba4bac071875b17a5012e7cc84df1e1100f67c98f1b1f763fdc189838502ba20244128621079100a6020804b0392004c01b806901a600a401e8083057e003c15c80b50d820184310846918aa01cc7c940698096010401381c88097012c01482bf001e0ae405a802703a60182025c029057e00dc0208047812e010e2ab854f0e8a05d41908cc3251500f6a2882bf057201047ef800f016a0a7423481c9004e018201bc0370572010415f80b5007a010c24595270052012a021c037057e023c009803d01061e5c01b82b9016a0a8c256804327a63d12021c2a301d203ac27982b5190d00f60218037857e003c15c8093016a009ca28803700c23c949288ecd0a9a1acc268850902122fcc01e8047085202fc00e81e700d101860098083058a091c000820d0fba03ea025c17503920c8488a8663053a13cc009852301061f741a440438026010415f80432a4e00a406c81c901420d5c5f94043a8a2024c8d0403d80260d2c05f83188077004c209820d1fe211e42138138805f003c23683f10ba23aaa007c00f1c8e063c011400fa8a2003a011d4510046003c7234023884a3ff4794819708563f6c817909d004640cc01784251ff900be0098f29012a36647e3812f00764ff418585a5005e023426f90250852106c355800128de00f40e1402f87ee48c484e842b205d008e0cb897f1fb63f1c18e95f709a24092007c00f001640ba007c0130046010c7fe800f07e2264c2099007041a014c23c84871112213c3e0802f0ba2409426e903306620602017cf292be2137c3689025036a3f6a007c013005e0f9c04987a11e5257c40468f9f09be104c1139025041a401c007813308f2014c8098fc71bfa027c097944480873ff45f687c900c2024c0208f290392137c013804b2049008e0098ffd00d6008c20984270b6a11e410640239ffa2fb43e4806100821e8405381c90a1e07447f6839d00821f240e48027014e1fd40358069001a16f2009c0430046004c05181f10a29028e0bf841f0086008c05640438326010c051800d1682033487d40a381462d04066c023033d028e06680a3084e059a051c0430fe60354237812521ea035c17f80cd0046004c3b3879d01b6155c05192a481b7008c0098cbf0201035e01180130a12264a06ac157019b03340098023217503360c98b40815f14fc08540ab81ce0442011c023085205fc21580238016008a01bc52327a606bc0824023804600340118195031200dc020834e806f51440118189032202ac01b8013032602bc06683cb08c246d40d4827d09660562066c193019a010c8d38573128d0336011817f006e0644241854d0a4608040c48193008602bc0db94510932065405582a903fe45e4268816b022e1e1c58585bd008e15744458837017e05c4b4d8b0c817f1b2c1468fc8815f327c4d38483118a1532055c0370dc5028e0218209170101a60b480cd0d41016e11180d68047010c02d809328a211bc90f8023006e004c19082650af2155c0c980d48047010c104821f0816008a02dc65b1a22016c034804319de175496040699baa4b0415c80da80b7000c193404380b6010c03481db00ba036a034c05b006e004c148855705720104a288093045607243718dbf0ddd010e02d80410086028c06c40438cd209ac02181730932016c05a80370026024c140945101b608ac13a86e30cba06dc2f982a905724f34034852308260df40e883cb01c6465c0c9835d06022c2c055912f008e127c672406980b605cc13a80410502024c2419217082601a40b1405b80b6064c0578b41232e09d4960820703b6057c2f9833b002605a495c40af8026057c1f840ab8b62177202dc173083e064c056805b017e02bc05583ca817f02fc05681ab035a016c221857304860c8c0bd91b5079502fe05f80ac835b003402d41ab815a016c2f981f30cb2561405581ff02e61e740f483ca815b004c1f8405b82e6004c0ea81db041e06b43ce85f3055207fc0b9819306aa006c134833503d210dc0f98027008609ac0098669264a104c2689451008a457484e80ad0a4608440d5892100b50846013804304d619a42b388a110320ddc1ba830b00b60a7c91241ad82f6064c8da83168357151437e8e4901ba40220bdc01328a2) (ReplayFast.packedGroup 6 0x2fa2048c03d003a519c3c1405f815200e6062816a802f00145b680138152001429b801705f6475c445883700260074571887c8027007429b80a9000a005c17d91d7111620dc00980ef10fa000c10f81d8802f005c00e8537007a1e0c1af803500b9005e009801d0a6e02a41388017152a00f410e9659111620dc43e835f001245dc1b48a6f028a2a8a00bc53701521934009803d000a031400e821d0f0604544a0965910fe46c401c801704e2017c03682ca80bf09bcb54805e802f596443f91b1110e1934ace89410f2e1f740df935b23b616dc04c83890716092400b86f906ea454c6d34039815200f400e821d2cb221fc8d8878306be001417d803915c5004e009800880db0a2403e406580da02aa01cc64d037e5a6401c85b680c70a4c03e4013803a4cfc00e80ed0a7606dc01e800522ee018c0b08ae300260004048936e80c703b406e80fb00ca031407d8217015200f429d9659003a01f4144917706be2214455887f236203c4167864d10ca173c03191e480cb0d7c00e8065028a0cb2032c0a905b60e940a2806517d103ee00e9177042e02a401e853b2cb22214321800505f634fc04280f109de2daa078c53b01521e5c01e87e10182201c05c894912960062076c0ed000a06dc29d855701e200748bb835f036e02a407d830f04961f8416d9587028a2c5a07dc6c5077e193a078c6e306b60a4402c8efe81bb0374076d33f003903761b4801c81871bb41b58360815300f405440b9818205ba054c0a9003902d604a9300815300243cd80fb043600140409351110a222c32188372d360f8c02a835f027e0514082852f016a03040b4409d8f3219340a385b704e61a7a03ec029058101c60388c7d0442036403e8acd013a1ecc5ed409d80e231f411080d9095a01f456680c3172e03b46898c4e80fb06a418b80d9044201c463e825f12fa2214455898b17b601f4630888110aa14f40e784ad016a25dc23a407d81b208840388c7d04be25f444288ab039e1e5cb20407184420364038801d004e2b343f0853f17b601f40d99355037a2e5a03ec0d90f2e088462784490d8501c60f080d918d60c2c11087e117b601f46898c4f0a6e088406080d904be1d04440819d0f2e12b446e8151029e2214455864310aa220c43884fd133a266c0878cd9010a07bc07280e70f4a4594038861f0c3210ec23995f7013a19e46fe84f718e1027644188710ec613e463840718e82220442a80712b3901f611080c101b2097c29b8741110a190c44088550f2e12b427e899b172e043c66c808503da559431280e501ce00b40a780718c8e10ec23a40178c9a03a41e981b1002d01260028080806b00d42148048806b10a40008095006a10940cb81251f9a04ec1b98156806b117c0fb800e800b00140629451012600d485d4049818a026a01ac185031a0122002c0dd0556031400280352cb6001415580dd018a00d4a4890e7032a062402490ba806b0aac00690e721d6010474792e9014a02541114005818a0374155803500d6332c212824d012a04f4b6d8f17249247541858005036e439c09690ea806b5144155816d067e00fc24c80c5001e01f406e841301e2477405480711d9a027401a8fbb1c7200b40b8409d9ffe010cafb902680e303140b682ab067e00fc20980f123ba02a4007807d001a09fc0388fff00863f24097923125460d0a038c2ab02da003413f80c5067e00fc20980f123ba02a424c800f00fa037401a86bd1f7638e47f882290d3a04bc01683e900a616bc0b895291e4a4a8c2868ff3079617f407187e3101e1f4c3e080111afe01c405c809d075e1c9a0b8c0830c460a3a01ac0350c1e13a44bf8845010638cc7de87c122fe176415b40a9801e0aac19f807d001a385478d8f2b1e2a3c74114869d0b5e05c476680a904fd05c61f3808303ae186c95640f1818a003c2688ecd01e105b6062800f01ba3c5c7ee8fcd0b1e25fc7db84d11faa2764afb40dd818a002c00780dd055e05b402082ab28a20ca43d08f9308a63e5206ec171001e3c647f080dd084a10a40b98fde81bb3fac2c48e37031603720b8c16d0836104c20c804a82db003c0b681710826026a0b6c00f02f605b40ba817f056608f4701417f82ea38dc212894e82eb003c0ba818f02fe3faa0c7c175001e42fc0bfc58901bb189406e417b9e320acc73e417580d64b9c0c541719d4a0acc7f04127aa32178a078c6250105026ea288bec810f00a47384061a8a2264a025c1f728a2003c014803f009602040ba80411fbe0abc7c9812d014a088a025c00f000219c40b8403f82f600fca288e38807f1bec0078001013605ec006803f04d600c473b81bb0052021a01fc6fb001e16240008671001a015413a80f100c200a40498f73010252444488f1b29421f947ff857311320b0c0938d031f260a2c025803e81e31bec00780010ce2015413a94511ee603c4751409b813605ee37d8175801e05ce22f800082e3117c7fd40f3804e03ca0b5c621001d03f690a82a68027004c07e4169802607120aac01302a9020e009808280ab004c02a416780263272040c013010104fe009813e82c7004c1a6415f80260d620aec013058d044e009811282b7004c1a9415980260d420abc01305b104ee00983248273004c66b413380260c6a092c0130631045e009879e8223004c62b410b80262f62082c0131771)))) (q (q (ReplayFast.packedGroup 6 0x1ac0634007800e2a7c0538a9709e60f34256821b0f1a1b14a7b853903960b6c0ef963b10fe1be4396866b1125001e254804724d2042c254878d00664edc00380e7018215040f6821b0dd2220442a862103be1db423b404784d6004c01d8053008e0dcc06a4047808e12a40e5801280a70314007862100a6058c5f38013008e086401d85d906e605e2029c047004e004c3cc80050076014c38484f280a70d9c1b99177178e2a7c5b081e3018214fc7b38bd0808f004c002803b017e0b4428d800f0c420b2401382d5094e43cc1b98276807700ec1848055095a004c08680a51612009c53680b1022a1e0c1d283b706be0da457e800903fa2bea022c0111e2d00ee0028ae0805f01a408f401181260044062806080230314049809b28a201140498035018a003c005812b1d3a00dc2e88413045211e468e805d213a00bc71c8ea300763fdc7f8802b109e459435281370b5e014c008888f016e02ec30c861d01e60332017c0c50016003c049805d213a011474e8229006a00bc23686a51c063a942d780531bfa130c3d186190bfe22642ef80831d2a09ac26e91d3008d01767fd846d1d5d0166a2892a4801b002c016800501020484009821d07c603140068cb905c620cc068400d800a0204062800f004e01dc1a08005004e40c40068058805b004c10580730011007e00680088027004c3cb8157005a007c038822104be31ac63a852523ae21fc9ad887517b601740be8c71249612ec62781eb0802019463080ff2e02327c21785031599019629291d710fe21641d4405d8026007c635822100e231d429291d7110621c461b81a118e1007e009879702ae00b400285d900ca0be4141806f0eba220c43f888510e222fc43a88ab01860a1413682bd00f206e402e81a3003e030c13685d90f2e1d8c3828371001208c4094808480f31b14310808b0dfd0176032802d0026055c141806f0eba22144558285057a220c45f80c304da22048d5800505f20314013805d04ce0bbc166800906f6547403e82970c8a4c3c11c917a80df14e429d81b9004e099a00fc231079e545c00f82ef06be0dc40dc81fd00110196032853700f214fc07c40658436004c01685d902ae1d0496294871106221430f86210c321d8c32488710c86019403780bd018202dc0478371001258ec0398ac71222244c35f87e3159212f40084073806a01ca047c21b002600b42ec815702f101be01680130bb2086c0ab8179002600b466c806b02ae0dc4004806f00e70d7c0028cdd20fe2e02037c5d92c760dc41af8cd900de01ac3cb8f4501ca521c3248763258a023c0f6807302ba268c4d086bf029e4a72047c5d9290e19242b4821b12222b1c35f84c301962b22039c6bb1e8a07bc06281ed029a024490f848b09a251442a783f909fa01cc09a81c12b3100ce10d80ae8027004c075802701b2027c375801301d6020c080821b011e4264001821f06be04e401a9300802700b40ab8005010203643c98013027202ac009835f013e1bac04180a9001214ec08094fd110246ac4418871043609cc91d86c5011e07f40594013813e1bac04180a9001214ec08094fd110246ac44188bf102621c410d80330026023c055969f068a036c0f180b381ae067405c811d03de071a055c10129fa22143218ee08153040410d83710d96572c04f4085a20a0bba016c0b1005a29d401380851672015418291d7110a22ac4c580a901fa2bfa042cb3901522ccc02a830523ae2214455887f10b20ea44c58085165902a659c8055060a475c44288ab095a086c059810d0c42262c57f8d13164a1c3c88d83ac810b25d457f402d80aa0c148eb88850c8600b40428b2c805b02ac592819d00aa0c148eb8881235604740a687e115fe06dc1a3802d166602a41d580f715ca21544418871095a0374217843d08ea11cc30f80e1163657dc53940e181fe02cc07080ed2cfa08e42c240ed81c203fc0598485084e08e42c2825d15b9038636d82dc81bb02cc12d97010802101c11c811b03060b742c2402d92560154182892d01562c948eb887f10ea4f14a8d819d110246ac256810d0f22201c05c811d086a00b407381310f6902ae06280b301ba01f2054c0b3018a0154182821b00fa037459280ab0166031403e80a901bb02cc155892b125a0c1402a829315fe02c40a440b3800a2ba2055c02716721c3c0fd40a9964a015418287970d8629d2052c0c502d6015204cc5130839016e1bf800880830104052805a8123041c084800880ef059c2ec811280bb06cc9aa401d86de21da00bc36505d9004e37595308013002400983108013002410d8013015213cc32680170232307200bc0a90026007400b8077012a0244554805d06be21da048c013015200243f084f280ef004c58880272152024202fc523028500f63268801115e16dc33c82450b9e4792004c05f0012009c8894009807a0314054801d0012003c02f852310ee0b6c1af873701662aba01ec05f036e2b5a004c21b00be00740048077015200f42918797018a122c35d80e1016101de04c807700bd026656b805e80ef02a400e82db0152148c4c48009003a5a6c58681a700ed017e00980a923ae222c41b805f003a21f48bb8b108123004c01e801d22ee128202fc05f002e00f400e878306be051202fc0910152475c445883700be2fd40138aa3002e031400e92f700c6) (q (ReplayFast.packedGroup 6 0x22044458871116e20dc00e8b7b172e2e445cc81a100ce2e4ca128b84803b000c00280ef25ea36245c180f4801f000c19f400980223b342688090800f015424d4003801600440018009003a0d7c1178007212a01c403d80270c2200aa004c0070006146c02e8013005a003c1b98031048a00d403e818b05120f6c004864d059620044438023050e48dc12c4023801e0dcc092809c8013025c04180d3246e03a41c6887e800f0044001835f0a36001c00e8095045e021c026807f0002107c03e89d900e60214045400780060d7c28d805d005a00d403e8007007600e4476819900460024027402380261a2c02692630049000e0088003004608bc02e89d900f21ab427f4003832a0044011827506fa00d402e826b005200fc24c841f005e009c9418071008601940018036805f146c0148195031200d401f8061005e04aa032c0832a523b3436584b90336036405088150221018e13a803780ca00da011c0230052146c02c4023806a008c01f405380a600da015c30b0055001e031800680070b0c001400f8586003a00bc2c3002d022e1858126810f051400340858616060203fc30b02a901ee185814080f30c2c37240778616037a03ac15f000d01cea91800680130024112800680e30c2c371406f86164bfa036c30b15c501ae0038205001101a600383790011019660f800680bf53cc00440578466002202ad3c9000d014e15a800680a30c2c043404f915a001a024c30b22b5011e1288006807b094c003403b852a001a01cc237001100ce12780068057002400e826b065a04fc0aa80e92d32193420e906b018e033c43f8589005646c42db80510b6201d43dc87c122aa22846d383650bc10096578837306ce30ba011c013004312640e5401d8416004a00cc15919910056040801510ee2dea00ac08110ee07945cc4003800e19340078095002e0f4c001821f1096005400c8009065a00743cc8021055a095c8c586f1106220b440988932afa306c38393df05e5008604a80190012087c001884b00420ac469a86cb0541008604a821f0006212c00c832d0012000c8c58831117e0084029832b02ed00868c58831102634d40128c1a803b09b411882210f2e1bb400e88bd27b21b2c141401d9022224cabe8c1b0e0e4f7c177401986fe41fa00ac00f002e001c00c879700ae00240138015095a086c074864d083a033cb4c8099018e41ac441887f0b1200ac40991b10b6e16c402880750f721f043f79155114237e46d385e105ca55f46394019800e003c00b8799003200561af80148033146c03693b8801f005c28d80550026003c00c801d005a21dc0ad401d802e146c00c80070026015400e82db02ca489200ec055066e01f414480988033005c28d8007004e006424c802100fa0a2400e4021821a004c18382a52d5e56f493181dd0012078c16b401d8132015200cc13b0001005e00280070092005c01380ef00321f842cf4019809200140908017004e03bc003864d003a0df40be8019002a0be417b830306de43fc931800910fe0bc48d881f51c32091409140198242005400c82f8803b1f8400dc2f90666006699f8302802f01240028007002e025400c8003043e0314011884b00360dfc00e82f905fa0ccc0278302803b069400a401b812a087c00180c90c422e6443b82fc8033006401c8048803300641cf8049000a2e6431380ee8033001400b8049000e0dfc00c8b9905fa1e6481f84ad23ae221c01e4019800e001402480ef00321ecc17c4019800a03bc003804900320efc92f401986061ecc5d24017800a2bdc0098049000a005c00680ee802f4b1c2cf4015895a261c01e4007800e006c00a8bdd00d600240858797057a00740138a9707561b0a00ac01b17ba011c01d801b003213cc034806b00121b2c15e810b083a220c45f80171782005406281cd06fa01f414d822f004201ec83e401b8066019400d40338066006e00c801a80670024019836f10ee017a019c007011a01ac004803309e501ae0328018806700cc05395bd01a900ce00380270119006e019801a803b02b45e883151796019400e80088037001c5f34015802a006c14c86628033017c02380d512b2256c2798027153e14ec25687970182201c00c80b880cb0194034804900be0b6c0328047007600cc013837f018a01a4002805301de2d641d28b5b0e3a55d4a79848104062baa032c047045600ea019c05f000e011c01d8bdd011a21dc00e82db06be0da40048bc900d62a84001803300c901ae023803b077608ac5b1405f84ee017c00480bf057a0dbc035896305a901ae00380270591017e023803b000a08ac1684053843a031437683691a72017c67b4007800e014c00282d080a7001c029821d0579014e023803b000e09dc029805d84560022029c0bf12fa222c41b83dd0579001e02980d5000e011c01d8bdb00ba015c00483b91319015e001837f006641fc0c3805680bb00145b04053800e086c023803b0006014c256805d00661074445883700ca01ac699867b07c20da40a58b59177e0cbc02b406b808e00ec0328bc1295a002402b818720fe01a60028b5c80cb000c10f817d00fe4c0202ec053095a086c023803b06be0dfc00486c72b9621dc5eb4053808e00ec085805306fe00244a8810280a7000c10f80470076014c05a80a280a7086c3768369213213ca019c0e319de) (ReplayFast.packedGroup 3 0xc040403d800601da01dc00301dd00e600180d08033000c00c4037800601ba018c003170100be001806c805b000ca51402b800604ca014c0032459009600180488047000c2cf401d80062bda00dc003175d00560018ae68013000c5cb400780060bda000c003001200141358419084e005c00380008013000c002826b002e01a4004802701de006c02d91e5007a0254008921f010201ac256807500010026001826b002e016c8f2804700d2025402b8009000602240208053009500260018117000a020410a80ef0036005402684ad0002107c004842105a6000c002808102420854077801b002a013425692371106))) (q (ReplayFast.packedGroup 2 0xac00392f50012017c0144003800200140208013004612b496382db039600741d2803100be0052000c001001e00040cb803f04d6000c031400180020044002826b001647940018033005a011400b803b13b2009c0384017800a00040a9803d003100260208009258e006a001c003002d0036001800c8083) (q (ReplayFast.packedGroup 1 0x1401780588007002c000800d0002004401a801f243e004c002821d018a010401d8003000e578465c88330071001e00080050076000c00983730062) (ReplayFast.packedGroup 0 0x38001000a000c0178013004a00d4010803e800f0004001803700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36441 : (runProg 6 (evenMask 217) (s36441,get4 s36441 0) p36441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R (R Z7532 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4787,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5534 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6715,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3759,Z7686,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u82 Z1010 82),Z5074,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2001 u47 47),(R Z5818 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2891,Z6891,Z2891,Z2891⟩⟩,⟨⟨Z349,Z4048,Z7819,Z349⟩,⟨(R Z1282 u81 81),Z5214,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2316 u47 47),Z6154,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3093,Z7034,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4472 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5350 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2535 113),Z6424,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7553 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4815 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1856 100),(R Z5579 u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u38 Z2767 38),(R (R Z6765 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7714 u94 94),(R u65 Z221 65)⟩,⟨(R Z1070 u81 81),Z5101,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u48 Z2038 48),Z5890,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2929 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4184 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u82 Z1316 82),(R Z5245 u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4549 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,(R Z5400 u106 106),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6494 u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,(R (R Z7410 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,(R Z7586 u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z914 u81 81) 82),(R Z4851 u96 96),(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨(R Z1919 u102 102),(R Z5637 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z6800 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z3861,Z7744,(R u38 Z262 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5136 u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2095,Z6024,Z2095,Z2095⟩,⟨Z2971,Z6979,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z446 65),(R Z4292 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z5291,Z1363,Z1363⟩,⟨(R u48 Z2364 48),(R (R Z6349 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3203,(R Z7120 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z690,(R Z4684 u107 107),Z690,Z690⟩,⟨Z1517,(R Z5432 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2624 113),Z6556,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R (R Z7495 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7636 u94 94),(R u65 Z127 65)⟩,⟨(R Z964 u81 81),(R Z4893 u107 107),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1937 38),(R (R Z5730 u96 96) u124 124),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2849 127),(R Z6837 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3902,Z7767,(R Z299 u102 102)⟩,⟨Z1181,Z5193,Z1181,Z1181⟩,⟨Z2146,Z6100,Z2146,Z2146⟩,⟨(R Z3013 u124 124),Z7000,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4380 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,(R Z5325 u124 124),Z1395,Z1395⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6380 u24 24) u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3238 63),Z7162,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4766 u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5496 u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),Z6626,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3557,(R (R Z7538 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),Z4796,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),(R Z5539 u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),Z6721,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3763,(R Z7691 u94 94),(R u76 Z181 76)⟩,⟨Z1023,Z5080,Z1023,Z1023⟩,⟨Z2007,(R Z5835 u124 124),Z2007,Z2007⟩,⟨Z2902,Z6899,Z2902,Z2902⟩⟩,⟨⟨(R Z374 u24 24),Z4132,Z7830,(R Z374 u24 24)⟩,⟨(R Z1287 u81 81),Z5221,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4496,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1455,Z5360,Z1455,Z1455⟩,⟨(R u49 Z2542 49),Z6444,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z7363,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3603,(R (R Z7561 u24 24) u88 88),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4824 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5586 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2775,(R (R Z6779 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7728 u94 94),(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),(R Z5108 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z5960,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u113 Z2943 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨(R u82 Z1323 82),(R Z5256 u124 124),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u48 Z2351 48),Z6298,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3177,(R (R Z7093 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨Z2594,(R Z6504 u94 94),Z2594,Z2594⟩,⟨Z3322,Z7449,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3644,Z7594,(R u82 (R u65 Z71 65) 82)⟩,⟨Z935,(R Z4856 u96 96),Z935,Z935⟩,⟨(R u38 Z1925 38),(R (R Z5656 u96 96) u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2811 63),(R (R Z6805 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z3868,Z7750,Z275⟩,⟨(R Z1150 u24 24),(R (R Z5142 u96 96) u107 107),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R (R Z6048 u24 24) u88 88),Z2109,Z2109⟩,⟨Z2979,(R Z6984 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z452 65),Z4313,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R Z5297 u106 106),Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R (R Z6356 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3214,(R Z7126 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨Z1525,Z5442,Z1525,Z1525⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R (R Z7500 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7644,Z139⟩,⟨(R Z969 u81 81),(R Z4903 u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1941 38),(R (R Z5735 u96 96) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2859,Z6846,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3980,Z7799,(R u15 Z308 15)⟩,⟨Z1248,(R Z5197 u96 96),Z1248,Z1248⟩,⟨Z2156,(R (R Z6116 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3018,Z7014,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z497 76),Z4404,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1401,(R Z5329 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4770,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5509,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z6650,Z2680,Z2680⟩,⟨Z3501,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7543 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4801,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5563,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2744 113),Z6729,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3769,(R Z7696 u94 94),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1048,(R Z5086 u124 124),Z1048,Z1048⟩,⟨Z2025,(R Z5846 u106 106),Z2025,Z2025⟩,⟨(R Z2909 u88 88),Z6928,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4145 u96 96),Z7839,(R Z378 u24 24)⟩,⟨Z1292,(R Z5228 u106 106),Z1292,Z1292⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R u63 Z3137 63),Z7076,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4524 u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1471,(R (R Z5367 u96 96) u107 107),Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6452 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7565 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u82 Z904 82),(R Z4831 u106 106),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u38 Z1873 38),Z5597,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2790,Z6792,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7733,(R u65 Z239 65)⟩,⟨Z1086,Z5115,Z1086,Z1086⟩,⟨(R u100 Z2063 100),Z5978,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2953 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4225 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1334 82),(R (R Z5262 u96 96) u107 107),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u38 Z2356 38),Z6312,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3194,Z7097,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R Z4644 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,Z5418,Z1509,Z1509⟩,⟨(R u49 Z2598 49),(R Z6528 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7468,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,Z7614,(R u1 Z91 1)⟩,⟨Z949,Z4880,Z949,Z949⟩,⟨(R u38 Z1929 38),(R Z5662 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2823 63),Z6812,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z285,Z3878,Z7755,Z285⟩,⟨Z1155,(R Z5173 u106 106),Z1155,Z1155⟩,⟨(R (R Z2133 u106 106) u107 107),Z6064,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z2986,(R Z6989 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z477,(R Z4344 u106 106),Z477,Z477⟩,⟨Z1376,(R Z5310 u124 124),Z1376,Z1376⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6364 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3224,Z7133,Z3224,Z3224⟩⟩,⟨⟨Z706,Z4751,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5452 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6594,Z2652,Z2652⟩,⟨Z3418,(R (R Z7504 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3719,Z7659,(R (R Z163 u12 12) u36 36)⟩,⟨Z980,Z5060,Z980,Z980⟩,⟨(R u38 Z1945 38),(R (R (R Z5741 u96 96) u107 107) u124 124),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2871,Z6870,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z4004,Z7805,(R u79 Z331 79)⟩,⟨Z1264,Z5203,Z1264,Z1264⟩,⟨Z2203,Z6130,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z7019,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨Z1409,Z5335,Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4776,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),Z6670,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3519,(R (R Z7522 u24 24) u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,(R (R Z7548 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4811 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5569 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u38 Z2756 38),Z6742,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R Z7708 u94 94),(R u1 Z200 1)⟩,⟨Z1057,Z5094,Z1057,Z1057⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨(R u49 Z2914 49),Z6942,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z392,(R Z4164 u106 106),Z7852,Z392⟩,⟨Z1300,Z5235,Z1300,Z1300⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4544 u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1495 u94 94),(R Z5372 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6464,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7577,(R u65 Z63 65)⟩,⟨(R u82 Z908 82),(R Z4842 u106 106),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1891,(R Z5607 u96 96),Z1891,Z1891⟩,⟨(R Z2800 u102 102),(R (R Z6796 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z255,Z3848,Z7739,Z255⟩,⟨(R u82 Z1108 82),Z5126,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2083,(R Z5988 u94 94),Z2083,Z2083⟩,⟨Z2961,Z6972,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4268,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5267 u96 96),Z1349,Z1349⟩,⟨(R u48 Z2360 48),Z6338,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3198,(R Z7107 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z677,(R Z4664 u106 106),Z677,Z677⟩,⟨Z1513,Z5428,Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7621,(R u65 Z116 65)⟩,⟨Z953,(R Z4886 u106 106),Z953,Z953⟩,⟨(R u38 Z1933 38),Z5706,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2840 127),Z6817,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,Z7763,(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z6080,Z2142,Z2142⟩,⟨Z2991,Z6995,Z2991,Z2991⟩⟩,⟨⟨(R Z482 u12 12),(R Z4361 u124 124),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1390,Z5314,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6372 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u94 94),Z7150,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z715,Z4756,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5461 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6614,Z2665,Z2665⟩,⟨Z3456,(R (R Z7509 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3738,Z7669,(R (R Z167 u12 12) u36 36)⟩,⟨(R u82 Z1000 82),Z5070,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1977,(R (R Z5750 u96 96) u124 124),Z1977,Z1977⟩,⟨(R Z2884 u24 24),Z6881,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4028 u107 107),Z7813,(R u79 Z341 79)⟩,⟨Z1273,Z5208,Z1273,Z1273⟩,⟨(R (R Z2212 u44 44) u47 47),Z6138,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3080,Z7026,Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4448 u107 107),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1422,Z5340,Z1422,Z1422⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4783,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1729 38),(R Z5525 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2701 49),Z6702,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,(R (R Z7527 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R (R Z7533 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4788 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5535 u96 96) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3760,Z7687,(R u100 Z177 100)⟩,⟨(R u82 Z1011 82),Z5075,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2002 u47 47),(R Z5820 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2896,Z6893,Z2896,Z2896⟩⟩,⟨⟨Z353,Z4124,Z7822,Z353⟩,⟨(R Z1283 u81 81),(R Z5215 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2317 u47 47),Z6156,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3094 u44 44),Z7035,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z593 76),Z4484,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z5351,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6426,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3598,(R (R Z7554 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4819 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5580,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2768,(R Z6768 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R Z7717 u94 94),(R u65 Z225 65)⟩,⟨(R Z1071 u81 81),Z5102,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u48 Z2039 48),Z5918,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2930 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4188,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1317,Z5246,Z1317,Z1317⟩,⟨Z2348,Z6288,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4551 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R (R Z5401 u106 106) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2575 113),(R Z6496 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7587 u94 94),(R u65 Z68 65)⟩,⟨(R u82 (R Z915 u81 81) 82),(R (R Z4852 u96 96) u106 106),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R Z1920 u102 102),(R Z5650 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2805 u102 102),(R (R Z6802 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3863,Z7746,(R u38 Z263 38)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2099,Z6026,Z2099,Z2099⟩,⟨Z2976,Z6980,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z4296,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5292 u106 106) u107 107),Z1364,Z1364⟩,⟨(R u38 Z2365 38),(R (R Z6350 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3208,(R Z7121 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z691,(R Z4692 u107 107),Z691,Z691⟩,⟨Z1518,(R Z5436 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R (R Z7497 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7639 u94 94),(R u65 Z128 65)⟩,⟨(R Z965 u81 81),Z4897,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1938 38),(R Z5731 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2850 127),Z6840,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z3930 u96 96),Z7768,Z300⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨Z2153,Z6108,Z2153,Z2153⟩,⟨(R (R Z3014 u106 106) u124 124),Z7008,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4392,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1396,Z5326,Z1396,Z1396⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6386 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3241 63),Z7167,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4767,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5506 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u36 36),Z6628,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R (R Z7539 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R Z4797 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1801 100),(R (R Z5540 u96 96) u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2738 113),Z6723,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3764,(R Z7693 u94 94),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1025,(R Z5081 u106 106),Z1025,Z1025⟩,⟨Z2009,Z5836,Z2009,Z2009⟩,⟨Z2906,Z6900,Z2906,Z2906⟩⟩,⟨⟨Z375,Z4136,Z7832,Z375⟩,⟨Z1288,Z5222,Z1288,Z1288⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨(R u63 Z3126 63),Z7072,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4504,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1456,(R Z5361 u124 124),Z1456,Z1456⟩,⟨(R u49 Z2543 49),Z6446,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),Z7392,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7562 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u82 Z901 82),Z4825,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5587 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2781,Z6783,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7729 u94 94),(R u65 Z233 65)⟩,⟨Z1076,Z5112,Z1076,Z1076⟩,⟨(R u38 Z2046 38),Z5968,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2946 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4209 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,Z5257,Z1324,Z1324⟩,⟨(R u48 Z2352 48),(R Z6306 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3184,(R (R Z7094 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z656 79),(R Z4628 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R Z5415 u124 124),Z1506,Z1506⟩,⟨(R u49 Z2595 49),(R Z6512 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z7451,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7595,Z88⟩,⟨Z940,(R (R Z4857 u96 96) u124 124),Z940,Z940⟩,⟨(R u38 Z1926 38),(R Z5658 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),(R Z6807 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z276,Z3873,Z7751,Z276⟩,⟨(R Z1151 u24 24),(R Z5145 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2128,Z6052,Z2128,Z2128⟩,⟨Z2981,(R Z6985 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z455,Z4315,Z455,Z455⟩,⟨Z1370,(R Z5300 u107 107),Z1370,Z1370⟩,⟨Z2384,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2384,Z2384⟩,⟨Z3215,(R Z7127 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z695,(R Z4724 u124 124),Z695,Z695⟩,⟨Z1553,(R Z5443 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7645,Z141⟩,⟨Z970,Z5057,Z970,Z970⟩,⟨(R u38 Z1942 38),(R (R (R Z5736 u96 96) u106 106) u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2860,Z6847,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3984,Z7801,(R u15 Z309 15)⟩,⟨Z1259,Z5200,Z1259,Z1259⟩,⟨(R Z2158 u44 44),Z6118,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3024 63),Z7015,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4412,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1403,Z5332,Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z7304,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4771,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),Z6652,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3505,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7544 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4802 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5564 u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2745 113),Z6730,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3771,(R Z7697 u94 94),(R u100 Z186 100)⟩,⟨Z1051,Z5087,Z1051,Z1051⟩,⟨Z2027,(R (R Z5850 u106 106) u124 124),Z2027,Z2027⟩,⟨(R Z2910 u88 88),Z6929,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4147 u96 96),Z7841,(R Z379 u24 24)⟩,⟨Z1294,Z5232,Z1294,Z1294⟩,⟨Z2331,Z6248,Z2331,Z2331⟩,⟨(R u63 Z3138 63),Z7078,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4528 u96 96) u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1490,(R Z5368 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6454,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7401 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7566 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u82 Z905 82),(R Z4832 u107 107),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u38 Z1874 38),(R (R Z5601 u96 96) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2792,(R (R Z6793 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z244,Z3842,Z7734,Z244⟩,⟨Z1096,(R Z5116 u96 96),Z1096,Z1096⟩,⟨Z2066,Z5982,Z2066,Z2066⟩,⟨(R u113 Z2955 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4236,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1337 u94 94),(R Z5263 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2357 38),Z6318,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3195,Z7099,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z5419,Z1510,Z1510⟩,⟨(R u49 Z2606 49),(R Z6530 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7616,(R u1 Z92 1)⟩,⟨Z950,(R Z4881 u124 124),Z950,Z950⟩,⟨(R u38 Z1930 38),(R (R Z5691 u106 106) u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),Z6814,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,Z3879,Z7756,Z287⟩,⟨Z1168,(R Z5175 u106 106),Z1168,Z1168⟩,⟨(R Z2134 u106 106),Z6066,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,(R Z6991 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z478,(R Z4348 u107 107),Z478,Z478⟩,⟨Z1382,Z5311,Z1382,Z1382⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6366 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3225 u94 94),Z7134,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z708,Z4752,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5453,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,Z6596,Z2654,Z2654⟩,⟨Z3420,(R (R Z7505 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3722,Z7660,(R Z164 u36 36)⟩,⟨Z990,Z5061,Z990,Z990⟩,⟨(R u38 Z1946 38),(R (R Z5742 u96 96) u107 107),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2880,Z6873,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),(R Z4008 u96 96),Z7806,(R u79 Z334 79)⟩,⟨Z1265,Z5205,Z1265,Z1265⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z7020,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4428 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z5337,Z1412,Z1412⟩,⟨(R u113 Z2526 113),Z6402,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4777 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5519 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2692 100),Z6672,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3521,(R (R Z7523 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7549 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4812,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5570 u106 106) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2757,Z6746,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R Z7710 u94 94),(R u1 Z201 1)⟩,⟨Z1058,(R Z5095 u106 106),Z1058,Z1058⟩,⟨(R u48 (R u38 Z2032 38) 48),(R Z5868 u124 124),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u49 Z2920 49),Z6945,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z394,(R Z4168 u107 107),Z394,Z394⟩,⟨Z1301,(R Z5236 u96 96),Z1301,Z1301⟩,⟨Z2343,Z6264,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4545 u96 96) u124 124),Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z5390 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6480,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7407 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R Z7581 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R Z911 u81 81) 82),Z4846,(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨Z1897,(R Z5625 u106 106),Z1897,Z1897⟩,⟨Z2801,(R (R Z6797 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u38 Z256 38),Z3854,Z7740,(R u38 Z256 38)⟩,⟨(R u82 Z1109 82),(R Z5127 u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2084,Z5990,Z2084,Z2084⟩,⟨Z2965,Z6974,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4272 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R Z5285 u106 106),Z1350,Z1350⟩,⟨(R u48 Z2361 48),Z6344,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3199,Z7112,Z3199,Z3199⟩⟩,⟨⟨Z683,(R (R Z4668 u106 106) u124 124),Z683,Z683⟩,⟨Z1514,(R Z5429 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2621 113),Z6537,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R Z7491 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,Z7628,(R u65 Z117 65)⟩,⟨Z960,(R (R Z4887 u106 106) u124 124),Z960,Z960⟩,⟨(R u38 Z1934 38),(R Z5707 u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),Z6828,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3883,Z7764,(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),(R Z5190 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z6088,Z2143,Z2143⟩,⟨Z2998,Z6997,Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R Z4363 u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,Z5315,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6374 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),Z7154,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4757 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1619,(R (R Z5462 u96 96) u124 124),Z1619,Z1619⟩,⟨(R Z2668 u36 36),Z6616,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R (R Z7510 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3739,Z7671,(R u76 Z172 76)⟩,⟨Z1004,(R Z5071 u124 124),Z1004,Z1004⟩,⟨Z1978,(R Z5751 u96 96),Z1978,Z1978⟩,⟨(R Z2885 u24 24),Z6883,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,Z7814,(R u79 Z343 79)⟩,⟨Z1274,Z5209,Z1274,Z1274⟩,⟨(R (R Z2214 u44 44) u47 47),Z6140,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3082,Z7031,Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4452,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1423 76),(R Z5341 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2531 113),Z6414,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4784,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1730 38),Z5529,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2705 49),Z6706,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3528,(R (R Z7528 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R (R Z7535 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4791,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R (R Z5536 u96 96) u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),Z6718,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3761,(R Z7689 u94 94),(R u76 Z178 76)⟩,⟨(R u82 Z1012 82),Z5076,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2004,(R (R Z5821 u106 106) u124 124),Z2004,Z2004⟩,⟨Z2897,Z6894,Z2897,Z2897⟩⟩,⟨⟨Z360,Z4125,Z7828,Z360⟩,⟨(R Z1285 u81 81),Z5219,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2318 u47 47),Z6164,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3096 u44 44),Z7036,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4488 u106 106),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,(R Z5352 u96 96),Z1452,Z1452⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6436,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3263 127),(R Z7350 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,(R (R Z7555 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4820 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5584 u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2769 38),Z6775,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7719 u94 94),(R u65 Z226 65)⟩,⟨(R Z1072 u81 81),Z5103,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2040,Z5956,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z404 u88 88),Z4200,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1318,(R Z5247 u96 96),Z1318,Z1318⟩,⟨(R u48 Z2349 48),Z6292,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3165 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4552 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5402 u106 106),Z1503,Z1503⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6498 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,Z7445,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3641,Z7590,(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R (R Z4853 u96 96) u107 107),Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5652 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R (R Z6803 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u38 Z266 38),Z3864,Z7747,(R u38 Z266 38)⟩,⟨Z1141,(R Z5140 u96 96),Z1141,Z1141⟩,⟨Z2107,Z6028,Z2107,Z2107⟩,⟨Z2977,Z6981,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z4304,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5295 u106 106),Z1366,Z1366⟩,⟨(R u38 Z2366 38),(R (R Z6352 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3209,(R Z7124 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z692,Z4700,Z692,Z692⟩,⟨Z1519,Z5440,Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6564,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z7498 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7641 u94 94),(R u65 Z129 65)⟩,⟨(R Z966 u81 81),(R Z4901 u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1939 38),(R (R (R Z5732 u96 96) u106 106) u107 107),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2852 127),Z6842,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3946 u106 106),Z7772,(R u15 Z302 15)⟩,⟨Z1236,Z5195,Z1236,Z1236⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R (R Z3015 u106 106) u124 124),Z7009,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z491,(R Z4396 u106 106),Z491,Z491⟩,⟨Z1398,Z5327,Z1398,Z1398⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z6388 u24 24) u88 88),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7169,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4768,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1659,Z5507,Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z6632,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3498,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R (R Z7540 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4798,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u107 107),(R Z5541 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2739 113),Z6727,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3765,(R Z7694 u94 94),(R u100 Z183 100)⟩,⟨Z1045,(R Z5082 u107 107),Z1045,Z1045⟩,⟨Z2016,(R Z5837 u124 124),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R (R Z6918 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z376 u24 24),Z4140,Z7837,(R Z376 u24 24)⟩,⟨Z1289,Z5223,Z1289,Z1289⟩,⟨Z2328,(R (R Z6238 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z7074,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4508 u124 124),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1464,Z5362,Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6448,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7395,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7563 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u82 Z902 82),Z4826,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u100 Z1867 100),Z5595,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2783,Z6790,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R Z7731 u94 94),(R u65 Z237 65)⟩,⟨Z1084,(R Z5113 u124 124),Z1084,Z1084⟩,⟨(R u48 Z2050 48),(R (R Z5974 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2947 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4211 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1328 82),(R Z5260 u96 96),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u38 Z2353 38),(R Z6308 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3186,Z7095,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R Z6518 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7464,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7605,(R u1 Z89 1)⟩,⟨Z941,(R Z4858 u96 96),Z941,Z941⟩,⟨(R u38 Z1927 38),(R Z5660 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2815 63),Z6808,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z3874,Z7752,Z281⟩,⟨(R Z1153 u24 24),(R (R Z5146 u96 96) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6056,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z2982,(R Z6986 u94 94),Z2982,Z2982⟩⟩,⟨⟨Z459,(R Z4328 u96 96),Z459,Z459⟩,⟨Z1371,Z5304,Z1371,Z1371⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z6360 u24 24) u88 88) u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3217,Z7129,Z3217,Z3217⟩⟩,⟨⟨Z702,Z4728,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6586,Z2645,Z2645⟩,⟨Z3413,(R (R Z7502 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z147,Z3716,Z7648,Z147⟩,⟨Z978,Z5058,Z978,Z978⟩,⟨(R u38 Z1943 38),(R (R Z5737 u96 96) u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2862,Z6859,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z320 15),Z3988,Z7802,(R u15 Z320 15)⟩,⟨Z1260,(R Z5201 u106 106),Z1260,Z1260⟩,⟨(R Z2159 u44 44),(R Z6126 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),Z7016,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,(R Z4416 u124 124),Z502,Z502⟩,⟨Z1405,(R Z5333 u106 106),Z1405,Z1405⟩,⟨(R u49 Z2518 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4772,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5513,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),Z6660,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3506,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R Z7545 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4806 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1850 100),Z5565,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2750,(R (R Z6734 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3773,(R Z7705 u94 94),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1052,Z5088,Z1052,Z1052⟩,⟨Z2028,(R Z5851 u106 106),Z2028,Z2028⟩,⟨(R Z2911 u88 88),(R (R Z6932 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z380,(R Z4148 u96 96),Z7850,Z380⟩,⟨Z1295,(R Z5233 u124 124),Z1295,Z1295⟩,⟨Z2339,(R Z6252 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4532 u96 96) u107 107),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1492,(R Z5370 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2568 113),Z6456,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7567 u94 94),(R u1 Z44 1)⟩,⟨(R u82 Z906 82),(R Z4836 u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u38 Z1880 38),(R Z5605 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2794,(R (R Z6794 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z247,Z3843,Z7735,Z247⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5120 u106 106),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u100 Z2075 100),Z5984,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2956 113),Z6967,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4248 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z5265 u96 96),Z1341,Z1341⟩,⟨Z2358,Z6326,Z2358,Z2358⟩,⟨Z3196,Z7100,Z3196,Z3196⟩⟩,⟨⟨Z669,(R (R Z4652 u106 106) u107 107),Z669,Z669⟩,⟨Z1511,(R Z5420 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2608 49),(R Z6532 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3335,Z7488,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7617,(R u1 Z104 1)⟩,⟨Z951,Z4882,Z951,Z951⟩,⟨(R u38 Z1931 38),(R Z5692 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),Z6815,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3880,Z7757,Z290⟩,⟨Z1171,(R (R Z5176 u106 106) u124 124),Z1171,Z1171⟩,⟨(R Z2135 u107 107),Z6072,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z2989,Z6993,Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),Z4352,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,(R Z5312 u124 124),Z1388,Z1388⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6368 u24 24) u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3226 u94 94),Z7135,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z710,Z4753,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5457 u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,Z6598,Z2656,Z2656⟩,⟨Z3452,(R (R Z7506 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3733,Z7663,(R (R Z165 u12 12) u36 36)⟩,⟨(R u82 Z998 82),(R Z5062 u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z1948 38),(R (R Z5745 u96 96) u124 124),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2882 u24 24),Z6878,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,Z7807,(R u79 Z335 79)⟩,⟨Z1267,(R Z5206 u124 124),Z1267,Z1267⟩,⟨(R (R Z2210 u44 44) u47 47),Z6134,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3062 127),Z7021,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4440,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1418 u12 12),(R Z5338 u124 124),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2527 113),(R Z6408 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4781,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5520,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u124 124),Z6694,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3522,(R (R Z7524 u24 24) u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7550 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4813,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1854 100),(R Z5571 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2761 38),Z6747,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3797,(R Z7711 u94 94),(R u1 Z212 1)⟩,⟨Z1063,Z5099,Z1063,Z1063⟩,⟨(R u38 Z2033 38),(R Z5872 u124 124),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2921 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4172,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1304,(R Z5240 u106 106),Z1304,Z1304⟩,⟨Z2344,Z6268,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4547 u96 96) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z5394,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),Z6482,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7584 u94 94),(R u65 Z65 65)⟩,⟨(R u82 (R Z912 u81 81) 82),(R Z4847 u124 124),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨Z1911,(R Z5635 u106 106),Z1911,Z1911⟩,⟨(R Z2802 u102 102),(R (R Z6798 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u38 Z260 38),Z3858,Z7741,(R u38 Z260 38)⟩,⟨Z1112,(R Z5131 u106 106),Z1112,Z1112⟩,⟨Z2087,Z5992,Z2087,Z2087⟩,⟨Z2966,Z6975,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),Z4284,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5289,Z1351,Z1351⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6346,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3200,Z7116,Z3200,Z3200⟩⟩,⟨⟨Z688,(R Z4672 u106 106),Z688,Z688⟩,⟨Z1515,Z5430,Z1515,Z1515⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3355,(R (R Z7492 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7630,(R u65 Z118 65)⟩,⟨Z961,(R Z4888 u106 106),Z961,Z961⟩,⟨(R u38 Z1935 38),(R (R Z5725 u96 96) u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2846 127),(R Z6829 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3885,Z7765,(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),Z5191,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z6096,Z2144,Z2144⟩,⟨Z3009,Z6998,Z3009,Z3009⟩⟩,⟨⟨Z484,(R Z4364 u124 124),Z484,Z484⟩,⟨Z1393,(R Z5316 u96 96),Z1393,Z1393⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z6376 u24 24) u88 88),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u63 Z3234 63),Z7157,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,(R Z4761 u106 106),Z719,Z719⟩,⟨(R Z1628 u24 24),(R Z5463 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2669,Z6622,Z2669,Z2669⟩,⟨Z3460,(R (R Z7511 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3756,Z7672,(R u100 Z174 100)⟩,⟨Z1005,Z5072,Z1005,Z1005⟩,⟨Z1989,(R (R Z5752 u96 96) u124 124),Z1989,Z1989⟩,⟨Z2886,(R (R Z6887 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z4040,Z7815,(R u79 Z344 79)⟩,⟨Z1277,Z5210,Z1277,Z1277⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨Z3086,Z7032,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4460,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5345 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2532 113),Z6416,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4785,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),(R Z5530 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),Z6710,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,(R (R Z7529 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3555,(R (R Z7537 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4792 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R Z5537 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),Z6719,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z179,Z3762,(R Z7690 u94 94),Z179⟩,⟨(R Z1021 u88 88),(R Z5077 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2006,(R Z5822 u106 106),Z2006,Z2006⟩,⟨Z2899,Z6895,Z2899,Z2899⟩⟩,⟨⟨Z366,Z4127,Z7829,Z366⟩,⟨(R Z1286 u81 81),(R Z5220 u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2319 u47 47),Z6166,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3124,(R (R Z7054 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4492 u107 107),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1454,(R Z5356 u106 106),Z1454,Z1454⟩,⟨Z2541,Z6438,Z2541,Z2541⟩,⟨Z3264,Z7360,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3602,(R (R Z7556 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4823,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5585,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u38 Z2773 38),Z6777,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7722 u94 94),(R u65 Z227 65)⟩,⟨(R Z1074 u81 81),(R Z5104 u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z5958,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u113 Z2940 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4204,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u82 Z1322 82),Z5255,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u48 (R u38 Z2350 38) 48),(R (R Z6294 u24 24) u88 88),(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u127 Z3166 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4621 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R Z5405 u107 107),Z1504,Z1504⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6500 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,Z7447,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7593,(R u65 Z70 65)⟩,⟨Z922,(R Z4854 u96 96),Z922,Z922⟩,⟨Z1923,(R Z5655 u96 96),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3866,Z7748,(R u38 Z267 38)⟩,⟨Z1142,(R (R Z5141 u96 96) u106 106),Z1142,Z1142⟩,⟨Z2108,(R (R Z6046 u24 24) u88 88),Z2108,Z2108⟩,⟨Z2978,(R Z6982 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1367,(R (R Z5296 u106 106) u124 124),Z1367,Z1367⟩,⟨Z2367,(R (R Z6354 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3211,(R Z7125 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4704 u124 124),Z693,Z693⟩,⟨Z1520,(R Z5441 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R (R Z7499 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R Z7642 u94 94),(R u65 Z130 65)⟩,⟨(R Z967 u81 81),Z4902,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1940 38),(R (R Z5733 u96 96) u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2855,Z6844,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3970,Z7797,(R u15 Z305 15)⟩,⟨Z1247,Z5196,Z1247,Z1247⟩,⟨Z2155,(R (R Z6114 u24 24) u88 88),Z2155,Z2155⟩,⟨(R (R Z3017 u106 106) u124 124),Z7012,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4400 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,Z5328,Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z7171,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4769,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),Z6648,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3500,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3561,(R (R Z7542 u24 24) u88 88),(R u1 Z14 1)⟩,⟨(R u79 Z755 79),Z4799,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1845 100),(R Z5559 u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2743 113),Z6728,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3767,(R Z7695 u94 94),(R u76 Z184 76)⟩,⟨Z1046,Z5085,Z1046,Z1046⟩,⟨Z2024,(R Z5844 u106 106),Z2024,Z2024⟩,⟨(R Z2908 u88 88),Z6920,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z377 u24 24),Z4144,Z7838,(R Z377 u24 24)⟩,⟨Z1291,(R Z5224 u96 96),Z1291,Z1291⟩,⟨Z2329,(R (R Z6240 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z7075,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4512,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1470,(R (R Z5366 u96 96) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6450 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R (R Z7564 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u82 Z903 82),(R Z4827 u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1871,(R Z5596 u124 124),Z1871,Z1871⟩,⟨Z2788,Z6791,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R Z7732 u94 94),(R u65 Z238 65)⟩,⟨Z1085,Z5114,Z1085,Z1085⟩,⟨(R u100 Z2062 100),(R (R Z5976 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2952 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4212 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1329 82),(R (R Z5261 u96 96) u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2355,Z6310,Z2355,Z2355⟩,⟨Z3190,(R Z7096 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),Z4640,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R Z5417 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R Z6522 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z7467,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7612,(R u1 Z90 1)⟩,⟨Z948,(R Z4876 u106 106),Z948,Z948⟩,⟨(R u38 Z1928 38),(R (R Z5661 u96 96) u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2820 63),Z6810,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z284,Z3875,Z7753,Z284⟩,⟨(R Z1154 u24 24),(R Z5147 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6060 u94 94),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z2984,(R Z6988 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z466,Z4340,Z466,Z466⟩,⟨Z1375,(R Z5305 u124 124),Z1375,Z1375⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6362 u24 24) u88 88),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3220,Z7131,Z3220,Z3220⟩⟩,⟨⟨Z704,(R Z4732 u124 124),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5451,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3417,(R (R Z7503 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z153,Z3718,Z7650,Z153⟩,⟨Z979,Z5059,Z979,Z979⟩,⟨(R u38 Z1944 38),(R (R Z5740 u96 96) u107 107),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2870,Z6861,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z3996,Z7804,(R u79 Z328 79)⟩,⟨Z1262,(R Z5202 u107 107),Z1262,Z1262⟩,⟨(R Z2162 u44 44),(R Z6128 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3031 63),Z7018,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4419,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1407,(R Z5334 u107 107),Z1407,Z1407⟩,⟨(R u49 Z2524 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4773 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,Z6668,Z2686,Z2686⟩,⟨Z3517,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R (R Z7546 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4810,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1851 100),(R Z5567 u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3774,(R Z7706 u94 94),Z194⟩,⟨Z1053,(R Z5091 u96 96),Z1053,Z1053⟩,⟨Z2029,(R (R Z5852 u106 106) u124 124),Z2029,Z2029⟩,⟨Z2912,Z6936,Z2912,Z2912⟩⟩,⟨⟨Z383,Z4160,Z7851,Z383⟩,⟨Z1298,Z5234,Z1298,Z1298⟩,⟨Z2341,Z6256,Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4536 u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1494 u94 94),(R (R Z5371 u96 96) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6460,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7404 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7571,(R u65 Z62 65)⟩,⟨(R u82 Z907 82),(R Z4838 u96 96),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1887,(R (R Z5606 u96 96) u124 124),Z1887,Z1887⟩,⟨Z2797,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u38 Z251 38),Z3847,Z7737,(R u38 Z251 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5125 u124 124),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5986 u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z6968,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5266 u96 96) u124 124),Z1343,Z1343⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6336,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3197,Z7103,Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z671,Z671⟩,⟨Z1512,(R Z5424 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z6534,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3341,(R (R Z7489 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7620,(R u65 Z115 65)⟩,⟨Z952,(R Z4884 u106 106),Z952,Z952⟩,⟨(R u38 Z1932 38),(R Z5705 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2837 127),Z6816,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z294,Z3881,Z7758,Z294⟩,⟨Z1174,(R Z5177 u106 106),Z1174,Z1174⟩,⟨Z2141,Z6076,Z2141,Z2141⟩,⟨Z2990,Z6994,Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),Z4360,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6370 u24 24) u88 88),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R Z3227 u94 94),Z7136,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z712,Z4754,Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5458 u96 96) u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,Z6600,Z2658,Z2658⟩,⟨Z3455,(R (R Z7508 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3735,Z7665,(R (R Z166 u12 12) u36 36)⟩,⟨(R u82 Z999 82),(R Z5066 u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z1950 38),(R Z5746 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2883 u24 24),Z6880,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),Z7812,(R u79 Z340 79)⟩,⟨Z1268,Z5207,Z1268,Z1268⟩,⟨(R (R Z2211 u44 44) u47 47),Z6136,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7023,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4444 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1419 u12 12),Z5339,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4782 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5521 u96 96),Z1712,Z1712⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,⟨Z3524,(R (R Z7525 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7551 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4814,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5575 u107 107) u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u38 Z2765 38),Z6764,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R Z7712 u94 94),(R u1 Z213 1)⟩,⟨Z1064,(R Z5100 u124 124),Z1064,Z1064⟩,⟨(R u38 Z2034 38),Z5874,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2927 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z401,Z4180,Z401,Z401⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4548 u96 96) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5398 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2573 113),Z6492,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7409 u24 24) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7585 u94 94),(R u65 Z66 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4848,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z1918 u102 102),(R (R Z5636 u106 106) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2803 u102 102),(R (R Z6799 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z261,Z3860,Z7742,Z261⟩,⟨(R u82 Z1121 82),Z5135,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2089,Z5996,Z2089,Z2089⟩,⟨Z2968,Z6978,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z441 65),(R Z4288 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5290 u124 124),Z1356,Z1356⟩,⟨(R u48 (R u38 Z2363 38) 48),Z6348,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨Z3201,Z7117,Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4676 u107 107),Z689,Z689⟩,⟨Z1516,Z5431,Z1516,Z1516⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R (R Z7494 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7633 u94 94),(R u65 Z126 65)⟩,⟨Z963,(R (R Z4892 u107 107) u124 124),Z963,Z963⟩,⟨(R u38 Z1936 38),(R Z5729 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2847 127),(R Z6836 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3886,Z7766,(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),(R Z5192 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z6098,Z2145,Z2145⟩,⟨(R (R Z3012 u106 106) u124 124),Z6999,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z485 u12 12),Z4368,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,(R Z5320 u106 106),Z1394,Z1394⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z6378 u24 24) u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4765,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1629,(R (R Z5492 u106 106) u124 124),Z1629,Z1629⟩,⟨(R Z2670 u36 36),Z6624,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3758,Z7683,(R u76 Z175 76)⟩,⟨Z1006,Z5073,Z1006,Z1006⟩,⟨(R Z1999 u47 47),(R (R Z5817 u106 106) u107 107),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2888,(R Z6890 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z346 79),(R Z4044 u124 124),Z7817,(R u79 Z346 79)⟩,⟨Z1280,(R Z5211 u96 96),Z1280,Z1280⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z7033,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1434 76),Z5349,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4786,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5531,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z6712,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7530 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36441 ok36441)
