import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s35657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 738667307118788620) (lf 57349)) (node (lf 10805813393) (lf 878307492667850806) (lf 9003002007648207601732) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 1117002666804314152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 90166329114644) (lf 16577781927) (lf 16577781927))) (node (node (lf 22541129293829) (lf 3162443) (lf 828752495148040212) (lf 22541129293829)) (node (lf 102816082649227) (lf 1117015865977405536) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 7896071253637961613364) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211053) (lf 1004403883113906214) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892968591) (lf 3228021) (lf 7231871364596804927524) (lf 13892968591)) (node (lf 3825639445) (lf 8855419019271705673744) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147509) (lf 1004418178778546244) (lf 8121147509) (lf 8121147509))) (node (node (lf 6107144219) (lf 95668450738216) (lf 882798991359115306) (lf 6107144219)) (node (lf 8254873627) (lf 7896134290838605381660) (lf 8254873627) (lf 8254873627)) (node (lf 778319) (lf 8855446081551400173658) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 747672307484491784) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204359) (lf 3326247) (lf 7748371178268217606156) (lf 1204359)) (node (lf 1351717) (lf 1008908582051905594) (lf 1099008059235991640) (lf 1351717)) (node (lf 4899528773) (lf 1117024657037197352) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 111057050353684) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3490135) (lf 801734195516096532) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 783705503087001616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893181585) (lf 8043744285419708792884) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 1098969576328912934) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 3441023) (lf 828752497295687716) (lf 10805715081)) (node (lf 1098979476296319140) (lf 1080949679992406044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 67626206978123) (lf 8265105220901695832128) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315))) (node (node (lf 1946378253) (lf 123156241842216) (lf 9002893911361545863218) (lf 1946378253)) (node (lf 4362510365) (lf 810743593928343592) (lf 4362510365) (lf 4362510365)) (node (lf 876645) (lf 860277697908342792) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 7305649318299359805448) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 8707664920497642422284) (lf 4630618117)) (node (lf 56628540137479) (lf 1116998271643877440) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 8265006131814288850990) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 860278799299035172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 1098976173398310932) (lf 9887580933094851559428)) (node (lf 131954281660560) (lf 7379508356586416799760) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668972421186) (lf 9297996782744185028662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 882810542271004722) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 9003074047650059616292) (lf 14161436819)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 8265069196502723313736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 990907373118521426) (lf 16846119099) (lf 16846119099))) (node (node (lf 120956816408716) (lf 927848737299611694) (lf 9002893914660080746552) (lf 120956816408716)) (node (lf 1564847) (lf 981883680853491752) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 76972189450252) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7305676339897124077576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 9002893890470824935436) (lf 2617368583)) (node (lf 2751782921) (lf 1135017070347386952) (lf 2751782921) (lf 2751782921)) (node (lf 14832722117) (lf 9298239972726016966702) (lf 14832722117) (lf 14832722117)) (node (lf 2072813) (lf 105014367027236) (lf 2072813) (lf 2072813))) (node (node (lf 10537246853) (lf 3342697) (lf 108857557303316) (lf 10537246853)) (node (lf 133603213631667) (lf 7896071233846752313360) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376283332) (lf 9298276005921082507318) (lf 16376283332) (lf 16376283332)) (node (lf 8121147479) (lf 1004411580903374904) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 864780749122306076) (lf 8117396146029278461990) (lf 1761431)) (node (lf 66524816023605) (lf 9297996768450533867548) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353243) (lf 9298239987019668127816) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 1062970465587028060) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 927848737702264884) (lf 8707854095871248138296) (lf 1269903)) (node (lf 1663171) (lf 1080966172666970152) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 9002839845076273135624) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3490079) (lf 828739301008375820) (lf 548869)) (node (lf 1581217) (lf 1080963977066709046) (lf 1062958370959065158) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 1135020364117164072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584145449) (lf 105014769303572) (lf 7584145449) (lf 7584145449))) (node (node (lf 9740205152082650513412) (lf 3293515) (lf 90165859352596) (lf 9740205152082650513412)) (node (lf 1941675) (lf 1135039058432458864) (lf 1941675) (lf 1941675)) (node (lf 12322920488879339913230) (lf 9150449850652492824628) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974509) (lf 1004411579695415334) (lf 1974509) (lf 1974509))) (node (node (lf 18143082815497) (lf 3252619) (lf 8707610890496253411364) (lf 18143082815497)) (node (lf 3557072917) (lf 9150666003643397701648) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553853078) (lf 8043681241621995257920) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 990899676537126980) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537361547) (lf 107214866432040) (lf 945849386142416938) (lf 10537361547)) (node (lf 138001260044443) (lf 8043744272225569259548) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 9298239996915272777818) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 882780298318872584) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3244331) (lf 6567788564747913576460) (lf 1335435)) (node (lf 10773348927599102173218) (lf 900827140743299136) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933166948361) (lf 7084360467899201519662) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255266859) (lf 12818513940) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3342681) (lf 945849385739436052) (lf 11476770955)) (node (lf 11745452175) (lf 864770297587630096) (lf 11745452175) (lf 11745452175)) (node (lf 1974473) (lf 9298122882434240004148) (lf 1974473) (lf 1974473)) (node (lf 16577880243) (lf 882810541734133802) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 109964249595939) (lf 7305793448880598712356) (lf 3422724115)) (node (lf 31339772796967) (lf 6862972507520915324956) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 8265123235300205346880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 1099000917913403462) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129505521685) (lf 136347495235619) (lf 9002920932959310135346) (lf 51129505521685)) (node (lf 1423172670513905692) (lf 927837185984806952) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 942187) (lf 882780300131205128) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 8707601867903835865096) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 7453313345080875483148) (lf 9463472261)) (node (lf 127005875364007) (lf 1135012670153392192) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 8043681231726390607918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868458) (lf 860285396368900132) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206980094371930116) (lf 3514795) (lf 945857082320945172) (lf 1206980094371930116)) (node (lf 63225610002451) (lf 8855247882485865283600) (lf 63225610002451) (lf 63225610002451)) (node (lf 14698602707) (lf 8855301946572114755638) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 1004413779524010034) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022086335799314) (lf 1080971122617221136) (lf 8117333095634495160358) (lf 1243022086335799314)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 8265105225299742343240) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067573) (lf 1098993770618060882) (lf 8658067573) (lf 8658067573))) (node (node (lf 270351) (lf 1116988376039227438) (lf 8707755016679445807160) (lf 270351)) (node (lf 8657575969) (lf 1135006070465789992) (lf 8657575969) (lf 8657575969)) (node (lf 1990819) (lf 1004392886252634124) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 8707628889501600137224) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8117477196528920117260) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 1135020366734786638) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832722061) (lf 8264961099116549947444) (lf 14832722061) (lf 14832722061)) (node (lf 7449960495) (lf 990882084351082532) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973575) (lf 3309933) (lf 1062960569982205972) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 9150449830861283524624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 8043645209526441345082) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 990893079265796152) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 8117450189224807006246) (lf 14429642887)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 9298122896727891165262) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910172) (lf 1099008059235991647) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564823) (lf 1008905283517022260) (lf 8117459212916736180292) (lf 1564823)) (node (lf 1459205866317692932) (lf 927847081589604392) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906676901) (lf 76971720040460) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 8707745983091911983112) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 945832893064839180) (lf 548875)) (node (lf 303139) (lf 1135007172595253302) (lf 1062960569982320714) (lf 303139)) (node (lf 127008023109831) (lf 1117010363385823272) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098281) (lf 105015708942356) (lf 8121098281) (lf 8121098281))) (node (node (lf 9731907717) (lf 3457359) (lf 801731996492808212) (lf 9731907717)) (node (lf 1941669) (lf 6641530507245635469328) (lf 1941669) (lf 1941669)) (node (lf 13893165199) (lf 8265042163909842763828) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 1004418176765280294) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3187075) (lf 6789203550022498926628) (lf 1224996691971784712)) (node (lf 93091568007182266614972436) (lf 819740897712603164) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882121) (lf 9298059838636526469184) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554745) (lf 1062972120760156228) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 107215269134376) (lf 9003074050948594499626) (lf 14698111123)) (node (lf 1126004372998013082) (lf 8855419025868775440412) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450695256) (lf 9298276029010826690656) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 990866690986377224) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 8117315066942334484492) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 963877535526600768) (lf 12148056197) (lf 12148056197)) (node (lf 13490512069) (lf 9150395804158429397038) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 122610311200788) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3490139) (lf 828760191729549332) (lf 11476885643)) (node (lf 96218744414351) (lf 981863889644093456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974417) (lf 9298140896832749518900) (lf 1974417) (lf 1974417)) (node (lf 2007157) (lf 1004411579963850794) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 107212047712272) (lf 9002893903664964468772) (lf 3422773267)) (node (lf 65424633258023) (lf 9150368772665060474908) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 8855446067257749012544) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 111057050468426) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 138549404860456) (lf 8707854092572713254962) (lf 51129237020685)) (node (lf 1564735) (lf 1116988373152940072) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1004418174752014344) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 6789149491433807593480) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3244349) (lf 8707691942095406694412) (lf 13221601413)) (node (lf 1035923583015338118) (lf 963880284506996808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 9298059828740921819182) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 882795693293994020) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3228003) (lf 1098979471933243412) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 7896026197850478526480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 8855337975369133785142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 122607492595762) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 85764591607836) (lf 7231925408891845099558) (lf 1237015)) (node (lf 1515577) (lf 9150404801462079504412) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 8265123239698251857992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566557) (lf 122610311200856) (lf 8389566557) (lf 8389566557))) (node (node (lf 778255) (lf 837768497676632116) (lf 8707773031077955321912) (lf 778255)) (node (lf 1153027620231119008) (lf 927841584031383592) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 893029) (lf 860285394758287372) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 7453286321284087955464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 990868890010189836) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 1080981571400237142) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1941725) (lf 7084387492795500675124) (lf 1941725) (lf 1941725)) (node (lf 16175194287) (lf 1098983323445657636) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3457393) (lf 129749620555796) (lf 5301723143)) (node (lf 3825639475) (lf 8265042144118633463824) (lf 3825639475) (lf 3825639475)) (node (lf 48934106488855) (lf 9298023806540972556346) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 1098979471933562936) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402568) (lf 1008895937198424092) (lf 8707854085975643488294) (lf 101165808402568)) (node (lf 12953526453) (lf 9298023790048298139676) (lf 12953526453) (lf 12953526453)) (node (lf 2072797) (lf 8265123247394833252438) (lf 2072797) (lf 2072797)) (node (lf 1007727) (lf 6124949611188743929864) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 1080962874132160564) (lf 8117477227315245695044) (lf 1318945)) (node (lf 1646789) (lf 1080969471201902632) (lf 1646789) (lf 1646789)) (node (lf 1099008066820014244) (lf 990868890211549196) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391763) (lf 8707754990291166740488) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 6125057699778824273932) (lf 1204357)) (node (lf 1351843) (lf 900827140340645946) (lf 1062964968028831826) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1135026961187029032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605658701864) (lf 107758515421204) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1138699) (lf 3195219) (lf 91265370996756) (lf 1138699)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 1974479) (lf 8265069185507607035956) (lf 1974479) (lf 1974479)) (node (lf 8255332403) (lf 1004423674323501094) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 3416479) (lf 9002812838871671652388) (lf 1187983)) (node (lf 134702591025317) (lf 927827290380107804) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248486510664) (lf 8855365002464456196160) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153058410315284664) (lf 1004413780866187334) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 113262784528424) (lf 7453367409167124955186) (lf 8043618171440365453450)) (node (lf 8389140539) (lf 9298167905236374257692) (lf 8389140539) (lf 8389140539)) (node (lf 12987084341976450662432) (lf 107764958093380) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 6272631650169745866760) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 9002776796880513089548) (lf 2483101701)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 8855274920576303972398) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 134148203733012) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3277149) (lf 945853783786012692) (lf 1155085)) (node (lf 1974447) (lf 1134986279256391696) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 9150666023434607001652) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 1098983323848310826) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 837759150552727568) (lf 945846087607533604) (lf 12013723795)) (node (lf 101717107957927) (lf 7084360458003596869660) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 9298239982621621616704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739))) (node (node (lf 87971467575436) (lf 837765199141748782) (lf 7453367412465659838520) (lf 87971467575436)) (node (lf 516143) (lf 864790088797028392) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 8707610875103090622472) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 7748515293456293724172) (lf 1006706695)) (node (lf 22542605918217) (lf 1080973869248479267) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663173) (lf 8855446057362144362542) (lf 1663173) (lf 1663173)) (node (lf 1974509) (lf 909832139095752740) (lf 1974509) (lf 1974509))) (node (node (lf 10537279629) (lf 3178857) (lf 107758045659156) (lf 10537279629)) (node (lf 133602945179827) (lf 8043618164838932889616) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482309) (lf 9150548930943806783542) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 1062972119552196658) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 9002812839971183280166) (lf 5838921751)) (node (lf 35737953558569) (lf 7896044218846057807900) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 8855446071655795523656) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 129757338239064) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 878307492533633076) (lf 8707809059874974351416) (lf 1319055)) (node (lf 614467) (lf 1135007169977434152) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 882810539720867852) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 9002812823478508863496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 9003001976861882023948) (lf 13355901063)) (node (lf 11745452171) (lf 1080983770423492698) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 9150422829054728552500) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 1004396186532397094) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3506547) (lf 1099008059235991572) (lf 11745222795)) (node (lf 29140480991253) (lf 8043708236831480463376) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 9298059835337991585850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402568) (lf 1116982328255512604) (lf 7453313361573549899818) (lf 101165808402568)) (node (lf 1116998273120780468) (lf 8265042150715703230492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 8117197971152999383048) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 1135006070465912884) (lf 990899676335767620) (lf 4362346513)) (node (lf 1630279) (lf 963880277192015912) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1098983321835044876) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 945830694444744712) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 747674506507747340) (lf 90117)) (node (lf 12953329821) (lf 900827140072210486) (lf 9003074065242245660740) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 1135017065582231592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 122606552645652) (lf 15503777959) (lf 15503777959))) (node (node (lf 40134926016521) (lf 3195211) (lf 882795691481792532) (lf 40134926016521)) (node (lf 8633913991695749628042) (lf 1135030262339436640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 8043645206227906461748) (lf 43435743043599) (lf 43435743043599)) (node (lf 8657969261) (lf 882810541465698342) (lf 8657969261) (lf 8657969261))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 7453232293481722200100) (lf 7600842263877932630150)) (node (lf 7852204085) (lf 9150566924451595370512) (lf 7852204085) (lf 7852204085)) (node (lf 1108007568553951430) (lf 9298276008120105762874) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147481) (lf 107758045659199) (lf 8121147481) (lf 8121147481))) (node (node (lf 3959644179) (lf 107214061027368) (lf 8117450191423830261802) (lf 3959644179)) (node (lf 102816351084699) (lf 8043708243428550230044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 9150593986731289870426) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 765686706262409224) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3424553) (lf 738667310608580620) (lf 1335431)) (node (lf 29139809902597) (lf 1080966176089964602) (lf 9003074078436385194076) (lf 29139809902597)) (node (lf 5973286983) (lf 1135039055815114792) (lf 5973286983) (lf 5973286983)) (node (lf 7315742795) (lf 122609103093780) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3178841) (lf 828755793682972692) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 810727101253877776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079631) (lf 8265105214304626065460) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 1099000915765919782) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187977) (lf 3473791) (lf 8117396144929766834212) (lf 1187977)) (node (lf 134152566751396) (lf 1116978477548240924) (lf 134152566751396) (lf 134152566751396)) (node (lf 51133398212635) (lf 8855401031261475225664) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 1062972120894373958) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 123158389325864) (lf 9002902918560800620594) (lf 51129237069837)) (node (lf 8389140533) (lf 837765192095219752) (lf 8389140533) (lf 8389140533)) (node (lf 942181) (lf 1004393985495842824) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 7453223270889304653832) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 9002812825677532119052) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1116998268757762112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 8855301942174068244526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 1004393987374891044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206973497100812292) (lf 3440993) (lf 882806686598234132) (lf 1206973497100812292)) (node (lf 1466419) (lf 7896017190651223769104) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 7379562420672666271798) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 1004410480989077554) (lf 16980549875) (lf 16980549875))) (node (node (lf 945853788618670227) (lf 963877532305375248) (lf 6567806593440074252326) (lf 945853788618670227)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 9150512912042392404040) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1004423677276291154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120957017759884) (lf 963877534318641198) (lf 7453376419664914595896) (lf 120957017759884)) (node (lf 1581121) (lf 1008905279020367912) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 122604941901836) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 891789697939456012) (lf 4764852231)) (node (lf 3825541157) (lf 1008919579315667022) (lf 3825541157) (lf 3825541157)) (node (lf 15906463941) (lf 9298276001523035996206) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 90166329540644) (lf 1957999) (lf 1957999))) (node (node (lf 1155205) (lf 3178861) (lf 1062958370958917652) (lf 1155205)) (node (lf 133602945163411) (lf 8043645186436697161744) (lf 133602945163411) (lf 133602945163411)) (node (lf 134155184259268) (lf 7379562422871689527354) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147447) (lf 1004418177973239864) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 8707691956389057855526) (lf 12282159251)) (node (lf 66524279119913) (lf 7379562406379015110684) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 9298276015816687157320) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 1062972122370768988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 963877534721294388) (lf 9003002001051137835064) (lf 1564827)) (node (lf 1728707) (lf 1116994970222805032) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 945860934504169484) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 7305793433487435923464) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 882782497342128140) (lf 90119)) (node (lf 1843361) (lf 1080971125167358006) (lf 9003002008747719229510) (lf 1843361)) (node (lf 118211393167559) (lf 981902372551442472) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098341) (lf 122606955347988) (lf 8121098341) (lf 8121098341))) (node (node (lf 9740205152083120300036) (lf 3342667) (lf 990882084149297172) (lf 9740205152083120300036)) (node (lf 11476967565) (lf 1135039060579942512) (lf 11476967565) (lf 11476967565)) (node (lf 13893198023) (lf 9298023803242437673012) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 909832139229970470) (lf 2105585) (lf 2105585))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 9002758795676143108132) (lf 10035172900632860393480)) (node (lf 7852171301) (lf 9298275985030361579536) (lf 7852171301) (lf 7852171301)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034777) (lf 1004423676336767044) (lf 8658034777) (lf 8658034777))) (node (node (lf 12550643867) (lf 105557411561507) (lf 1062942977796276266) (lf 12550643867)) (node (lf 855786745484361882) (lf 8265105201110486532124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 891787497707831304) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3260715) (lf 6789149493632830849036) (lf 1597579)) (node (lf 10773348921001831055364) (lf 927847087293972544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899512329) (lf 7379508373079091216430) (lf 4899512329) (lf 4899512329)) (node (lf 7181262891) (lf 6376062996) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3359067) (lf 93464394285076) (lf 13624254603)) (node (lf 16040452267) (lf 900799095143464976) (lf 16040452267) (lf 16040452267)) (node (lf 1646737) (lf 8265123228703135580212) (lf 1646737) (lf 1646737)) (node (lf 16846315731) (lf 882798991828877354) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 882795692824231972) (lf 5570207763)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 8855419045659984740416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 945866978798223434) (lf 8255266907) (lf 8255266907))) (node (node (lf 2214830093) (lf 136347495456808) (lf 990889780731117618) (lf 2214830093)) (node (lf 1423205656265441332) (lf 981880382318559272) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 942115) (lf 1004410478170505224) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 9002749773083725561864) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 7748461250260765179916) (lf 11074084997)) (node (lf 127005338427527) (lf 1135014321366990912) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698537163) (lf 8265042160611307880494) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441399517284) (lf 1004400584444756004) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 86321394720907) (lf 3539297) (lf 101160975794196) (lf 86321394720907)) (node (lf 63225878437907) (lf 9150395787665754980368) (lf 63225878437907) (lf 63225878437907)) (node (lf 16309215443) (lf 9150449851752004452406) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 945860937054306354) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243022085866012676) (lf 1116982327450206224) (lf 8707628905994274553894) (lf 1243022085866012676)) (node (lf 9076653869361651925142) (lf 6863008536317934354460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 8855401035659521736776) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067565) (lf 1099000918718709842) (lf 8658067565) (lf 8658067565))) (node (node (lf 221199) (lf 1116999921649516590) (lf 7748542339243313807416) (lf 221199)) (node (lf 11806492703664705568800) (lf 837769590141796392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1597603) (lf 860278797688422412) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 9002776794681489833992) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9002920912068589207564) (lf 9597689991)) (node (lf 1400875) (lf 1135020368882270286) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 8855256909476329340980) (lf 1810629) (lf 1810629)) (node (lf 7449731119) (lf 1004423674189283364) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3342701) (lf 1098989367538040852) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 9298023783451228373008) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254355) (lf 8265006138411358617658) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130803) (lf 1004423675531460664) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 8707745999584586399782) (lf 14429905047)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 8265123242996786741326) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 1099008066416705644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826967) (lf 1008913530995081268) (lf 8707755023276515573828) (lf 1826967)) (node (lf 11953940559313576148996) (lf 963875879145439272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 105012756414476) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 9002893888271801679880) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 76971719688204) (lf 77978150488493595035746308)) (node (lf 319523) (lf 864793393975787578) (lf 1098989367538155594) (lf 319523)) (node (lf 8486466157489772093634) (lf 1135024762163740712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7583899689) (lf 101161445556244) (lf 7583899689) (lf 7583899689))) (node (node (lf 13490004101) (lf 3490127) (lf 828753594659684372) (lf 13490004101)) (node (lf 1941645) (lf 6862891436130552741904) (lf 1941645) (lf 1941645)) (node (lf 8781650092016033906830) (lf 8855337974269622157364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 105014501244966) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971768328) (lf 3219847) (lf 7231925407792333471780) (lf 1224996691971768328)) (node (lf 101716973740197) (lf 837755296490520604) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 7896134310629814681664) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283577) (lf 1098986074036666436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 109955994943523) (lf 828760193877082162) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9150566931048665137180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 9298276037806919712880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958079) (lf 1062924286098046984) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3440943) (lf 9002758782482003574796) (lf 1089541)) (node (lf 15369412773) (lf 981890282822516800) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 9297969756748374245422) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 129749620350996) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3539291) (lf 882803388063301652) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1008885487810969616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 8855446060660679245876) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867061) (lf 105014769680426) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570256915) (lf 810737552788455440) (lf 891802892078989348) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 9297942725255005323292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 9150593972437638709312) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 122609103208522) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361941) (lf 138546787147816) (lf 9003001997752602951730) (lf 6241361941)) (node (lf 532543) (lf 1135002771930857512) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 74773166751752) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 7231871349203642138632) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221798021) (lf 3277117) (lf 9002839847275296391180) (lf 13221798021)) (node (lf 1035927981061849222) (lf 981894683016511560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772246155) (lf 8265069182209072152622) (lf 15772246155) (lf 15772246155)) (node (lf 1941739) (lf 1004410480049553444) (lf 1941739) (lf 1941739))) (node (node (lf 1155211) (lf 3260771) (lf 891820483057057812) (lf 1155211)) (node (lf 92487031319405306755432466) (lf 8043600150440423374864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 9150485880549023481910) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 990896933328093234) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 89620666974236) (lf 7453286337776762372134) (lf 3691175955)) (node (lf 35737953558581) (lf 9297978754052024352796) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287716380) (lf 8855419050058031251528) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389501021) (lf 129749620555839) (lf 8389501021) (lf 8389501021))) (node (node (lf 86441664369572614215221262) (lf 878304193998700596) (lf 9002920936257845018680) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 1008906378532012072) (lf 1597507) (lf 1597507)) (node (lf 958565) (lf 1004400582834143244) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 801715506368626696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1062926485121859596) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 1117010368419266646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1810573) (lf 7379535397975390371892) (lf 1810573) (lf 1810573)) (node (lf 16040943823) (lf 1098968476817285156) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3482023) (lf 134148203937812) (lf 5301985295)) (node (lf 3557187621) (lf 8855337954478412857360) (lf 3557187621) (lf 3557187621)) (node (lf 65426915254295) (lf 8043681238323460374586) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 891820484734795844) (lf 16577880279) (lf 16577880279))) (node (node (lf 10738647176) (lf 1008913529384468508) (lf 9003074048749571244070) (lf 10738647176)) (node (lf 136902151184565) (lf 7600959364060951412764) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810589) (lf 8855419057754612645974) (lf 1810589) (lf 1810589)) (node (lf 974959) (lf 7231754255613330292744) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 1116991674574110772) (lf 8707773037675025088580) (lf 2214830097)) (node (lf 13490495621) (lf 1116998268757737512) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 1004423672578670604) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 9002902895471056437256) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 6789140486433576091660) (lf 1335429)) (node (lf 1368227) (lf 927843788759089210) (lf 9003074072938827055186) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1080987063388209192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160192310947151912) (lf 122608700391444) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1006739467) (lf 3227987) (lf 990883183660941332) (lf 1006739467)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695889) (lf 8855364995867386429492) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 1062954526560845862) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 3506557) (lf 7231952429390097743908) (lf 9731940489)) (node (lf 101167217918116) (lf 963856087935942684) (lf 101167217918116) (lf 101167217918116)) (node (lf 1549304248956297288) (lf 9150512907644345892928) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 136905708437688) (lf 1004418178912763974) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 117660831105064) (lf 882803389405626418) (lf 1286173)) (node (lf 3959857181) (lf 9150666010240467468316) (lf 3959857181) (lf 3959857181)) (node (lf 17248821469) (lf 122609640030271) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 6567779555349635563528) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 6789203536828359393292) (lf 4630585349)) (node (lf 30239724199943) (lf 1080969474624847936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 134153237331988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559947) (lf 3293533) (lf 97862440861716) (lf 15944059559947)) (node (lf 1581201) (lf 8043564121643404345360) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 9298239976024551850036) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 1098971775352168490) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 990882084149723172) (lf 14161207443)) (node (lf 101717107957911) (lf 7379508363183486566428) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 9298276011418640646208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 1098989367538212938) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084556) (lf 864786796906020910) (lf 882806687940509752) (lf 990879889489084556)) (node (lf 1581247) (lf 900818886352863272) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 9002758780282980319240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 882782498684698636) (lf 1543577607)) (node (lf 2751782949) (lf 1080973869248479299) (lf 2751782949) (lf 2751782949)) (node (lf 1810635) (lf 9150593962542034059310) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 1004413778584485924) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3211625) (lf 990899676335603732) (lf 10537279629)) (node (lf 102816485367955) (lf 9297996761853464100880) (lf 102816485367955) (lf 102816485367955)) (node (lf 134155184259268) (lf 9150593966940080570422) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 1098983324385181746) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237139) (lf 878300893853155356) (lf 7231952430489609371686) (lf 1237139)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810651) (lf 9150593976835685220424) (lf 1810651) (lf 1810651)) (node (lf 141304224719085) (lf 134153237332056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 900818886352863267) (lf 990893079266000952) (lf 1564833)) (node (lf 680003) (lf 864793387331960872) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 882782499154460684) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 7231952413996934955016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 9003074034455920082956) (lf 13356032135)) (node (lf 15772016811) (lf 1117012567442522202) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 9297996781644673400884) (lf 15906414733) (lf 15906414733)) (node (lf 16040714415) (lf 860285396503117862) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3539315) (lf 6272640672762163413028) (lf 13892706443)) (node (lf 64324987412517) (lf 9150512881256066826256) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 9298086856935755857978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 1004413780731969604) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349341832) (lf 1116999920441557020) (lf 828755795830571050) (lf 12349341832)) (node (lf 1531963) (lf 8855337961075482624028) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8707493781512778776584) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 1135014320561684532) (lf 1062957271447437380) (lf 6509830161)) (node (lf 47834058006599) (lf 981894675969933352) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 1098955282677751820) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 990866690986934280) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 765688905285664780) (lf 155653)) (node (lf 15100813469) (lf 963877534855512118) (lf 909835982286176326) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 963883575726948392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 105014500835348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9740205138888510980100) (lf 3244363) (lf 891802890870751252) (lf 9740205138888510980100)) (node (lf 1400997) (lf 1135030264486920288) (lf 1400997) (lf 1400997)) (node (lf 12322848423038629232654) (lf 8265006135112823734324) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723052) (lf 882796792805621798) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 3309941) (lf 747687704002871332) (lf 1187857)) (node (lf 31339638464533) (lf 9150593946049359642640) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 7600959383852160712768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034805) (lf 107758515585092) (lf 8658034805) (lf 8658034805))) (node (node (lf 6107389979) (lf 98966985670696) (lf 8707746001783609655338) (lf 6107389979)) (node (lf 138001260109995) (lf 8265069172313467502620) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 9298167939321234718810) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 801715503818244104) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3457321) (lf 8707601870102859120652) (lf 1597575)) (node (lf 55528894308389) (lf 1116994973108994106) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528713) (lf 1135043453861691432) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 115455096930324) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3211609) (lf 882798990016725012) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 819734300642836496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190289) (lf 8855401024664405458996) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 860285396771553322) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319057) (lf 3506559) (lf 8707691955289546227748) (lf 1319057)) (node (lf 134152768102564) (lf 1134992876326158364) (lf 134152768102564) (lf 134152768102564)) (node (lf 50033349713947) (lf 9150548936441364922432) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 1098987173548294214) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888187405) (lf 131952334995496) (lf 909824987169898546) (lf 18143888187405)) (node (lf 8389140509) (lf 864786790262095912) (lf 8389140509) (lf 8389140509)) (node (lf 876647) (lf 860280996443275272) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 738665111585325064) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 9150449847353957941294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 860280998322323492) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930122) (lf 3473761) (lf 891813885987192852) (lf 1206980094371930122)) (node (lf 32439284441139) (lf 8043591143241168617488) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 7600923349557583544374) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 891817741525762098) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931262867980292) (lf 981891930814890000) (lf 7231889380094826070054) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 9298086864632337252424) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1062964968028889170) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 1008913530592428078) (lf 891813887195267128) (lf 270363)) (node (lf 4362543137) (lf 1080962874132037672) (lf 4362543137) (lf 4362543137)) (node (lf 1925283) (lf 860277698176778252) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 7748398197666958622728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 8117459182130410602508) (lf 2617434119)) (node (lf 2751766537) (lf 1080977173353726030) (lf 2751766537) (lf 2751766537)) (node (lf 13624713357) (lf 6863008549512073887796) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 122606553071652) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286285) (lf 3244397) (lf 1098987168514752532) (lf 1286285)) (node (lf 6863008549520194945170) (lf 8265006115321614434320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16376365252) (lf 7600923351756606799930) (lf 16376365252) (lf 16376365252)) (node (lf 7986896983) (lf 105015709204536) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642899) (lf 900827138327379996) (lf 9002839861568947552294) (lf 14429642899)) (node (lf 66524816023593) (lf 7600923335263932383260) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 8043744299713359953998) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 1098999263142862940) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 981883685752750132) (lf 9003074058645175894072) (lf 1826971)) (node (lf 1613893) (lf 1135009369000722472) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 945832893937762316) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 882780299661443080) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 891789696731086860) (lf 155655)) (node (lf 15100813457) (lf 1116992774085738550) (lf 9003074066341757288518) (lf 15100813457)) (node (lf 127007486189767) (lf 1008923970718318632) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584129065) (lf 105015306240020) (lf 7584129065) (lf 7584129065))) (node (node (lf 9731907719) (lf 3359055) (lf 1062939679260966932) (lf 9731907719)) (node (lf 15906201765) (lf 1135043458626453624) (lf 15906201765) (lf 15906201765)) (node (lf 13893197967) (lf 7896107282434980642868) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 6789167521225479897124) (lf 1224988445433233416)) (node (lf 7852171285) (lf 783712100156768284) (lf 7852171285) (lf 7852171285)) (node (lf 53332287348809) (lf 8855337980866691924032) (lf 53332287348809) (lf 53332287348809)) (node (lf 8120901689) (lf 1062957277017636932) (lf 8120901689) (lf 8120901689))) (node (node (lf 14698127515) (lf 105564055535656) (lf 1098971775352111146) (lf 14698127515)) (node (lf 1126004372998078634) (lf 9150548916650155622428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 70925010313305) (lf 9150666047623862812768) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023647) (lf 945830694041583624) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3309867) (lf 7231871351402665394188) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 927848738507571264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286921) (lf 7896017207143898185774) (lf 5973286921) (lf 5973286921)) (node (lf 16040960235) (lf 14965997588) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3391835) (lf 1062942977795899412) (lf 11476787339)) (node (lf 11745419407) (lf 927820693310341136) (lf 11745419407) (lf 11745419407)) (node (lf 1974497) (lf 8855419039062914973748) (lf 1974497) (lf 1974497)) (node (lf 16846315699) (lf 1004410480452206634) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 878287698908119056) (lf 8117450188125295378468) (lf 3422740499)) (node (lf 65424767508519) (lf 7379481341585722294300) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825607806998102042) (lf 9150566950839874437184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255266875) (lf 1004418179181199434) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521677) (lf 136352529055784) (lf 1062947375842787378) (lf 51129505521677)) (node (lf 1423205655862738972) (lf 1008901980485435432) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 106994141370981130044981282) (lf 1004411577682149384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 6272640657369000624136) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 828739303156154380) (lf 13221568645)) (node (lf 819750800901554310) (lf 927851487487967304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772278987) (lf 8855337970971087274030) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441600868452) (lf 860288694903832612) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731940491) (lf 3162467) (lf 990893079265738772) (lf 9731940491)) (node (lf 92484965266054652776169490) (lf 9297969740255699828752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16309248211) (lf 9298023804341949300790) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 1004418177570586674) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931262867980292) (lf 1116999919636250640) (lf 9002776811174164250662) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 9150548940839411433544) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 120959097602136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 1135002774548742190) (lf 909828285704781880) (lf 188431)) (node (lf 12953526433) (lf 864791188308672552) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 1004393985764278284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 7231925392399170682888) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 945832893468000268) (lf 10134560903)) (node (lf 58827831894059) (lf 981902379597906006) (lf 58827831894059) (lf 58827831894059)) (node (lf 1941701) (lf 9150404814656219037748) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 1062954526426628132) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3285391) (lf 1098993765584617492) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 7896107262643771342864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 8855301948771138011194) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 1062954527768805432) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376969) (lf 963877533110681628) (lf 909818390100131878) (lf 12416376969)) (node (lf 136902151184567) (lf 8855301932278463594524) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 9150593980134220103758) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204256988) (lf 630578715964833800) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564815) (lf 1080962874132037667) (lf 9002902928456405270596) (lf 1564815)) (node (lf 11953940559313576148996) (lf 981890277923356712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 76972190007308) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 891787498916200456) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1062926485121302540) (lf 1106053)) (node (lf 352291) (lf 878307492936286266) (lf 9003074068540780544074) (lf 352291)) (node (lf 7896134315035445444742) (lf 1008926169741606952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8120770601) (lf 122607894986772) (lf 8120770601) (lf 8120770601))) (node (node (lf 13490069641) (lf 3539279) (lf 882796790993436692) (lf 13490069641)) (node (lf 15906152589) (lf 7084252365015470014480) (lf 15906152589) (lf 15906152589)) (node (lf 1695945) (lf 9150485879449511854132) (lf 1695945) (lf 1695945)) (node (lf 7986896947) (lf 122606687289382) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 3375485) (lf 7305712384087305895972) (lf 9731956873)) (node (lf 134702591025331) (lf 864776894657396764) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900407449987498056) (lf 8043708263219759530048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477940) (lf 1098986069003329604) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111115) (lf 109955995164712) (lf 9002839868166017318962) (lf 14698111115)) (node (lf 4362559541) (lf 8855446047466539712540) (lf 4362559541) (lf 4362559541)) (node (lf 106390194929471084095537184) (lf 14965792788) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 1098953083653881864) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3457327) (lf 6789167508031340363788) (lf 872488965)) (node (lf 1026919682161262724) (lf 981891934036115520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512009) (lf 6863008546213539004462) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 129749620613140) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3178845) (lf 891810587452260372) (lf 13624500363)) (node (lf 1581231) (lf 1080943082922639376) (lf 1581231) (lf 1581231)) (node (lf 1080987069697294480) (lf 9150593965840568942644) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 112434676557187077582389300) (lf 990885382885965866) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 878300893047848976) (lf 9002902910864219226148) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 6715425576528734748700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 9298167925027583557696) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361933) (lf 138551552344104) (lf 9003074055346641010738) (lf 6241361933)) (node (lf 516155) (lf 819754091852234792) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1004423672310235144) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 747672310840082440) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882795696314450053) (lf 3309885) (lf 7305793435686459179020) (lf 882795696314450053)) (node (lf 8486322024707295297670) (lf 1008916278633300040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 891817740586237988) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720901) (lf 3309923) (lf 909834881834975252) (lf 86321394720901)) (node (lf 102816619602099) (lf 9150404794865009737744) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482323) (lf 9298059833138968330294) (lf 16443482323) (lf 16443482323)) (node (lf 139104664461493) (lf 1004423675128807474) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 85766403588124) (lf 8117369124431514189862) (lf 5838659603)) (node (lf 31339772813353) (lf 7084387479601361141788) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 9150566955237920948296) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 129755190755416) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 864790088797028387) (lf 945857082723811384) (lf 1319067)) (node (lf 565315) (lf 1080963973643681832) (lf 565315) (lf 565315)) (node (lf 827461) (lf 860288693293219852) (lf 827461) (lf 827461)) (node (lf 3178761) (lf 8117369107938839773192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 1098955282677694476) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1135024766928781398) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1941645) (lf 8264979113515059462196) (lf 1941645) (lf 1941645)) (node (lf 16040943791) (lf 1099000915631702052) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3506545) (lf 1062970465587003412) (lf 9731956875)) (node (lf 3557187605) (lf 9150485859658302554128) (lf 3557187605) (lf 3557187605)) (node (lf 65426781003847) (lf 8855337977568157040698) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1004411581708681284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12349341846) (lf 1080953531236483100) (lf 9002812842170206535722) (lf 12349341846)) (node (lf 16711622837) (lf 7896107269240841109532) (lf 16711622837) (lf 16711622837)) (node (lf 16980353181) (lf 9150566962934502342742) (lf 16980353181) (lf 16980353181)) (node (lf 909375) (lf 7305541231908302716936) (lf 909375) (lf 909375))) (node (node (lf 4362346525) (lf 1116999922052169780) (lf 945863679793578052) (lf 4362346525)) (node (lf 1876165) (lf 1135012667535654952) (lf 1876165) (lf 1876165)) (node (lf 843847) (lf 1062954524816015372) (lf 843847) (lf 843847)) (node (lf 3178773) (lf 909801897425715208) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 7231862344203410636812) (lf 1597573)) (node (lf 1400995) (lf 963877535123947578) (lf 1062970465587003480) (lf 1400995)) (node (lf 1646665) (lf 1117015860944044072) (lf 1646665) (lf 1646665)) (node (lf 13282196221107966115880) (lf 108858027065364) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1812045835) (lf 3277139) (lf 1062940778772611092) (lf 1812045835)) (node (lf 61026049810471) (lf 9150287701274697891856) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101190345) (lf 9150512901047276126260) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395719213236274) (lf 1062972118746890278) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731940489) (lf 3359103) (lf 7453313358275015016484) (lf 9731940489)) (node (lf 1098979476296319140) (lf 981870486713860124) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 9298086860234290741312) (lf 1794139) (lf 1794139)) (node (lf 140754200477880) (lf 108858027212870) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 15944730714125) (lf 119857706909736) (lf 8117450195821876772914) (lf 15944730714125)) (node (lf 8389091381) (lf 9298239962830412316700) (lf 8389091381) (lf 8389091381)) (node (lf 1153045214564941984) (lf 74773166194696) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 6789140484234552836104) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 7231925394598193938444) (lf 1409392645)) (node (lf 56628540203047) (lf 1080971125838446656) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 7379562416274619760686) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 134148203995156) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3318163) (lf 990889780730806292) (lf 15944059559941)) (node (lf 1974465) (lf 9150368766067990708240) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 9298276004821570879540) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566708) (lf 1099000916034355242) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 1062939679261392932) (lf 12013756563)) (node (lf 135802102669491) (lf 7600869292068403839004) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 7896134315027861192776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 115461539430482) (lf 16846250203) (lf 16846250203))) (node (node (lf 120957017759898) (lf 878307492130979886) (lf 8117450199120411656248) (lf 120957017759898)) (node (lf 1564859) (lf 927840484519739432) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 6567806576947399835656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8117450174931155845132) (lf 2617319431)) (node (lf 31338833174537) (lf 1080973874818842696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941707) (lf 9298167915131978907694) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 945860936114782244) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187981) (lf 3228009) (lf 1062957271447273492) (lf 1187981)) (node (lf 133603213615283) (lf 7379562399781945344016) (lf 133603213615283) (lf 133603213615283)) (node (lf 14765670596) (lf 9298167919530025418806) (lf 14765670596) (lf 14765670596)) (node (lf 2023543) (lf 1099000916571226162) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 819744752848519196) (lf 7453313359374526644262) (lf 1237127)) (node (lf 66524279136297) (lf 8855274910680699322396) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 9298167929425630068808) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 134148203995224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 900818886352986164) (lf 1062950674377670712) (lf 1826977)) (node (lf 1614019) (lf 900822184887795752) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1004410478438940684) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 7305739390291907379208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3342663) (lf 747687700647411732) (lf 1122313)) (node (lf 12550758539) (lf 1135026963804553306) (lf 12550758539) (lf 12550758539)) (node (lf 1062970471896088716) (lf 7379562419573154644020) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8855513644349823500462) (lf 1004400584578973734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3178869) (lf 6567788577942053109796) (lf 11745222791)) (node (lf 64324987412501) (lf 8043744265628499492880) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 9298167921729048674362) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 945863686705791044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 9002839863767970807850) (lf 1269787)) (node (lf 3959840811) (lf 9150485866255372320796) (lf 3959840811) (lf 3959840811)) (node (lf 778331) (lf 9150666042126304673878) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 9002641686692668473352) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 837769597188259894) (lf 1098986069003272260) (lf 6510092321)) (node (lf 56630687948871) (lf 1008916274136809512) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1099000914021089292) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1062924286098604040) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 801717702841499660) (lf 286725)) (node (lf 1319057) (lf 1008913531129298998) (lf 990900775847395398) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 1008919572671741992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098343) (lf 122606686879764) (lf 8121098343) (lf 8121098343))) (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 945846087204503572) (lf 79791760605864921497911300)) (node (lf 1400973) (lf 1117024662070427760) (lf 1400973) (lf 1400973)) (node (lf 12322920488879339945998) (lf 8855301945472603127860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974511) (lf 1004410480183771174) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 3342709) (lf 8117315080136474017828) (lf 9346855575561)) (node (lf 64325255864341) (lf 9298167898639304491024) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 7896107289032050409536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131097) (lf 122608700555332) (lf 8121131097) (lf 8121131097))) (node (node (lf 10537361555) (lf 102265520603176) (lf 9002893906963499352106) (lf 10537361555)) (node (lf 138001260109979) (lf 9298086840443081441308) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 9150666044325327929434) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 828737101985120264) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3162411) (lf 6272640659568023879692) (lf 1204363)) (node (lf 10773132748219717271556) (lf 1135009371618508858) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286981) (lf 6862999539014284247086) (lf 5973286981) (lf 5973286981)) (node (lf 7449960491) (lf 122609640030228) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 3277145) (lf 909820588183601172) (lf 10403029131)) (node (lf 11745452199) (lf 837748699420753936) (lf 11745452199) (lf 11745452199)) (node (lf 1843401) (lf 9150548929844295155764) (lf 1843401) (lf 1843401)) (node (lf 16577880275) (lf 860288695306485802) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 3539327) (lf 9002839860469435924516) (lf 1204243)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 9298122889031309770816) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332443) (lf 1098987168514957382) (lf 8255332443) (lf 8255332443))) (node (node (lf 2214830101) (lf 131954482479144) (lf 8117477217419641045042) (lf 2214830101)) (node (lf 8389042205) (lf 900815587817930792) (lf 8389042205) (lf 8389042205)) (node (lf 942183) (lf 1004400582565707784) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 8117306057544056471560) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 100617059360903) (lf 1135012667535654947) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 9298023799943902789678) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 765702102982148132) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094170578948) (lf 3490145) (lf 909828284765110292) (lf 1206980094170578948)) (node (lf 63225878454323) (lf 8264952072126085890064) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470512453668770955282) (lf 8265006136212335362102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1004411580500721714) (lf 16443662517) (lf 16443662517))) (node (node (lf 1243008891726479364) (lf 1008913528579162128) (lf 7453250308979743342630) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 9150395794262824747036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 8043744296414825070664) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615725) (lf 1062972121699680338) (lf 8389615725) (lf 8389615725))) (node (node (lf 270359) (lf 1080959579020197934) (lf 8117459206319666413624) (lf 270359)) (node (lf 8657575993) (lf 1116991671687872552) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 738667311078342668) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 765686709349597192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 9002902897670079692812) (lf 4764917767)) (node (lf 3825541129) (lf 1117005970372755534) (lf 3825541129) (lf 3825541129)) (node (lf 15906611403) (lf 7084369478396991160372) (lf 15906611403) (lf 15906611403)) (node (lf 7584210991) (lf 990896932388569124) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3260781) (lf 111056580591636) (lf 1171471)) (node (lf 8929061901273753084066) (lf 8855301925681393827856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 7896071256936496496698) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 122607895248952) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 882796792335859750) (lf 12282159239)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 8265105228598277226574) (lf 1843421) (lf 1843421)) (node (lf 1153060609606975708) (lf 1099000919389798492) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 981891933230809140) (lf 891820484265033796) (lf 1237135)) (node (lf 1459221259681833026) (lf 900825483422728232) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906676933) (lf 1004418175020449804) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 8117450172732132589576) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 909804095509004300) (lf 155659)) (node (lf 15101075617) (lf 1116999922186387510) (lf 945866978328461386) (lf 15101075617)) (node (lf 127008023060679) (lf 1080981565829988392) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121098313) (lf 122607492284436) (lf 8121098313) (lf 8121098313))) (node (node (lf 13490004103) (lf 3440975) (lf 1098968476816801812) (lf 13490004103)) (node (lf 1351821) (lf 702640709391581200) (lf 1351821) (lf 1351821)) (node (lf 16040714439) (lf 8043681235024925491252) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 945860936248999974) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3539321) (lf 765702102512386084) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 810733698323644444) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 9150485886046581620800) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 1062957271447494724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 105557613084712) (lf 9003001993354556440618) (lf 12550627475)) (node (lf 1126004372998078618) (lf 9298122869240100470812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800609) (lf 9298240000213807661152) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023615) (lf 74772696432648) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3326251) (lf 7453232280287582666764) (lf 1597587)) (node (lf 10773348927598900822020) (lf 963875884313002048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101460469257547055112) (lf 8855247898978539700270) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 120952655151124) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3473755) (lf 1098971775351734292) (lf 13624270987)) (node (lf 16040452263) (lf 963849490866176016) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 9150566944242804670516) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 891817740988891178) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 89619861667856) (lf 8707745998485074772004) (lf 5570224147)) (node (lf 65424767508503) (lf 8264925057125391384604) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 9298140903429819285568) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 111063492919370) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329101) (lf 138546786926627) (lf 1098976173398622258) (lf 1946329101)) (node (lf 1423205656265392156) (lf 1080959575597105192) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1892581) (lf 1004413776705437704) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 6567788562548890320904) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 8117396131735627300876) (lf 11074117765)) (node (lf 1035927981531652258) (lf 963880277192015907) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772377291) (lf 9150485876150976970798) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 882810541331480612) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3195235) (lf 1062950674377408532) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 7084369458605781860368) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14698569875) (lf 8265042165009354391606) (lf 14698569875) (lf 14698569875)) (node (lf 136905641205941) (lf 105015306551346) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243022086335799300) (lf 1135014318145765392) (lf 6789203551122010554406) (lf 1243022086335799300)) (node (lf 9076653868811560468630) (lf 7379517370382741323804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 9298122893429356281928) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389566573) (lf 120952655151192) (lf 8389566573) (lf 8389566573))) (node (node (lf 516111) (lf 819754099167117364) (lf 8117477220718175928376) (lf 516111)) (node (lf 17248559289) (lf 900819985864507432) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 860280996711710732) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7305712368694143107080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9002956940865608237068) (lf 11208302727)) (node (lf 10994520702000933650442) (lf 1008923977362178134) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1613965) (lf 9297978767246163886132) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 1062972118612672548) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3375473) (lf 120952453791764) (lf 5301723147)) (node (lf 1482805) (lf 8043681215233716191248) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 9150449853951027707962) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 1098983324787834936) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458889) (lf 981874339434151964) (lf 8707773021182350671910) (lf 12416458889)) (node (lf 16711622839) (lf 9150449837458353291292) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 9298167932724164952142) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 6051162634893771505672) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1080962877555081268) (lf 909834882774548548) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 1008911876090232872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15369543845) (lf 122604942458892) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 8117459179931387346952) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1098955282677137420) (lf 1138821)) (node (lf 417827) (lf 900822190994817082) (lf 990907372917162066) (lf 417827)) (node (lf 8486430125394151096454) (lf 1080983764853276712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605658701896) (lf 107764957872148) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 900799099506311300) (lf 3162451) (lf 909818389160312852) (lf 900799099506311300)) (node (lf 129753781928076) (lf 7379400270195359711248) (lf 129753781928076) (lf 129753781928076)) (node (lf 1843407) (lf 9298059832039456702516) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 990896932522786854) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956873) (lf 3391869) (lf 801730899531415588) (lf 9731956873)) (node (lf 134702322573477) (lf 900805692213231644) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054346977352) (lf 8265069192104676802624) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1153058410315284664) (lf 1099000917779185732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 109964249595944) (lf 7305793456577180106802) (lf 14698373275)) (node (lf 4362559517) (lf 9150593952646429409308) (lf 4362559517) (lf 4362559517)) (node (lf 12987084341976450695200) (lf 122606687084582) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 6125057697579801018376) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 7231889365801174908940) (lf 1409359877)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 7084387489496965791790) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 129757338238996) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 909824986230177812) (lf 7453250302387237781643)) (node (lf 1433745) (lf 1116971880478474256) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 1004423674591936554) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 82814444134824463330082835) (lf 878301992559493136) (lf 909817290588504100) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 6862999529118679597084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 9150666030031676768320) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 878300895061114926) (lf 7305793459875714990136) (lf 85837127537679366701088780)) (node (lf 516151) (lf 837768490630152232) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 8117315064743311228936) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3326269) (lf 7453367388276404027404) (lf 1105927)) (node (lf 31338833174565) (lf 1008916280780783688) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 1004411579561197604) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940485) (lf 3342691) (lf 945863679390810132) (lf 9731940485)) (node (lf 100617462112403) (lf 7084387473004291375120) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400389) (lf 9150512902146787754038) (lf 16443400389) (lf 16443400389)) (node (lf 16980549813) (lf 1062954527366152242) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659591) (lf 783715955829489692) (lf 8707664934791293583398) (lf 5838659591)) (node (lf 66524279136309) (lf 7379535384781250838556) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 9298140907827865796680) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 129749620613208) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319063) (lf 864790095440904244) (lf 8117513249515194957880) (lf 1319063)) (node (lf 581699) (lf 1116992771199516712) (lf 581699) (lf 581699)) (node (lf 827429) (lf 828739303625916428) (lf 827429) (lf 827429)) (node (lf 3211529) (lf 8707664918298619166728) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 8707854071681992327180) (lf 11208417415)) (node (lf 12550791339) (lf 1008926176385433690) (lf 12550791339) (lf 12550791339)) (node (lf 15906611397) (lf 8855274923874838855732) (lf 15906611397) (lf 15906611397)) (node (lf 16040911055) (lf 860280998456541222) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3424627) (lf 1098999263142838292) (lf 11745239183)) (node (lf 7852171315) (lf 9298059812248247402512) (lf 7852171315) (lf 7852171315)) (node (lf 47834326425623) (lf 9150485882748046737466) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 909834889686761540) (lf 16577781975) (lf 16577781975))) (node (node (lf 12349259912) (lf 1080971123422527516) (lf 7231952432688632627242) (lf 12349259912)) (node (lf 16711688377) (lf 8043681221830785957916) (lf 16711688377) (lf 16711688377)) (node (lf 16980353181) (lf 9298140915524447191126) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 630578720528236552) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 1135006073083625524) (lf 8707809066472044118084) (lf 6509830173)) (node (lf 1613957) (lf 927851479636181032) (lf 1613957) (lf 1613957)) (node (lf 843815) (lf 1062926485121916940) (lf 843815) (lf 843815)) (node (lf 3195157) (lf 8707773004689676255240) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7305649320498383061004) (lf 1138823)) (node (lf 1466531) (lf 981886984287633466) (lf 1098999263142838360) (lf 1466531)) (node (lf 48933166964805) (lf 1135030259721961512) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 122608834625556) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3424599) (lf 1098969576328445972) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 9297861653864642740240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16174932169) (lf 9298086853637220974644) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 1098983323579875366) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 3383707) (lf 7748461263454904713252) (lf 1187981)) (node (lf 134152768102578) (lf 1008892084880736284) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398278219) (lf 8043744292016778559552) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200461496) (lf 122608834773062) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51129237069845) (lf 119859854393384) (lf 8707746006181656166450) (lf 51129237069845)) (node (lf 8389091357) (lf 9298275991627431346204) (lf 8389091357) (lf 8389091357)) (node (lf 843877) (lf 122604673466376) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 7231862342004387381256) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 8117369110137863028748) (lf 2483134469)) (node (lf 56628003266567) (lf 1116998268757737507) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033081278475) (lf 7600923345159537033262) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 134155384815636) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 1062947375842476052) (lf 9887580933094851559428)) (node (lf 1974417) (lf 7084360451406527102992) (lf 1974417) (lf 1974417)) (node (lf 63228026183699) (lf 7084387493895012302902) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114419) (lf 860288695843356722) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 900827137522073616) (lf 1098968476817227812) (lf 14161240211)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 8043708267617806041160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 122609640079442) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084556) (lf 900827139535339566) (lf 8707746009480191049784) (lf 990879889489084556)) (node (lf 1564855) (lf 963869282075574312) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 105012755857420) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 7231889363602151653384) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 8707745985290935238668) (lf 4764803079)) (node (lf 3825541159) (lf 1117002671837872200) (lf 3825541159) (lf 3825541159)) (node (lf 1663117) (lf 9150666020136072118318) (lf 1663117) (lf 1663117)) (node (lf 1941733) (lf 1004418176631062564) (lf 1941733) (lf 1941733))) (node (node (lf 10537246853) (lf 3309929) (lf 1098986069003108372) (lf 10537246853)) (node (lf 102816619585683) (lf 7600923328666862616592) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376365266) (lf 9150666024534118629430) (lf 16376365266) (lf 16376365266)) (node (lf 8121147507) (lf 882810542673657912) (lf 8121147507) (lf 8121147507))) (node (node (lf 1499287) (lf 837759151358033948) (lf 828753596807315494) (lf 1499287)) (node (lf 35737953542185) (lf 9150422815860589019164) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853149) (lf 9150666034429723279432) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 134155384815704) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 900827139937992756) (lf 1098979471933505592) (lf 1269911)) (node (lf 1630403) (lf 1008908577555300392) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1004411577950584844) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 828737104132898824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3424585) (lf 801730896981164052) (lf 22541129293831)) (node (lf 15772115115) (lf 1080987068958376032) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 7600923348458071916596) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 860288695038050342) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3195253) (lf 6789149506826970382372) (lf 13892706439)) (node (lf 3825639461) (lf 8265123208911926280208) (lf 3825639461) (lf 3825639461)) (node (lf 118211661586583) (lf 9150666026733141884986) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 7305793452179133595690) (lf 3959660571)) (node (lf 3959775259) (lf 9298059818845317169180) (lf 3959775259) (lf 3959775259)) (node (lf 778327) (lf 9298276023513268551766) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 738665108095533064) (lf 2105567) (lf 2105567))) (node (node (lf 1319069) (lf 864791194952532022) (lf 8707854102468317904964) (lf 1319069)) (node (lf 47834057990151) (lf 1080973869248479272) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 105014366601236) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 9003074032256896827400) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p35657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c1158461224217bc8dd83d50132007c94391df0b9e2204222847f254a4714210929925154a962da85af086a105a94cc3d50b9e23943e4886b07cd118631e822b250e08842f8926508c14a262d6928591c624444664461a50e08ac8ef91cd0156413401f846122be499c41387c3101a4a72933c22b239a02d48bd86250422026400f85b70b5e09cc14c825088c308ac055904d007e02d48bd86250c7a4a1c11085f10422007c2e785b50b5e17dc12d922d101a1f0c46685ad07ae4714219928484574a1c8ef85cf0b6e16d411592af2242084495992992376179c02691dd0062432c02192bb24ce457c2fb92a5101a204c3e187cb119a240c95c91db08c20f6431185aca4cf4a1c8ef822b0b6e16d4957912125664a648dd804d00624aec86580430bce477410885cf0b5e499c944825122f60a64312822f101a204c3e187cb104e240c13992b90146476c230c46123994aee347869123aa05048c95267a55e44848658043250e477c95982110b9e08b440987cb12064a648dd85e723ba499c95cc74d0d7508a61088228a56f084401f822ea56b188c32352b3861e432a94cd2af2242011c9439298a5630844185822ea55f08ac94391df0b9e17bc2f4804b237647741ea828f050a048c826917b012e0104312874f083a4ab2951c3d507dd4a7e312864690e707fc0ba422b84564a3443991dca51b17a42f39121008e46ea439c87322f608ac03891c50bea01bc8af805700424a3489085ef23760104147904ca51b18940018213250e477c2e785b70b66096c1858229101a1f0c40c88271076091413a8007064e0dec176919290e708ac037915f04264a1c8ef85cf10e6448412d8047061646ec2f391dd253e08a2439c22b0bde46ec020928c84574a8c1159121255e45ec439928d85164132439d2a300de457c95291bb0456448403891c5084217d41eb80570b9e0fac43387c310e6101423f85cf0bd247741f5886b0f9222dc94391df0b6a16c49468623239a115c28e874f08b6476c0da8552a51b173c2f4928d23b94abe951806f22be4a948dd822b224217a48ee8071238a10841eb928723be173c312928ca55b0fac32592ab90d64aa648488e4845701bc8af82130b9e08aa952c2130b9e17bc890822b84b608aa951c071238a4a948dd92a3254f17bc89052a5902a1f3c43783d70b9e10841f652a3a53e197c8ee529f80e247142fa806f22be20343e1881900ae084c12d8245064e088440987cb12064a1c8ef85cf253e0c2c950c74f0d754a7e01091df0b6e16cc3489193064a0ba2943d2870bda44842f591bb008e08442e7822f0612432a947d28f104d4a262db85af04b64a2294ac41d25294a1e40a87cf10de17b489085eb2376011c943529d84224a7294cd1df04224a6494ed27721954a6e13a88270f86219c1f7529987aa173c40a87cf10de0fba94bc6fb02d60d2a94ac01f002e10ac7ef92938246025a943c3d50b9e0fba93fc5af013217bc2f685e92376477c8ee83d50c4a49fc82680ab239a4a4c1f588670f862204222847f250d4a4e05591cd07aa0264015801f0842471420b847f2196111493e929191024a3e4888866a4ff17bc8dd85af0056007c9478421238a105c24585ef23760f5410a91cd24fe0fba947c5e923ba18942f791bb07aa17b48ef928d87d621ac3e488e525171d3c3255289a2be0a9c128527f8b5e21bc3e7881510ce1f0c4408827013200a400f80170c5609cc222829908fe4a1c890927f04a2025c8af82591fbd4a1e43587c911ca17b42f491df23ba192c323874d0cfe476c2b384b4a50b122c20b52658bde4484865926508de4132941c12b029549962f391dd0c460264932528191022444406527f808208542f1822aa4fb177c02283eea4f71ab43a082eaa4f304ac0a652778bc20c3c11752758df605ac283527383ee074c2ca8803123e22fa938c3db0d1e04ac263526f829a49b6409926b91da1fea934c1d3115a246440252658bba00fc10883d924ca477c187822f101a20443e187c911021f844728447018e192c2a4926788d6476a932c3d909ae13648ea91db0a3e06c422380c724c7220448887dea4c306c4064464d8e6a14f2324c64d0b42192292fc6230c95491e147924690431cfc1c645018a021bf23b6c5890cf6124a3b5c76b0ef21db23e9c7d3104121ee45e887aa4934924413525d92222202929c7c310e5001e003800505ee494a92dc911104d49663a9864aa4af001c001862504e549560b081ee913b1f2c44e48db8bea10123e3c7c711b5494e1be869105a520fe3e5883e90eb1f1c43a5251910a242444d5005850a4012927c445111220b2926c64b24972204924c91111c5491e148905e9037244c40d48898f9e2222922c9111031490e47287c912021aea920c83d247f2424414523d8bee187291dc113247323140b4c8f30fd5059e0b281690061058e0b38163006148de0ae815b0061332e075811097af01ec129435399960d841a9835f17ad332e91b8ccb06aa2fca91bc35706c62f3291ac419092a106a919c1d703be06fa918c1d903c206fa917c4210856109c7f6522d842208aa915c7810ef209f41c85229a4520c0c17882ff223148a691482f706164442914d12705e64652913c07300ee07ba1f4c3d507d148969129227006a00e48005227a44a3dfc01f8f6ca44b00dc01e80431edd) (ReplayFast.packedGroup 6 0x161432643d187760f42980c58326014bde10d92f6a5a7161c96952ef877a4bba99ec37125cd4a663019298a67707ec95d48818f522202965c62b25954a9635792a4a4fb0f5493e531b8bba4ada3ebc2050fad49ee10f927a8f930f5c3e444cd8b0a1332410c3bd10410ace1e082b2846b086411a44938b12124a29cc5850a71115e1f0845686930efc1a4434d877e0d321a7c3bf069d0e4e1de8392871b0ef41c6438b877a0e2a129c21b04a5093e10d824e84ab086c12a42e5843e0b92174c21f05d113461f184d0849b086c126441987be1062285c5870a1514262c385088a0f161c2834347877e0d1a1a5c3bf06950bb610f82ec85cf087c17342eb843e0baa141c21d0505106e1ef841a882f0f7c20b441387be104a20ac3df0829140e2c385028a0b161c282459d8b0616722a0c5850a8114f62c2853c8a77161429d453f8b0a14fa98bc3df26354c0e1b793168b97172c98152c784324b1a93ac58724e9070e10f81c2a52f0efc94b52af82520b44957814ca67320c421c533782be05ca128c60304a1201640281d2a66b01141f6533397ae0fb2998c12b26194cbe2dd86da90472434411530582c24c140b948a191922282423c90d108d4cb613b838aa657062c0dc5329849a093c00a85af04694c9e02293258d720fb4991c86f12094c86094930ca63f1ff4482531d80de01ec21c531b80f6180c20d40fd843e1cdc39882ec81f303f407c803087db0f541f653198b7a00949425317877e1bc40af834aa62b15ec3d485948ad315a42ce522b832648aa989c161260d03d60ca80f503dd20064328800a6231cdc1c645998af61662336c66f0cda17327c8c3bf02be0d1a7bcc8c3121724344854f6d9ef206cc0da8f6c9ef33e440d78f78a61f1dec3c18762a61b0f54022814b17ae0fb2985c3e307ba1382984c189019e06e2983c5870dee103c28453058b0e20c497b86f70a11426e1058174a063426c0d79030a60716f40128252871f0ef41c7530184161672417c859105d4bfe97892fd83fe077c0de52fba5ea4bda140c2ed00620a0497cc19307214bde0378252a5eb18042fe8794a5e709dc1c642d1842e0b42978c1ff02e14bbe39b838ea5db189410a87ce8ff71eb43fd43d18f620f42975c5f500be187404492e991be1f6e45e87daa5cf0eec10483d0a5cb03ac1524391877a0e42971c3bd0e6e0e42970c5d50c394b7e33c86750b994b762748518a5b7085404f8274a5b310e4247841aa5af10ac21291e6a46b48d421c52d58f061de438e52d382c2141a927c3d90c56493c96552d180820fba967c1d503be05ca966c3bd0d421a941c652cb842a028c13a52c98d4613721f7c5db07dd4a6e2ed862507aa085404f8041253521be45e886e82f307540ef8178a58f17bc0298234a58b17b436d52c38256010c1879277258349b40a547fd917a1ff295fc3d5036249f43e58bd790e21ffe42c87fe91a316e42dd87429063180c5eb482987761ef410783d08fd71ec43b446e783f61e942bd8667077203ac1bd88bf118a247c4798803106224743f588f1257a0a9408781110d0a09ac2fb805d013e00d431285d104ea20b441488bd12121f34468881d002616b412281530dce074c3bb817d0e420e4295ec667077203ac15152bb8af61e942cb52b98bb200e4958528b8bb24a2a959c5dd0c4a085404f92b704e6496c40652af82f61fd2953c3df0b12161c20d483b814609ca0bdc911107505de0bb81d702f54a960a084d0866b0edc19a529d89fe21a2440c3b311010fae01d83ea84a3086c03d82af04a14a6619c8bd685c700c40b182e306954a5648f8830a51b05840bc52878e661cc42e65285843609425ebc21b17ad499e1dd83d0a4cb199c11c82a4899b1ce4266853ca3bf15ec0fe88810b2e464e43088c79192231a472c3b706b222060fe83ca904f057c104836b02f120661de873f0ff719b43ca47d78b0615ac2ce41c38d5e050417441c1838207540e147cf8b5a4a1432547cb85fa04a40a647c98bf201a420345e7810e203c27fc9130fad02ae0558fdf104e4484132881909fe47342e787cf0bce4774311922d10221f24472864b01563f7c413912104ca20642e787cf0bce477491688130f961fec94391df0e9a476c26991d5219604ac187814a8f9f02ac7ef91bb0856206427f91cd07b2173c44088150f9e21bc1f6488181563f7c413912104ca20642e7922c904f209c0558fdf103213fc8e683d90bd247742f791bb0c4610ac2e792ac8e3f1cdc3ca471b8e3e1dec38d48278bd24774943874f23bd206601d8039254e46ea27fc4ff08b246ea3e1d2a9102113fe22d928707ca1392230c265245908ae3a6864a81574a1c8ef85b70b6a16cc2d78ee50456007c013809908c2169c2d485ab0d1e1a448ea9193110246ec2f785e72242477493291cd016a02ac8bd904d007e4a7440687c31032209c13a926706f6457c176825b064e091403491c50866106427f84fd06994996115888124ca46ea93fd25310cd220694391df08c216a411585cf252a220494c928b23b9118623091dd1103173c94391df0456179c8dd929507ce21bc3e788150bd24484946929c88c308ac04c85cf08c244842f791bb07aa4a541f3886710d61f0c3e488cd11021f848e680b5015645ec82682150c4a010406185ad020a17d493f843523890f9e1ea83e69103)) (q (ReplayFast.packedGroup 6 0x74c2768528841b1ebc106536984fa4da29e7c89f11854f362b887eaa79722b446053c983fe06e29e3d36511014e4e076810e978f4e7c1f6417182e20afc5e3536985be00c265cc27725c532d60c3818900612f1e65c817126d22f1a0dfc18d037d32760b48802991323bc3424acb8f7a16720b8cacb02e231e62b693ba9863062c9714acb959631e415c8c31178e0af46448cb503f612649c98c9d0fd205a4335929510be243412f8880997b07fc96781b898f331e465e8171278b03949e1c57703814f063bd87830ed14efe32593bd8fce23aa9ddc0e503813256141829698f332d40b880e5192a0ad4644817101ca0e6463c93b983fe4caa64accb9159630c416081fb040632545e393b7a75a4cea9dac6f30f294ece39d838f0d531aa43ca53b18cd60a8a9d5c61d26cf1f1c40752f390c2231c2cc52bf8082031a657c73f0721329e264853d0f06141a64ac5430a8a4bcc0df4c6d82be05d25a3c20f13eb1ebc2b449f381d6043a0b8cbc702e212b42539367197105c65a38bc7159607cc65a93b1197a05c425484990d161a249c98c95193a4eac3f4816901da223446285970b261dbc3d4850d0912322465383f90ae2058428487830fd505c65658bc7196a4ec465e89f513e632e43d292bf19120b04330839718f209dc97181d503be07840cb818f032632bc2a3891706a20d6463681710062091c1a6878b056505c60718297009605c295fccb915962f1c9d88cbd0f624afc33093aaa57f1e940f98597275a4afa9d8c1f3275e23140b4939319720e949d692bf19114ebe2a5879b0b2d4eb64628169117e4a540758667121a098408853ab8a86151c3b48735195d49562c39254a753227c27d53a78e6a4e960c6937a91eb23d434253a38c7a11f29d0c4c925a5038607081baa70f1cd49c3539f902e21c29ced2390b314e6e94a87e88a8303cc24440d78e821502066c0d7019a00c29ccc6e902b213ea9cbc15f06954d76332935ca72b1b0c3b153938952126464a8c9d010649ca9c8c1850a554e3e0ec81e702e54e360af834ca71701bc9425389831a14fa9c3c4c90a714e160418110a707180c20c5381830215249bfc7230a554df6076826502214dee225853ea6f31f0c3255377831a4dd6072937383fe06ea9b8c0db040206ea9b7c44b26db065c3a0853ea6d707dc2cb536989564d9e3098c94a6cb1fb44305363809608d29b0c8c7106d4d7e0bb815f06f14d760768486a6b719941fd8488a6b31f04433420d841a15a247ac8f50b314d5e102859ca6ab4bac04b53538b2e23d646388f4a6a322343f4534f8cd60a929a6c7230a514d2e07687f0a69305349a3c00f018d4d1699d9343a47204429a0c0db03754cb64638596a60b21bc40352fb905e2022979c18d195d4bae035806d03dd4b963e68806a47748ec99d52c383a623da95fc2b518614ac62ef9324a55b150c272527783fe05ca068c0d1006149ce0768110a4c305ac37d927509960d3c0a082eaa49f1e6c2a58594a3bf050435782ea8dcf0ef43734281843e0a02171c3bf05c5249e2bd9272924b0f54956492384364c12490c42525d5247e10d92fa923b00dc0a54919807a4982115c5d90455245e1d991de92270ef499645698b0615a207ac58501e91fee39987fa9223028c927490d87724b92484c3c125e5240e10892c287df0f541f743eb87aa0faa479c045257d20ee315883a91b70f5c46d48e5808649da464c5e1256122f63d488e48f9701143e542cd842e0b32113c211044d0f2e1d983ca85470ee41514271842a09c213ac21504e909ce10a827288930f6422448b183f2332a2cbc57b0b2d10061eb8400880f0f5c2034337876e0cda122c2130489090e1098242854b0ee4152429f87720a7a222c3d908890cce1db833285430ee4150422d842208b2137c21504dd08be108822e85a7085c16942cf842e0b3a432c04507d113161ed84c488070f5c201440587ae1012204c3d7081113061ed84c089870f6c26145278afa149a295c57d0a55121e2c084868fe721943f9486390ca218a426c865109920e643288388fdf21943f741d39192074a09bc8c9026d224e464889290b3232445847ed91921fb2009c8590025215e42c8856902f216440b47e790b21f9a3eec8590fb9210e42c88428f9b22f43e648bb917a22ea3f2c8bd0fc923c647988f0912323cc448483591e620d2412c8f31049234e48688d2913f243444f487f921a21fa3e8c9190fa123ee48c8916915b246445648d5923e23523f8c91f0fe122ae48f88aa911b247c44648ed91da240a45cc8ed1171229e47688a690a723b442948b7921222da442c9091109214648488508fc324243f048a592262292405c91110151f0648887c0912f244444b477792461dda47cc9270eed23de492877691af24843bb48d5923a1dda34ec8fb0d39234e47b869c919f23e434e45ad91a616b2466c8cf0b59202e46685ac9013235c2d6480791aa16b20e9c80903a5200e40381d28fe7202c0e947f19006074a09bc7f3026d1f463f8813680271f4400947cd8f9a004a3e2c7c500251f063e08012a67f122c22b452d8afa14b2294c57d0a5113e62bf84f889f715fc27d44858b021212244c5810911110e1ec8442888f0f64223444187b21102263c3db098d16562bd85948b2315ec2c845938af6164a98ac1fd26294c461de93108c9b) (q (ReplayFast.packedGroup 6 0x21ec40352fb8c564bec96554d3a51e0fb2a68c5d70baa393a749c0471d2551c62e086daa6cf0efc1dd94708c3308a49b38618978f011c5e354cf877a0efc1e094cf04992f1e5e3822ca99f008417685bb049d533602f8088a9970ef41df8f13292e3b02a64c0a90505531e04f80c2a98b109402f94c3807252a2a60c3bd078252fe31c80b5050552f63ee8088a9772054a5cc7db011152de312880aa96b1ff40a654b38c5611126e5cdcb28ba518a48ed41d263e2472a0ec5d305fa5072a58c89d10f14eae2eb93ab044d52be2e98707124152b62c080f303a552ae43a87c4a9530224a53c4ff101e48b2a30c12905f249b2a0ec69129490956301807b04a93bbe777870d0e123d6a777cee50e0e3bba702c5dd045e1f0c92f4dcb9b96381274fd2a328ee21c274dc0a11d2f20543f280c69d272f1c1174e838bea100273dc071083139de051862b088d390605080c69b9739ec6e58e971d0651841778e771c823a3e02192c09d0739dc720804328c20bbc11785e30bba3a0c23b8e9a9b9739dc72082111b963a7c4728e771c8239ec021946105de20543fe94a69b97518c73b8e41008651841778dcb1d06178c7478815045d3a3e73b8e410bc6010c745c86f2545372e2a1946103d21e240f1878f0da21b5c26b8e931d1e14f428381b31cf639dc720804328c20bbc0a687f50ff249ac44b88b7102610dc6e58e8b0a3e153c261941d0a1e35526e5ce771c825184177846508c6372c98d8e9aa94f06cc0a654a58e0e1ae273dc12b02523a3c73d94a3877a0efca50c1410d5e0bb2a4fd48d01855276001800504ea4904169549b907223e273bc28f1ced526698f814a9cff052c98f86b89cef38146e594610f120ef43c081db03c60a441428e9b037239dc0d7949b293239fc18c83131d3e1d9473d874f06fa2d82a4dce9b28c21e241de878107762d541be8e7b062e3a7c3b2874f16e15266a308789077a1e04a4d835916260df41cc8e7b29322c92a4dd4610f120ef43c083bf16960df41cc8e7b16a6526618b8764a92f1a941735495872e31eaa49c09f018d52461be948f8c4a4b6aa46c7e11021522e0dc81af29132ce459b83991691521e3838170a8fb010c936c14b24da089aa36c4250bea017c203546b8086052c936822ca85f011ca1754698d3604d42625461877a0efca308e4128d239ec17381c30d4a3a3c70289031d3d51a6a308e4128da51a41df83bb18ce0ef463281db03c60df41cb8e77166a0a1c0dc5461a8d6521473d92c71d0651a474f8e0528fa0114a30869105a221043fe814aa90b0ef41df82e705ca16cca41c01904695186a3082fd1cf551c6a378378a8d351c472085d71c0a51f4a388e41008651a4a40c14b24d6204c117547f8d221ae2a3ec3bd077e049c09482e51cf551ee35c9479920e51de40b822ea8eb07a40ed8174a8e748e4a195471a8d651bca3483bf077605c41bc8e7f06b60d745dc546f8f021e3c38a546d85f23812a35c1e903b617b411a804b02e551a6a308e7b28c6381417c82fd1c823a7ca33c04b28cb17b411a5461877a0efca30546383d2076c0b9546185ce0b942d986a50032381411a8e9f061e3902a2fc37502e951761df83c128b701bc12654598cce1a12a2bc3b50e4a2352a2ac1d903c24fd2a29d45318fa0e646395453873a0e8c67154519676325c1cf8c72a89f011c1f3939f24591aa635686a886af1b8c1628357066551360218226a8971b0c36992dea88f082c0b0859d288b1dec284532da65a159c675532d8ae62d54a238cef09aa13642a1858b03ee15c42ad8cf1265a2b5ca228ced267622fc462888d02d2512c672866501da12241fc8ad719ca03b425a93dfa7be10e2a25c4950c1e338aa22c57316aa511c6778bdb09521854671532d99d20afc3918cef0f4207dc2bd8ced056e30dc1dc8667288a4cb447b544982c205caa23c6c90da233c41d38c70a88b1b7437092d319cd4fe60fd80ed27f21662970c42725c1510e044929d07d151060cb87410a7950fe3d586c90e3102460c48187011b02440468030a87b4d941e5543b8df20d3aa1cc79b0a8a165aa1bc7b5286b159c2ce539383f64e4aa19c1fb0b3150c63748159066d50be2f183eca85b058c01882d7069550ae3328684a8531b8c19b54278e0e1c348f254258c1e306aa11c1b3036a404aa10c60f1849507ea0e941f0a1e35542a28d62a83f2dd42a58d4ea83b144c2868d750a8a35faa0dc16b0a155066370870ea82f061c0dc413b827e04ec0f75415877a062c0f7541383fe03440b953e782b24f9a9c8c72f27214e9e2b093a6a823062c9774c8991aa32229d7c0ed03e64ebca07d239021d503613b8390a817056437481d310960cd2a04cc9d021d501e2648506a7fb4ff40c882e4a80b179436d540380ba0912a00c4cf09b94ff60e193fd05cd4ffe0fb93aea7fb1ab429e53fb8f0649ec1a553f9890e4fde44888c4a7eb03940dc53f382d614229f8c1610a11213642688f8a7df03b40758c54a7db134427153eb87c60f8429d53e9831606f2068c57303be05740ad937301c203429f3c6e906694f9645f8596a75311440ca853e911f4ea444753e382b21ba496153e1832207ba9efc07d02214f762ad936ea7b7132493a53d98fce21c29ebc7c710d14f563c48768a7670ef49d953d3896e13829bdc73526f54f4642c81810e46) (ReplayFast.packedGroup 6 0x35526d7cdb12ae23c6a084cdaf2ae23c62083c10702124b0aa96c5a90b4a54b21ffc4bb07fe1f029cec0ed03f606b69ce81108183161c2c485f70bea3a1c98b8ef4810f06b408480870181163e0378339054e09322c6c5830b0e15e42c285891a86356c6aa8d4d090612042c7858d0a46148427884ef258556362c385891d2a4c5c78f558b8b0e162475193171e5156262c383f11a99561e74c93171e41560e02b85870b124c5c20a8e99086a01746da54ef9c62388c05094ef1c6e560c26b8e1b0baa561602092a310e21f9cabf558388da137295bc5d7256d53be05085d10c46560c71384d71c360104951886710e221ac92e87e729dd560e31194f724ba238c2e895818ea6497aabfc1b5018d55f643887e7018d55eea4993d907dd021ea538086aaf301a42fc840497131a6c2624b838a3e2e0c5c483fb16ed55de21a9544a54f01c495355758ffe051aab9c6230a3e1102ab8c5870b1201c42198414aadf16ec174550faa1e21c2ab6c5850b1255ae05a863908ad55a635282eaaacf13dc27a848309024b0a077c0ef01e21f02ab2c5870b0a553aab1c0471d15558636b8766aabf052c98fd31f0d7555760f581dd02e94ec607993b0aab72f5c0a355598a2e555e4528868aaab10dc0b9555383d607740b954a78fc21f629e6c6612799022ea53808aaaa314442898c0caa9f0f8c952554d8bd24d8aaa5c32705a15526187822caa8f377c98b8dccaa8b01c420a55438f5e15bc9ab55418e82065c1c8553f8c46542e2ed950aa70701ec9c1553d8f661c7238fc7ad0e3d54ee9eb861aaa73109c2ea870d04be1872a9bc069048553de05094f6aa6b0b4c920948eaa6754cc17d82fd1efd54ce7c2830f1f3554c60959480898f16a4263552fa4d61f8aa96c4c5001a101a93cc30d035e49e2a95c5bb04a554a618481af026749bc117409d87b604cc04e87c0aa4f0bbc35c55258142188c2225523861a4a840d789050ffa49e2a90c33904a5547e39b8764aa3b17dca01551b8bea109430e551786720ba2a87c7ff0295543620f83ec8dab1e0c3bd86d50ec9506e37d941aaa030284311924d088953ee11783ad10a22042936c03f00723dca765c27d03260e2a747c13505e60b4c936822e984f010c1be812904ea20ac92d883f101a0b4c2d1822e8c63309c6df86311d1e3b2c17980470bc608bc40a886f07da1ff47658ed3084e38a2769c12902953b2e2f180471c1a0c2411788150ffa053c0d98ed309aa4a0c7654e8f9d1e3192a5ac7a90b2d52b616987cb073e1aeaa4cc5e32583011c1174e9f845e04a49604e8f9d3e38341878eda8c63309c6df8dd91d82372c70b949902520be40218e8f045e16842d185dd1e1a18c4754837d289a0b4c11c883d247e09c2747cec11c2e04a417c8e8ea93304a417c804305263c3414385dd1d5208bc1be880d02f60b32936c17b10193a7e17d82f91c753916a5688f6847b372c10983bd078208f411d88090f82187c04c82829bc7003c1694c658bc6011c74f4c279b7e39247278dc51bc637fc17a8e4f1b960ef41df83c124da39141be8c27296a3192936c2f502520f54318950124da39b430f8e710bb61a44a4c54b584722edaa4ccdcb04261e243c083bf07821ac43a7876518661f3c11e8c6e9bc7378c6ff5243a4864a2a6f1ce491bc60c8a421c2d310862022487c7a30e1e243c43183caa65b1e8c1e54de382520bbc6f185a90b464cb4a5a4de385de04a49368e4506fa011416988431bc549b631895011cda187c2ed932c9bc721c41f794b49b7f0ef41df926d29f636fc7278dc51bc60bbca4c8e710d4a37fc1768f49003200846ff8045029649ac43683ed083a047ca8680971b4154362148e60a65b01141de83bb254621c443587ff2552053432581b3074a0e7c9968e66a93349b46df8dc5296a49b4a518dbf1cba53ec6e28de305de393ca4c8dfea90b1f043fa4de3a9460ef41df82e505ce049c3528e711cba393c6ff94851bc652d61498e6ca90b1e243c082930ec936fe6df94849bc701141de83bb061a1d3c9508c7b191624141cb94b49b7f5434a8b94fb2946543c6f1828f1b7d378e1778de3293304ac02294992541378e1478de2aa1b5434a8cc3bd077e1a9418b82e6aa2f0a441478df4aa2b0c4ca425513a48a090aa88c6b9263e0532a7dd26d29f6177c727950f851e3762a7dd26d0baa53eaa86c28f1bf153ee1618e4f29960c5c789526d8586372ca7d85e30bc2532c78982ef062a3b7c70b825700863d24936550ba5464aac3234f49824e3d22a84d5050459541e1de83bf0d4a0c54173550582564b02a81c6250c960e7c96552a18d1e4a82a80c3bd07825322a7fc11d012d53f69418f3ca9f753ec0238dcb04b63a2e9168e8b102953ee16194fb05de532c1878e16a9f7372c12d8229102a1ff4a518efd1c2e010c9414631877a0f0431894c8a9df4aa4a7754f98c4a08aaa7bc51f088d53d60d89492a9e710841f647c38f86191aa78c425299953be22380c70a92497aa76c3c107760b02a75c0dd058153a60508444a93b0df4a4e54e78bea186aa72d3bd24bd538ea48882d0fca524aa70c1b529bf1d4c5bf54dd8ea63812a6dc37d1d51536635185cca9af17041414f4982560ef41df94a305da1a947a454c1825204ac72494a31cb93bde04f80a11d52530477b529d80760fb494e8086a9ab)))) (q (q (ReplayFast.packedGroup 6 0x388a2d3c5870b0a1a3c3488e37254a388a183c2c72b160c1c72b830f0ba65634a528907102e084447282c6860f562c06085af26c60c1c7058db1018216bc9b183131c4604a434882ef2b1a507447e890102f64aa416985a706fa3ac2183c2ef2b16174c1a88709063e559471b83db0d1e1ae447e890125520c1c2d3d56d051a3c64791862325150c1e0298eb1296e0a4479140c18efe1e349538e89043601bc0608e232aca201c71b8e0b0b4e395c6d8804b25ee4e2c14c8dad2b161c5c18387090d1e05c416b82d92582174c35c8ef511fa0f742f7925b0062173404c82790c3e09cc75852c18d1e04ac2ea80451cfd169e9538e892582169c16352c1858e030471195651c6e201c705804304c64a0e2eb95089b2b1ff494140c1a54e3a2403781eb0f1a0b0c060834b04a503069538e8925ee4e2c1638d951cae368cac582fd1b46562c2e980c09b470c64a3340c19d121a44060817b11fa5294ac64d95858e175c17c8d9505323a2403782a71d62368c7039193809253fa6d1c0431b4536566ca82c69b47027c117880d24b605ec13985a90181365620e82f90bae04a421b930d1de9014e2f985f70bea4b046d192a700a60b1a403d2a71b29014e2fb85f52582368c02982ef0be63a242d3880726c6519c2d9958b060e0bf470591931c45169e17c83051c46169c705532789a21382960c07d2aa5464e7448e8186720ba401095209c47161c2c48e8080a717d42fb80532b19167e18c92c681830c9c19c8ec702520b42029c5f50bee014cac58e230182464c2cf8db1100d388e2fa85f700a6562c711955d0be607ac0ee817306d255c497b8e889b2b3a242d3c06f2a41167e383859f0b4e36528c9c7070b3e169c213932680a717d42fb859f0b0e16140298e3709ae1a8caca80c109a2109c420c1272619014e96091930bd62104a54880700a608d23fbc4ff0fed52a62fb85f51b4610b42cf803904ca08b440a87fd0fb6022400694a8908355742fa85f70b4e17ccab88e8925ee01bca908327258e3b1c403813505a221043fe94a9858e521e021814aa583464caae85f50bee167c2d385f306320c544039595008604ac0a587f524d605ec409822d04ca368cab88e891d8e552c97b51938b3e030421393312b2936560238d949d033b1c98b8e7c9c6f161c2c48e91262e3c6a6d6c5ed062e4d8a6d1c5870b1236b498b8da29c471ac42fa85f70efe1e3438a94872b19382e2c385891dc24c5c7404e078b0e1624aa34dc3807252ea6cfc05d2951201e2c3858923251b7e2c385892a89163e19c82e6858f03c46e182c7052638da163c0f11b86367c2c78db11c06084436f82c71c7e5684aca85d707b2201c4378e071c36011c1f64e0781e211bc6e142c78b1e0b1c36fc6230c4a5674711458f8dbe386cac88e2c858f36c470180f11b86161c2c2858f1c4e0f8c95284d71c1e386c6cf85d707ce219c92d82112b2a0f544058871102e175c14392c11c160b1c965458f9b62380c0788dc30b1e11bc70d458f8b1e367e22f8e228b1f011c1ed85d7042256541f6886710e2496c40588170d36383c2c78e0b259608bc1ce89248b1f175c916826304b6099470a8e070b1e367aad0c5870b0a1a3c3488e272a9e383aac4c42308423c1a91dc1fb247552de10a85d1296d549e7b587531ecd36266c48b9c9b6303c41478dc281e303c422e8e2d2b36380c71b80f101721dfc2c181dd03ca1e34ad08e3f0e2a1c1ca938e31037636c427255279c7e1c1cab68e0b0c4a0854aca85d107c256242698e2707b61a3c40588fd2a4e4b1aac4c5870b0a386c27083d525a24a9443395891c1d5686078845b1c6e03c4ab68e0b07c2161c2c295a11c4e4a9470784d71c364a6e1be929aab4303c425b845909b94b8621393d725c1566e078959b2ada0884acfc0b9052d1b7e36f84211c3d36266c485471b1d5676ab68e0aab37117407853d7a7ae0fb2abed57d2545564e21583eaa9df0df4a9a44618bae11829ecc5d724594c561448eaca32717dc2fa8e43262e395a6cac4272649327621383ec8e9707f43d483cb23264c521ffd3d907d903c6a778e2301e21d2c70d80410baa10841f6886707b256542388e370c46562470795651c4e01042ea842107da219c92e80a11c6e188c22385252b2a21c43f3952507b236540618c9d07fe084410a8e03050a382a64ec0410baa10841f6886724ba549424188710fce494c0508579080e017c03380c703e632740885589842e202c34d86911c4e135471f474b8efe1e343a584d91c7e38b438a870709a656242748e268e97108c71640f1a9de03c42358e1a897f1f0425f880a81e3388c02085d5254621c43f3886724ba21bc70f86df29de564c2c48587262e381c10980a107b256546ca85830af211c471b86232a4a201c06189252a7e1c9c082874b0cfe1a0425a80f1086a09846cf46df8b0e162420e842b082a01c46cf40f190d21f1c43392450c3a1b7c47b8893091203c40798242ab3355c4aa955939c3e07ac0ee95931c36565eab88172ab2738b405085d50082109c1f6886724ba111c31184711c6d53be05c81dd03ca53bc71881bb2b261392acac5870b1217dc2fa8e07262e387aac9ce3f0efe160c3c68e2d0e2a1c1c6d8cdb12b220fc4ac75591885a108c6cf95711c3d563e5be85471ab536c62c185870b0a360c6ba850d07e2) (ReplayFast.packedGroup 6 0x7ec9605555807e48b2568c5d515a11c7e1de871eaa7317dca9c5279807a49e2aa5c0412545551e2ed925e81c315cc07049f383f227ca994c219265149961dc9264aa3b0984a8e526d808e49b29bdc56126f54e962b193a4a5a30f54968483b842a20ea472c21111c94cf63d8933c944f551caa58a27072e25f2aa5c399074a257aaa3ca1314920e7c4b055318baa564aa96c09f2a53189413953f38df64fcaa84c2772a8153fe2cb93f7091153d60c6853ca9df01e420a54bb80ea07baa54c0ed09095296a5290bb05e64222a52c30905ea445aa40d48105f60be48725481a16a0c3c8d1541984b6372a913d2f5244e094a9f2c6a905d53a462878e90a7c322dc44d5325872a0e5c5a146738ce61732960c0eb281e4cea48bc7a9122d4a9e076866509112b2e1078acaa54b1df43c28762a4df1eac38a40f5840e03d40468eb18b0a4f82756c20324cd3a76368871a9d2b07eca1c4e918f425062744c69105a12e262c185851aa22ddc2a58d5697070c3c17e8e4a95a3108499a4063818207740f2806309ae2e245688def1e7e13640dd80f11ea206c42c385850b120fc422c8b831e652b4603184d715a23a2426c8f429d13030403184e909b20b1c06080631712108c568858703ba07946f981bb035e3a22746c46d1ec52b4606084231712018c56884e90a86161c0ee81e51d1a06ec7444e8d89d2160c2c3858507e2351c2a38d4895a3554c5c481dd00c6135c6f380f1036200f407781eb15a249ac40981750b3e397c6b9c309256d2e26237806380c60b1a263c11f0969018e03184c6900f0c5417444c7aaa6201c2ea80c12b12131c7688129261a0bbc17c94671cc9131eaa98807018256242ea95651b5a3cfc732812b06124c32031c06301de554c0378807018256242ea804507da21ac95488710ffe219c44b925303d6160c0ee8589024612d404b81750d1200640258e7d098e302c9868b891ae6051a5c4c2f91cbe13a45c44d739d9a3b64274952d074e192a605c12b02523b32031c0ef2aa601f440380c12b12175402283ed10da229c43887ff10ce494c091806309d255746d184c71816397c766812905f24c32605c4c71b4639f4093858d26192b460a7814705de049c09494671cfa3b3472f86a505d20c1419c8ee280c7030402985870b0a101c28c8517001a019c031870b0e061c340a381f715a2151c2548c0b0c2235ca568c1eb0b0e077448b8597118623144238169066e04445688ae11d0f0dac0ba4e7d8b0e161471bc6a309a1201e0f581dd02e60b1c0f5858703ba161471b8f010d46134473e88071ca539f609385d700860c24a404e37858e03bc0958e371ca60c2402185d72a6139e635286da9b9b010c937822c9b2f2f5c0a64d4d9b9206c47354c9d8bda0c6411a4b8b8bda0c64527c04f0469131e18a84c6913306cc735458d85ea0c2472544c78f0e0794352833905d20b9c0108eac81df03bc74a44c58a3e131ca7b440187e22dca077c1eb03ba10040778e87058e16340b940ef858e13142ea84010182108c6cb83d700a6160c2c385790b120fb4433887110da494c44b87ff11da229c44c8e991716327474884e90986293c69e8d49080e03bc0338423028e4b74385818103ee1fc49f24c9d8b0e16141f192a509aa3ac25c5c5870b0a04ac0948e912a9e39f244cc4c50182108c2ea83ed10e21ffc43392530802014c2c185870b0a22646a38d49080e151c00681469133131406084230baa0fb443887ff0b0e16142748e9107c64a9473e8129113110062c284010b0e0f8c9528e7d0182108c6a68e870baa13141f6886d11da0b1ca0e8ea30252135474c88710ffe22660d981468a4b15245c544c5808a011c6d88e428803353474385d50182108c0298e9109d2100444c889d10ea21b4203800107d910060608e9109d2353474385d51cf23a342118d9700a615e49538dcd01e200f40508c9d0256219c438886909ba131426192530fce1f1c34987270a4a101c200806700c612042388e9d018e06940e988f70e161a0c30b52a7818235342748e870baa39e4746842300a60f9c433925324ba101ca96800b088e147c2398e989d6339f4a0e8ea29cf3116c22f8dcd01e23a64ab68e790182108c6a68e870baa01141f6845f10e237343f394f49a9b07ac0ee95548b1b0304211877f0b06161c0ee81e50f1a16146a68e990b1a3a342328dcd037606c45ba8b7916ee143c2a2958f16fe1b2438a4d4d8182108c3bf85870f1a136438a8eb11a9a134c2748e908b1b03042118d970b0e07740f28e990b1a3a8c95384d71b9a06ec74881b109d22dd22c6c4230efe1e3435887070e2a1632953c4651d1a161c2c284d91d3210dc26b8e9109d2147c6a34eb19d461c1c74a4ead849a0a9c1c84e8987e22dd271bc219096e07ac0f2878d009601bc6d18dad28ce0d2c761814305de172c126869b006209e414782911d5a3774a778f109c0f0e5c0a6446180721182183c33906f10306aa985a7060e395c0608e07023a01242eb8e8900de025c20e84371dea011c1f68871102e08bc711c309058d0c1e18381eb03ba201e6d18174818303042dd85d72b36201c705c0432a51201e2c38585024e04ac2688e368b4f10d436f4307818216f42c385892b16174c2d38307262e55c436f958d1d0e1074383958b0b4e161c2c282c709c20114952932505fa)) (q (ReplayFast.packedGroup 6 0x5b441ae8365198555462b886d709c930466089550adab4484b69c25b22bd5b4666983591a1d5b3e30886151ab2354c2a38b7aad9b098c12f9104ad97459c12b912aad934aac1f356c784be098c88356c5a2ca096c89356c3a2c2096c89156c181620e0c09e8198ad7f05b40f756bd88164fcab5dc06f2d3d5ae60ef853cad6f22dc4354bc78bc62f1ab5ad08304b642528b4d02d04b64072896d16904b644b2b54d6a92d4b0d641b28cda9a4334842888d329f4f3e9c13296a4ad6717f412753538f4a4d4c34256b1835e538ab57c2910ec95ab65e5839716215aae5f38c0106b62f3ab50c6230c4a45e27dccbe7122e2ff22f3c5d7084a017c2f34fa99f6a096c7d2467d8cfa3ea412d8fb88cfb0994b50448f8bf6123c33e56a99a660d7466354b397de2f4c1ad8c1c9eeb10847ba4fb7814652ca7d3cfb704b63e9a972c06925c93dc612d8f70ad4f098480c56a584c2441ab51c26122055a8613091089f6352647ced39f285d3e5e87f8fb11f2e097c7ce4fb184c63ec287fc26704ca098487f569f8bfa4a127d8c25b1f614eae12d93aaad3b44041308f9e9f5b096c7d6569b8d1e1aeab4ccbef163e0e5c5ef555198022ff42878bf898235544608402d805a087c9888198ad2f098413290fa8bcf00e42f3822cad2b0114958569380863e229dfc625013e4efc06154aba9561f22b48c7a707955a3e2f1944ead1b1e9c342568ba5e62202b44c7a511e95a1e1ef83dd08715a16b428399074a2d6ab42ccfd072e2e62b41c14109c15a0639181810a9214a2b3fd67f07320e945af567f973e0e5c681567d8bca39e2acdc3912b360e32afcc4cb2bf13de63d0850f1ef23a42b3dd66f15d559e60ef81e7016e48dab3bc18d26e559d657583a7157d09160348244accb0e8cb3256738f0a1df42bb86610ed159beb378a95073e2b5ab38c39b073a2dc2549c3a1072a2a4ab2bc7a32cad314e07680eb18a559be1cc83a5152550d61059434acdb11cc565566b8a8a2da2b34c1fd0b31599e33087eaaccb0e7467656638cba173247dc8fb0ea9155e2ab8762ac330b54b0c838eacc31e6ca7f565facbe0e8c1d28a90acbf2a7c1d08acca64f156c993565da3be1372b2dc39d16ad4e563c2877d2729596621094e6acaf1e5c69a55ef807e57bab2ad1c5084246eab29c39b19dd59461cd8ce2ac9f09f405b564daad2477c270564b808e010c86c564996d633ac1cf8d34ac8f0e645ab56458d4a0ba2b12d625190e33b41cd8b6cac871e843d18d30ac83151c6964c8f992e32442a28c8eac7f553c26f563d96822d0c2a28b48ac770e9c69d56398bf6104ab16c5af2c5958de17a9194ac6b34e45b6839f19d958ce5b885471a5d58c690384251ff557aeafb95ea96c30e541d083a316c1584e352961294bf297cb1896330a1e294252fca5f150158ce2899630a5b34b642fd8438971b14345c64a5f94e6143452f563194de144452b562f8a26143c683562d8b6219f2b15c79d1b214a9636992a4ac530e841d18b9eac4f0e841ca8b5eac4b588c5a2839718ed588e1d0839516b958861d083a31739587e51489650742277ab0ec0a7014a07bab0dc015002e040a6bec2c527cd304660e850d1821352e6a58d7d0a1a357a6a5c5130a1e352ab0cc1df0695585e26e84e50d461b6ab0ac3e307ba136ab09d5f509c158462ad8538ac1f06040e9560d8a8e0604493560b8ab614f2b04c2392861581e4498860ac0b0fec2cc93f70a8157ce1b495f2ac0716ec2e0867cac030fc427255ff83be0e4aafec573038119de10d821f069119ce33b8672abf70b741c755f98b9a57de1f183df0a0557d610f83e30d5e1732af9c2d9272d57c617e9116830b1cbc0c28528abdf177491655ed8d5e1382af5c1670a11132e26592d2abd3132c93a55e7820607baaf2c1f71529578e2b0853e911f03cc0ac83fb0dd2223a9c4c5ef0bda480a2b2c565271157863d08598abbf009c0108102aa6705ac1a75115a22a1094a9955dd82b213e2aedc77d0f161c52ad6c7a1184154cea9995ac909b0edc374884d286157660ea853c911f223c24450e1a1b2108487055d783be0d3a27fc4ff0f8952063d28598a22b520488a52d7908e0cda917d2d7245d575621584252251574e02392a2aba31b642f8408b8072022aae7d25b25b557363a9874f23c5572e0b5834cab93011c1165513aa262032ae3c039008e3efaa9bc5f92a6d571622c846b0a7d570e01f8003291a48b2a99c2212a663e5417c8fd8ab834a0422355bf808648b2adec567159556ee1ae8cc8ab732fc41ad8bd4a26b01dc1295115a26a421417e9114ab6f11cc2ce55b5a3be0d3aad9c5610ec556c60cb8392ab5f01ec94255adaa663eaa917d22f1fc93fce7f984211fd556ae2ad84c909b51c3e3cb86b30e1d56a640f887b0f91569e01b8f9eab4b0fec27d4709884a10ac8f540c98e124882062c13b09a1000e064800301893de67bc8598a90b52140a655a382720ba2ad0c071082d5676348812905a5566e09e82e8aa7754ec1f6559582523a22ac9c5b30b5e0ce4a90802105d94b862ea92e09d1f1a6c7474c2785ea309a97dc3d925f5502e2bf940a85c7171c17149258bb62492ac8c09f2afd563602292a2aa1b0104a8652a1861a4a82a91c5d92a4551860219460a8bb0da463640d183ae034248fd45d123d562e2ed83e6a583) (q (ReplayFast.packedGroup 6 0x28474c806309c93a663e28f0b1c6239ac6d880452e7a0f5410987c12b0601a47904e8d8f8a3c2c7188e6b1b620114b9e80530baa0f5410a862b0f82202cac1973f1e425d0c7b3426da4b61f147858e311cd636c402285d52ada117c22e8eb71be63d8ca47952d04da524c1cf864a903706bc0a687f90fc2031a3e2c46d1ec6116479b862308de37cc05083d91c6239ac02985d11b625cf401e87c51b6a55c421b8f2110363d9cb9f8e8d1d325bfc963810505de030ca97814a9d1b084c972481baae23c847188e6b1b625cf426b80631e863d441098069084613a4a5547c588de37cc7188e6b1b6200f4b9e846d1ec6174402984591e6e188c05083d90b0e16142c495871d1a3c8406084310426104c20a87c5002616ec010881b10121344a8e973f1e860c9c7b3869b1daa0c5c1744e8d88de37cc7188e6b1b6200f422c8f3707b211b47b18f511c6239ac9638e311cd636c4b9e85d100a60bbc746826100c60a147b3814b1d6e5cfca5b87f49d1b38c473594af12423d9c38683191dd538c67188e8d08de3c2a746ce8d1b6a10ac2f18047289d3a362f1804728f648b440a886f07da3a2e20e84210dbe3c82718cdf3007e51ec7458f0b1c62116479b4e319d163c2c71885dd1d1938c66f980a12e8236d47458f0b007e084491680f11c623d9cb9e830f28d538c640a95711e420f5c718973d0f9a5d0e03480629d1737cc01f85e31d155d066f9803f2e823d9c2f097431e6e0994916881510de1164785842b07d95d0eba08f670bc237cc01f947b01420f64ac3803f042248b440697430f815d06ba095878b0e162402e805f2b0d5d066f997471e6e55b475b809f2e823c2c26b8f4307b65d12ba3cdf307b20284ba2d743007e08443e6881508c15d0eb9e8e30ae8300fc2f1842b289f51eca27573d825604a4b9e547b84b6018c7b3973f1c620c3ca3d87071ea15cfe348868f2e7b3b54ab28f42aa27544c91657338d9a1afc2e64195832a5ccab5bc16124ed53d6b5b854e9d5b0a1caa0453f86da3ab222ac7390b9a115429f46a38d421a8ca7a573b832e1d041c7573986ee4b9ab9bc8e3253d49469289712ae6b0ddc1605733832200c2b98c37502ed5846227961081af065c06b47398e721cf42e6572f8bc21d44185969aae5b0a9cad7572b80825c4c94883ec91ff0c2c63248a5914a23fa224c5810afa028c3158448ae5316042be857f0af635c42058d6a916b5c6445a854cae4f1eccb765725809a10cc0f8572391c6497ab89c5810afa5c4ab90c68f0afa15fc26053e18afa15fc347854d27c213022a6c57d0af61532b8fc80d245915363a6854cae3b15fc2bd85172e1a225c451571b851e39cab8cc5810afa188c2204e838b0215fc741571785223da2b8ac8a70a2d5c4e0508442ae2306c4b8693e10a9d5c3e0d8854eae1b15f42bf812b09855c2e22188b5a4ba22d2b84c6ef25a55c1e1778fb0ae0b0a3c6fd548185263da2168c69b05a14f3e311844689f752049e784faae071ed49805701a6c616bc9c556ff809601bc04b4417877e1bc43ca407b80f6105a889d113061e0bec859517fa2fe10947df56fda0b6108483155d5abaa5bf220bc603082d5bf67cf84211f415bee37b8508a227420c17e9112adf31aa4173547b8bc251ea5c3c3fb170d5bde35586a70f29142e37987950d56142a9c2c6a10d3e1e529a7c1f927093b9e079934e9dcb3b9c77281eeadeb19ac11c890cad171ea40fe968aade71bb437585ccacc71944b3156e983f25ba2b78c15f04160dbc0ba56ef86de4e32b76c6ef0e295bae2a18916add350f408856e78f4a50cab72c16102e956d621a81f0ab4b1bbc284549b8bbe1f2c348931ea4df104cb1c8e378bfe1e5257cd45315f12c0e96781ba9603183c5e24aff84360aca2b6c56d03812bf62728e3709b901d603a841495f334441ca8cf895b316041dc866b29360a92569d43d021d2b1637085112b492aee35282ec83e301c404b41d18e6a074458181f10d9221263bc87830e3107c639a81f115c607441bb8b0283a31cd40f88ae3057a1cd40f88ae303a22c021abc16b27e649d4ad795b483a31e7c39a8abb0cce1cdc56c83b50e424cf45628a9906d62ac456982390dc60d5c4248847106a235c0e89264953308241e846cb8dae1daa2b7c6cb0ed507c60f883c3058107c639a8abb03e22c0c3c184b38d9249ba0f8c7350e6e2b6425981f10a86245c57f856f072e2a62259c73506ca2ac20f8c7a30e6a1cdc56c83b50e4207c457784b3093e2bfc57c857b110219ac57e41f18f461cd439b8ad9076a1de439092f315fe128c57c96e5079607c42ce56e58cd6160457ec86110b6224c46a85410dc21b8c1fc8afd27e62b4a979c7a303fa220428992f2829f224c41b4149829e00140a456e387322c4ab70cbdd162e0e5c5f356df96ca33941cf8d1cadbb2c545fa839f17b55a161cc8b9cac935a14b2456db8f4a1e6c69c56d996d634d42a48d28adaf307c2a48b1eacaf357468583a516f154362ed950ca54317649505523807a548a97cc27d25f1590e3d09656a7131e7cb2145e98bd24e222b4c20b0ad115063358540abe71bd4af945658e6a1592265c6f30995572e37d95caab5f180cad744bf87b612faab3c5812acd4f462be93d0810f00d40434843842e210a91ad68724694b66b4392d8ada31b5c19256abad56) (ReplayFast.packedGroup 6 0xa3626c81bc84830f1414682410f120ef43c081db07820eec5938b3913f216743b48b430c7a195c0fe87a92c4a199c47a49f9847e027426c823c878b08f4714830905ea3984a8c8ece851b08f411f809d09b238a412083bd03b6078c1dd8f4d037a06cc12bd48916c259c45aa423d9c5209041de83bf07823d6c186828d1cc2010c2f083c5045e2034409881711da095c7aa874f254231ec4fc8c6f18663cf4a518ecf02521a441be823c84af38a47ad830d078a0a4c12b43c5851a39847148f5b061a08fc04e87890f021d143b383c509a63cf2146cf5b0f121e04b578e29061a0a3c12bce2904820ef40ed81e30776522c6f5423d847a3aca120ce2904820a3476794a304ae3984a8c84de84af0a3476794a31e7a09047a681b302560bbc6e581e903da076c0f18043029a49ac3fe8813120a5cbc7ad95071dca095ca26424184823d6c1468ecf29463cf417781e903b62ccc7aa874f1c522ca41e2c68f07892cce1208b33051a3b3ca518f3d1eb60bbc71482951cc2010ca8288c8966709047ad828d1d9e528c79e81e903b637ac714803d24f249ac40988c9165339841898174878b178402194790d750a365a58e611b96084c3c483bd0f02076c0f183bf078238a40948e0b1e9a06f40d98b291d6652fc146828b1e5e3d543b48deb07b202843a9803d1cfe2d4c59983c50fbd2ca61de83c106fa2ca2705cb4b1cc20a3c71481db03c637ac0dc81af04822d2c73082911eb6372c3c48781077e0f047aa87650e9e2c945a9823916652d2e16182211c163d340ed8e311d660df41de81e3078238a40de81b316532d2c5944e319c6200fc1438dea9c630f041de94bf1e5e0a247188f549d1313641914e7f814255fa718c22105860bbca6e8f4d1c170c8c120c23f09b2027211fc23f1eaa0a4473082411d9e178c1f28e290c6204a47054241a94609041f284e084830f946df85e30d6238a47a48e0a847f0ef41df823f1eb6090476795190d4a3984173881b85de3192120c2411c62090405c83e5044218c2120cdeb04824a6c7594241848201040238deb05163982120c3c1077a52fc79783e51c5204a417a824101720a2c31842419bd6028440d423f8bb60f541de83c1047e3acca5f8f2f1cfe37ac02092d10142219c43887ff1c520c343118dcb04823b3ca5194fc848305ec10986910252202c3e082411d1139fe14588ff1cc108fe7148e9925a239fc11f8ece9d3338a41f28dbf1d9e49f473fc2fd0252393e022950e9c630a3c730423f8c4a176c1f283d51b96084ca518dbf1c523cf4020809f25a204ac34788670f82496c405823f2a59385e2c393b4899f1aa417641c98d1e04ac73f41918322133c29d4113855a4a12086c10d0392044a6f9c1df071d37662cb93cb0a55366639d95fa997f1cdc3f54c378baa10ac94e453f8f6e14fa61ac36511012bfe11c80eb0cce24349cd811092070d9cae5469586da0f1e378871c85a304d416843b18bae08a21d5c21d04320a5a198c2212226468417c90de817f00fc117948d017d0b3e3e39538859b087457f429da4ea20c214dd3f32b5e572a0d5ccb50371027634a82ef059a393c04e8ea905120a1c7868dd926363bdc40a87e51d1a385a04ec69505de0b347278dcb077a0efc04e837d1d8252846df8efd007e06ac78995071dbe385c12b928283570b3404e837d1d8236fc727803f077e0ef4a508efd119220543fe92791c2d02761668e4f077a0efc1678ec1294236fc77e803f013a541c1988e171e2620543fe9278813b0efc1de82cf1d82528477e83db059a393c6df803f1dee1a541778dcb042636641d88edf04ae089c40688151026496c3f2885304de09d414e829b0c52240c11d832d06561f3404e812705da1a947898c350356074c47b83c70e920eaa61ac3ad017e0ea43a481f92585240e1668e4f1b963b7c12b83bd077e2f2a167c2cf059a393c198803f0c610cc634a82ef059a393ca68822e859f1a541778dcb101a496c0bd8903066216a416982cf001e08e41374331901a0cc4481d25b059a4b6c3184331901a05ec34a82ef1b9616a431386290c4a0b3c19883bb077a2f6c7868d990762240c3448be092071e9c64446958d2a385c1668e4f1b961a6612d94608d2b0b3472783bd077e3b04a6594a11dfa240c70b43c584761f02166cc371d8230d46cc8dcb077a0ec41df83bb1be63b7c194828f1bb20a441428e311e1a3aa465f82f129220f141e3829d053620ac41f82cd059e04c409686990d2a4b0a6f9cc371d82385c0948df305de0c6478986911d312d2e6e583bd077e2c4c11c8b4a9d3330dc7608291050a0a3c7188f0d1d5254d46ec4df39c2e30dc76083bd03b6078c1478e310372376417a81af166d30d661a8df32a2a3b026f9ce17077a076c0f183c1051e38c46f98dd8986b30d461b8ec11c630a14a6d4c379b7e0a447188f0c986b3b7c1de83bf07820eec61a8c3706b22e8a746c03d035e031a745c5dd0f8657ba735c7e711d64a2a718c3bd077e5284a8c8efd1e26548c70b4df3837206bc5944db58bee186a447c66b111d1f16312864a84db1f14785826d08563a2c6da426d8f8a3c2c2ea8e311cd636c402283ed10d64aa443887e710ce09b479b8e991be63b5475b80a31d193b56718828b1cd53a663e28f0b0baa38c47358db1008a0fb443388710fce21ac954826d1e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x28b641381c4943326f41f1913907c244dc4ef899714620e54516851f143128c64c8931904c24412516c9df07860e8c3a5961f14c2550c52b4a2984ca265a50ac9bd09762766132968e89775a1c4ef85c7005e3e9425d82e9145112ee7d28a151fbe178c4ec968713be12ec514cfd305f23e3a25dd68707be0f8ca0d8a5107c23fd47fc8fed1252171c01783d306720bac7da837b00d2286425d83ed10ce494c3e0843f2af12856b4389df060a3e3a4ecc03b008e3e924dec5b5003a08d24b4c5e324590fae2ed864725560faa4b1c28d038924f61a88176923725a41d28a6a848b17e412249158f061d920e2c99107be0f8c4de83b9038a292c48a891b147227649f58a1512c607dca8294fd093650fc49e84b1145a28d451e85470f4a58144938a3102a2141250ac1c51496245433094d893b324542558a28927b0714525943f146a24540be818112c615dc9b8491b922a07141068a4a922b264416081c5149619543d68571299603944b187690ed61cdc36b8a150736276246bc1e103b206f23aac0eb0b2307ec08741c5838a2b1451c88d712c6150c2a29460838b235c4b18573038a18f45628a390f3626444de94cb017216449e8893c8b23235c06c8962838b2b1451c879b11ae258c9da8991137a0ee4a7e8eb326ca28d42a28915282a29149d18a3127be1d5448d88c710b2165c2c881c5281f13ac29453df9d660f741f193de922b1e6c2bd83dd07c6235448a875527bf1ac426d53d181d649a60fd940f0b2d3ace46b944e958b4f7c46bc39f11ad28063be943491af49a475981c72a2a2804522879729fa26444de83b9276a50541f183e1142a035c51a857d11ae227c9e88a39158a5132759d515276a0f8c1f08a1501ae28d42a48181140229143cb9415132226f41dc94fd0afa23dc42c852926fe224c47c95050fe652547598a30a92b0544a4a5515a7a228e424b8a2ca76b0f841f1872527694f46a7e8a01148a1e5ca0a8991137a0ee41f083e30af607dc2a593d10b2a22fc46388f728ae4ed2a7ec991137a199c3358a3d093228b29e8c50f24d34f2c5184a01aa0a26444de83b929b628e42bd879b03ee152c9d18a3129fa28d40c0872314024fac9e88a29092a28b433588f709d613cc934852894034e8c5188991137a0ee4b06815914021bc498c96eeaa0b26444de80eb01e624f424d8a2ca9fb0f741f083e301ae156ca7e86d109b553f650a839d13b1536e3da943493230adc4c854d987ba0f8406d857708f9532e1ee83e108f952be1a08252a95707ec9a954a3a7fe2a02a4ac3df07c6141250cc3e107c6286406b8a52a91b0994b53548b8c7a1a12a44c1d524cd51eea3d8a810f4a2a1aa3dc79f0f4229faa3cc67d0ea63e9a918d2310565264615a8990a8e31994b44541587be50524c8c2b9132151869b28a34a89f15cc4b153eb87c6144c2868a452e1228c29e5c3df07c63a560b0850493233a544c853a38dde57da74ad39b145a28f449e93cb14964e8c74a93eb147151362538a28a7bf31e44b153a3927a020c51484a7127a020c51493cb149628f49cd8a2d01da0f741ef8a3903f64e8c51a9439118a05a49ef53a383f619941ee83e1289a4d944b193af0a9602e49d19352a89b0f8c1f080d7142a158c1cf8962a7974f2c49e83dd07be51340418439145115a63d78568a89b28f49cd8a2d01da513451c8a3d27d7129c3098a28a79728f449e939b145a03b4012801d00fa025c9f58a4b279651360fd811102d2231499d85430c2229143649614a87f0f841f187350ac214e2a0ac6dd0dc24fc451853eb80fa28f49cd93eb14594e6e33d939aa7d73a549e5c4a714714ed650a872301ae28d274ac0ed03f604440b488c526763a549ff8543146a4d944b1539b87be0f840808492a6cb06349f551e9884a47a29add39326674e6c9d8476d82021db2636c36f18d94b960ff9414a5930e9412b529d84ae2d84a4a529b873e338a593d29b06162c9a94dd29b211e0bdc83f529b85ea0c3488c5283aa7e3962925c5ff0df639ea924c36b1f2144be0c9964ea22717fc3778e7a8663444c1984ed587be103ca6c8ed48c5b18b431787949ecf5874af34f63a1e6422417d90ba9eb7197c32985cc9eab1d6c3af84e49ea31bc4a1f4f4dac6a3d267a48b5d074a34027a4c3972d093d0e2d894708c9b15843264f3d8f161df438e4f378bae17542e8912e8d2b1edc34a4f2f8ef6141a790c3a719e13c4e3d8951e9e1b16a41694f0b87be103caf485cc9dfb1a441694ef78baa17dca9d4eeb95520d6c5524ee597de0d6c5e94de386fa378c13a4edf8252365a76ac6ef0a0d3b3e13b82b29d8306041204eb781da14349ad93f72dcd3ace1dc95670a813aa60fb85470b2d319e1ae8c669d3307ecaf04e6182be44d2718d333029138a637d953286630cc48984e0b80be0f6c92987c1097a51b214ec29d262d37ae14282b298f70fe421c4c33803e005c04b49218ba224825aac48b29dd2d2e245807a9667007c00b929296531ff40a44b2786120bcc860448781da07d41d985812d222184b07848693f31bc4b77448790be23c443088930fda1e9c0fc942b0cca03b42e88487021e188c05d864b24964f3a47ad36502190f16325924925950a363db9738848307dc2a392bb279614a211fd2c90db508f611f809d03b6078c714823d051a09040d984d91e99) (ReplayFast.packedGroup 6 0xf8c2b9857112fd0f8e01785670ae625cc1f1850f12f516f6368930a87c70f741f1828d038a0e8c4ad86d109c10b461b88828805f159c01782d10a1e15c4542850f074a07144d182bd0977184453f42d1a796159c53781f70ae229d41cf83a7074a28744f18991038a270c98c837113360af415d85cb02ee29c44a18a0500fa2bfa06bc8c71d5100be2b393cb07c20f8c25d802f14da035c2ae8a1d073e29d2017c4bb07be0f8c2de850d005e0b444b184e9203e0c248064963a0420c2480842d187ba0f8c16884e920423ec482c42d187ba0f7c82a8fb1203d00be0d7850d0b8e00bc1ee83df07c20f8c4cb84e905a2421486985e31d260bbc1d082ff05d20bac0e289632189265e28681af0b8e00bc1ee83e107c60b4486b90871f620bbc1d082ff05d20bac0e290c912c7035c1b68a7a8b7b156c53b44bba79616f44b1899907ba0f8c25d899693330e942b88a8c92c707141468a5f092a299a2ded3cb0a8615c44b18997132207142de828d14e516f615e82bb133203b414681f70302272c543947b151a0ee433587230b7a13b41204999851a25324cbc3a507422a344fd86d106ea0c924b1ca81150a22b61d289628b7b15f40e9880511ee22b4a0744bb8d921382250c991038a0a344e5448386d60f0c4c893191f210d26050862b04e90b461ef83e3217213a485a41a197ae0fa2033c1e50f2900ae2f195c8804b1bc41a4401d87c60f7401291f507c247bc01585b5003a08d41778067062e466c34d81a1050a4602033c02b07ba00948fe8291004a0f741f191f5133247eca9190d8804b0f8403384bb0056120c9098da3239a0f8c9078999008200942da85bd003a08d4177831721ce469409581af029a1fd40bd82d1064e0ca4129916c89070f7c1f08067240a266402085df29e6019c1f183e1241e266443887ff24f2439a033c02b0522019a0d0c13506fa0b4c92092ca80cf175403384a10c4626640508041005612ec03e85b5003a0fb4492886710e221ac92e87e72552111406180c7256a08d40f980ed022205a446296e7074a07141b8828d1052268c30894a280cf2664050804107be48244cb83ed136e219c43884830fce030c06381f324ba3d5c7a983e324320f7c9048999014200ac25d807d0bea0a14088918b0fd2068410a862b1cee1fc403384be936f2664020802b07da219c92e8fb7050a462a4dad25d10ce552a4d3c18b0715266601585b5003a08d41ee83df07c626644d396fd20da175417793312025269e147802a933f496cb9b499980560f74147905a932f0f7c210920893130bfc63249838bc6558a015c02b0943107425d81230976009400e809687a74b2494e4151a4f614e2015c3d30056120449881510612260cb47830905fe00942de94a52196548412d909882a3277c2b8895b07ba0f7c1f083e313f60e7c1d289d31322035c4db89e70772128425389eb126a31948f3815123e924d63cd960c894303ac0798935094227820a8c3df07c6054427b850513c5260e1ee90d892630f741f184dc92534eb437344818ae64eea1e9c3d3221e24a41f1913907c244dc1ee912b1262408c05089830fbe1f9c92e887107da1684a7b84812275260e746908892630f4c143910e92530f748958041050e408a1e9c3e1226e00ac2e3802f07a620b4965837b05d60df488b43d387c244dc31580a307c644e41ee912b10de2224223851f227612041f3402b87a600ac81183e307ba170e23984dc80570f4c1f1913900560bbc0209089025613d6a8783e88903176c238913c87a75c1c015c3dd130644ac177802b07a62034240964b045d12061ee85d722550f4e1ee912b0bae0f741f091ef125244ac10883e323ea0f7c8f383d309024c648b396cb0bf246ec405868f0d3647f418a919a8903497492d892904220a6441d9181054e0a1c8b3905b00d217e401f80a1097e111a015c3dd07c247bc49481c504220f8c8fa83df23ce3c0c78282ef097601f41e9802b27360ae415b8999134e24c424084830f4e4f2c0fc8111133617d42eb87e909ea08a446a880d0d2e202a015c3dd05de4c648b3802b2302170c406964b044d170e1ee83e123de0f7c8f385c7005e496c92292cb048a0dec1be832705da466a015c3dd07be479c98c91670bf201a41f091ef125208441f191f50056170c1448287050647ec82d80d70bba57bc01f80a1133e12fc40649298c4618ac49491fa93070f74895821107c647d41ef91e71e0a0f4c15a82bd05764c649e5828d06e24cf48dd88292d9a51ec4d18983134e26d4498899b135a3a6433386e709ea22fca2b898889770f741ef922f097524a614491808b970b541a483470f0637ca25dc4bb2d0e24a42e58a15132e0994133826122be28648824a15ad0e265c7da825b04be3e9450c8fde92535a1c4cb8a15125228a42ea825f04c63ed47d29319051e0a4414c82a71eee3ff47e3804129a654b2514c4bb06d23f7a494d687142a12ec49483692d0e28a44cb8265224128a61338996925300ec4cb892907a60f7c1f1828f05220a141338a1923aa471482691dd22f617d404f953110ce382ca5b4a1986324c2a50ac4bb2d0e0f747f28997142a099c8dd4a15932e0f741b485cb04c2459a25dd68707ba26f425d8fe5145244aa25dd687137a277c2e3802f09760ba4a5244bbad0e26f450a84bb13be2864516835f132d)) (q (ReplayFast.packedGroup 6 0xe2c0be838d0e420dec4f08529116620040db80431d3d278634d949d1d1d272e4ff83a512b9271e4c683a512a526ee35883229323150c2a2859d12e1261610f821b043a0e341c587832bad080e0eb9266837f080c0df45b78c7a567a1c0c2bd051a26442db89b1070226122dbc5b70b921b6c4d3821f04322c9a4d3c9ef12af18440b84577843e086c9244381843e08741ce83a7130e269c4a942cd870226ec4ab82cd1442272c51b8399072e2a0c2bb89708703255c15b8380932f5b34b6a4991843e08642e5438193960e021d5c5710d950dce10f821906e6271a1c0c3ab0702255c16682b91446277c1cb89748b7f0da410f821b1f210eae1c08957057228ea1c0c957059a0e044ef89c28703255c4cb89bb0cfe12d41c085bf12ae0b344cb89df144e264433080b90755277e10c821d01ca0a5c2e2c471038116fe166898707320e5c4d8857712a50e063d28957059a265c515898d14260e041fc8431086a4a9c44a888d0fde23bc9c9942b017218f42e243818cca1e941c0861114810e061da80ed03f615ec011821b0b7e27e44e989ff145e056437483f1246a01f493987e90fe20e0446a49d382c256922e2c957132e28ac33287a501da07ec01180290b8a16fc91a843902c20fe4a7f86110a86290423e86ef280e115a4e6c6c90e35272e15a895693930fc423e4577843608742bb967301ca48c24e3c6d10639271607696e8935b25c41cb8a209323087c10d89ad072e26444b349ad843e086c50d8991a72605a442f8881135a26424e1c93b12720e5c49549c1a2c6096c89249bf83fa4d4a4ddc4af137525fe076897e937b07e4b4849bb92ae129c00d8023012e086c10e8a0113734e3c15942cd843e08741c5838d03c21e1416649a3a91a3dc47b7499186b226424ccc1e70565265e080867b05992606332968c92af265c4ab89811376268c4e68999072e26e24d1c981134626ea4cbc997136f039432c83aa932f26044dd8997139a268e1d2839912ae268c4dc49ad86a23e424d1c21f043a269a4cbc219043a265c06e899b8cc20a5a4cbc2c113030af44e38981051a265a1c9c1970725266610f821d2621265e30889c8932327f41cb895c92ff1e8cb74497b82c208241bb817492ef1e0c3bd9489071d25ce55b8aaf0a1e2aca4b6c26104ca44124b2cd5d16f215246a84963a4964e324adc5f70bae096c30e4949808a25224a7c6ed0c092536022812b1293556c1f64947809a025a4a2c54b122d250e4c389390106285a4a0c95f1442151c50f493f92b227a42a389e4926f0e7c645493183ee07d40f98ae4925b1cd4af14393843e08743a0839292371324b8448fb83ea07cc49d48c18d120a5a456c5df07d91dd621291b68cc7108482345c788423f722dec39105d916d624984b48a7f1e6c2ca44ff89fe022225dc60b0f9d120e1ad888087c73f9c2108fee87c307ec9a143df85aa0c6a1aac66b2c090c5e1c5838d03aa1de493342418cd63912017c8fb11810076017801c838b0d54b04402f805e24c204ac36f1ea100be239802f04824f2c04a850f07be25b40e28a75137a1b5c98541c5873e0e9c1d28a1d13c60714104837124ce4c2c0ba82850ef20c5caff43df8482025428786ff279615d41f14095a79609042c5802f07be0f8452f89ad26160c5c18c8177012a253424184bb12f613b60ff81b90943077c0ba448383f601f40e284a1057a120c5438aff141d12ee1f083df26161b5c1d28a8c87c316f41efc9bd005d0f76aab83e88483159c2b88a850ae625cc9e589a30482297c54084a9097509061d385bd13d5035e3ce96e8805f035c254853f0482143406b85670afe139c01782c314be4c0c2b885730ab6280c530896514a60edc0ac879b030207dc24c84b11d52293449b893e8483035c2b3853f09ce00bc16183dd14ae297c98185730ab6281c4b98a7702b20604120857f093212c4531894707f607cc07688031122150415c89c487bb12a406bc5670a7e250406b83dd09ce297c2b88573150a22b44b943dd8ace250406b83dd07be10e4255849508e201f44a38a630cc6159c2da892d03e603b427689c502221fa494a8775054509061d983b91322271206bc5670a7e00bc161854307ba0f7c28680d7087212ac24a807d0b8e07ec99d88c502d2044407680eb07c215c42b9891b1321035e3d2850d0afe139c52f93030ae215cc2ad8a0314c2259452983b70dd24ffc0fb8723117e035c12088d49283159c29f857f005e0b0c53f850f0a1a2a1c52e85710ae6156c9818a8b12ee29e45058181076e05640fb84ab092a4ffc4a48a65126f4d2c45f477584d60a5a331c571150913b6332866714c64e6c4e243e1938212544df42418cce198c3ba87710afe0f7c1f08181048213b43f880e7092615c453589c1125b0e944c845c78a1a143c2bf893f129a4c0c2b885730ab624dc4a7892d128a0edc374872301ae12544a040d78f4a199406b453fa79614fa2dac57312e5035e06b88f68a7f16d42e381c50a7e25b401782c3074e278c2e5c3710635171e29f896d074a16d62b88a748a7f00bc2ba8a7507c616f44f183a3038a14fc50282c5143a062c10181b887c729d42e385b5128500be2e385b5279600bc1f1896d0aea29d42e5894383fe06e498581df03161b6c0ba8a1d06e20e640e245cb8aea29d42de89e3051a0e8c0e243e3805e) (q (ReplayFast.packedGroup 6 0x87c10e80bf2622008c01680c30046006c10f821d017e4c445118975073614aa061c0230576087c10e80bf26220b3410c84a3052e02e406192c1127224ac497839b0c2224cc1b9894a8187008c10e821f017e4c442a196670ed61cd44a086d70d9224fc1cd89530c2225e2011c02312c2087c10e80bf2622284c1cd89d7146e006c51d82cd0432198414b80b901ba270c2db92c08047087405f82191336087c10e80bf262226b400d8023059a02e406183970742288c4e8866701ba270c14983812582120c2a1856f14490cce1ac89168187047c10f821d017e4c444af839512b20b3400d89750cce26b405c802313860a4c1c092c10906150c2b789788037008c00d821f043a02fc98882cd04320af432b82bf052e270c05c80c3135a14b44af895306fa08e41ac88bd10ba216c423929506661dcc486452d859a0e5c4c388bd10c21fb44f940c38432087405f8657052e0af433f80230036087c9888745059a086c51b8961142626341be839b0472455c87e864911c623ac92e881729324544232847922a645542a38e768047087c10e80bf262214b401182bd13fe2584509839b0b7e275a011c0c3043e087405f93110aee27f499e80228b6f150c365452d843a02fc10f93110a5a257c4ae83950b7e2562296c21d017e087c9888397074227f42df89d08a574cf44f744a38cc202fa162c571278100960af834e8037009415e8025017e0b3400d89531342269415d86670f4a24bc95e8837252a231c477933b1d521a142a1899d0c7a1cd43f5401b804a087c10e80bf2622006c016ca2112e20e6c99e89e88037009410f821d017e4c4416682bb005a288c49c86670f4a4af494a88ef2916006a016c0bf059a087c10d821d051a4cf42bb89a7005a08e41629142805b28343088a08804725741cd89ce8037009415d8219043a0a5c05f8029043611cc22f846f2cce1cd4016801b2d2e02fc3a2821f043208747e48f991f7a3f0cae382f31c09006e23996670f0e0eec16682990046006c04b849504122a640b68f66804b009451b80c3017e0b3410c821d057e195c49d829701724d6c24c8a2a804b009410f821d017e4c441668219072e25c406182bf0cae270c14b80b926b612644b340c3818602fa012c21f043a02fc9888a21043e087405f93110946284c16682990582087c10e80bf2622261c166893901d6257c0fb82190cae0a5c05c852b053e08e44fe802510c21fb4085825904ba0e84886836913a1009610f821b110230d41a88025144914ae166893901d620dc3f6810b0952250a251c0bf057e030e33080c28703217c47888610fda0b3410c821d2d1a16dc4f940bf8946037405f83812bfa289a251c0bf059a0a641c082c1136e0e045134393831a157c9b941b781b257f2061c2cd0532086410e94eb052d02fe1c082cd043e08741c9838d07162614390817d031602fc52489b1142229f44be835903ea08e406181b70a5a14aa0dbc2cd115e22cc41a88631dce2204b488a691506128c54440c3859a02fc4d88985142208e41c08a49043e08741c5818b12fa0e4c53e837b0432086c21d80c3052e0e844fb852d11f606dc88389e324b6238caa38e89220106de47d821f06f608640db89bb10010f1631583c48a5b0b3414c8547150612bc25682c0836f4b2c2ee925b2e45030e05f89b1130a284410f821d0716062c4be829308760b3411c83811492086410d83a1036e43ec81381b5018645243f28477102a52648a241b7817e0e0410f821d0716062c4be837b13622614508829308760b3411c821b259618ac051882d0fca06dc06189e7205106de10c821b203206bc83e40bf843e08741c5818b130a0e0416689c7139608e40db896106b202fc10f821d071a0e2c0c5838112c21e74296839312de26144e581df03aa05f43bc87210f06264429484b713c20f2c42e88472862141c4b549e183f2047c495452d859a22bc459883510c63b9c44083cb12ce25c40fc84a5125502fe1c0821f043a0e2c0c589c7130a272c0db82cd072608e40ea817d071a1de4390837b04320a5c22e821f0432086c10e80bf13d6406205fc96107460b344b7821f043608744f089e3007e27948a39153013e4b6c2d086691d1e02fc296890d107222ca4f2c03f0436087496580a11322452423b91451d2e52624c8c99112dd278e10c821b043a43ec965910293c325bc10c821b105a1f944f084770186264488349e1905a1f944f080c3807e030a4f0c2190436087487d91010082524a0dbc2cd0702087c10e838b0316271c4c289cb04720e4c1bd821904360e945198549036e278414b89e308ce279487d910320324b2c41684770fca440402080c293cb087c10d821d13ca27ae8149027205e18ac05189e7984e400a4f2c3a7007e030c3f28815256d030e16682990436087432c82c1020a531c06180a1228d278e10e83a5072628cc2a482cd043e0e2c0c589c7130a272c11c821b2061278614988fb843e086410d821d2212455c8a5917108d245bc31580a3184e42720dbc39307020e945198549074e087410c863d0e9e0a5c40081b701ba23ea400c2190436087487d9149229a13646329144836f086410e863d052e086c0db8473220d06de3128219043a18f414b80b906f6087c10d85dd036e45548ac84d922a25264406925b259611a48a941b787260e04519821f043a) (ReplayFast.packedGroup 6 0x28a22d0c5a101de28343c38a0f279a0af42a1858303ba07942c282c7037a28b412d8899146228cc2a28b950c222e5a519cb9f0c222e72518cb910c222e4a516c5430b0616145168899164a2c7c517c545163928b60d98309161d16861f8841d045228341778315058e1684514c5431ca6392c44c85d507ce011476f4a0f81de0fc420e8a0d0a86283c17782c71452096c72988990baa28ae0228e30945308a418a82c705de0fc420e8a0d0a8628a473e85a1024e394c44c85d5129128a65108c0b0bae06cc6e64a0f87e2150c0f585870f1a16141bc8a0f069d289e72986991d85289615982c09447096cb474a2187e210742a18e031ca6397c44c812b034301140d0814c8b43161c1f885430b0a2bf409384dd2aca0bbc6328e1b1d86010c0d9814d0fea49ac92d817b102608bc2d085a30bba378c98a8f10940b13a43e449f38b0616144b28b890a8e15145bf42fb8b0a161c17d954f13e6389a4fec54309be55947168def036228121fdc3fb1c59274622c89fc87f7160c2c381e50b0a0fec6bb8d7b0a8e28845c743fb87e2160c0f2858507f627446ab854716fe288623793c887f7160c2c4850d07f635ba50eca1d0b06161c6b18d7f0a1a364250ec587143a287e289850f1a9d28762c185871af614446ae49e38d1e1a4450e8e5e91e751dc47544e38b0e1614764954f1e5908b62c385851db2553c7a34229941a27a4077822d09c6096c23a8543142e11bc11495631e2d08a6185802b1e2208a4409881111da4aa43e5c6bb0b524a2a015d5d3273e00aa271ca0d01de08b423782c71ca639d42a184e3142a55944388e4b0ffe22643e5422d93d2150c3c3877f0b06161c0ee81e50f1a161447983f1045a39d46e480f1036206ec23687631cde1d345cc8715283e3992116c3f104b608b43bf85830b0e1e3438a8c111ebd08b612d8a1f058e0c3c021822d102623b44f195651ba650746f74a1f84b603c40d8803f061e08b44f5cb29102923ce4f4854311e6096c50f8f171bba03c40d8830f09c63734ab289ea943f23cc4f4956291e7150c73a8e531b9203c447984e3143b55947254a1b85fa526a507d54f09b928362a185870b0a28342f683190b3e283a50cc60f0c262c8a4bbc97716fd285e3a89526942b1754ac64a0d8f0e1dfc2a1876703ba07940de80ef1b6228340f5878d09ca580426f8715258e5594177838f02e655c422c846f0426160c2c385852c9206cca0f81491da23c7c7998def0fea04a41eb8069007a02843e04a138ffe23aa508ce4f24f9283e11a801915f928361b885430b0e161496384e515fa17b4a414a0b8056178c9cf95d29413231c0e984f10b31281e02193aa940b3d7c7328ed10bc2010c09486912a21280e76684e91d8d28063c3877f2ac127fe72d851f1cbd27f6799851f1e7d27ee6cb83ee93ef3b4417c8e6493e73d2c1878e5e85f727cc71f8e0305f6383a4f9cb831dba0be473a49ef80ba017c06049eb82523b0a4f4c5d30bae39d24f3c68f0d22279678095651d85278e2a184de93c315c4364930e93bf0d341a7836905d522bea0c88ae92ef591c5b146e98dd25772101c36712ee58641a587790405275e058816f2d7d1b0636786c10b9927461f88d5c939f1a442ec874f0c4a1aec47e925b02f6378a0b2d54105d9052e0a581650a09272e5a1854919551ee63dc9434938f370c23049c383fe12849b949bb80fa05da4dbc0eb0de526c60fd80eb0f4a199c44a888d10721fbc45f88ef257a0a94088810f2dce516402e80350c4a174421682610c9652e447449ad899214124d3d2cb276126961058172934324cc0b9499d80f252ea100c7a526d5036e10080db0355266e9af9276932307fc0bc81b881ff03fc01840d58ae21daa065c1ff03be06e406580d5126526362af9376930f06040fb8dd88de707ec9a2414b8a064fcc37982e880030004006814a930b0ae4a5f497da9aa10124bcd53f226d25d65958b4d16ca223c5b349718626564c11a496f8aaa16740eb940692d70444087805f006a028404494a7018d25a6ad4824492cf00dc04445fb8bf638da00ec01d1eb5258600e966292bf0074b994455803a115239cc01d0e71065600e8194835700740d5495d803a32d24acc01d2de5254e00e9678929700749b44673803a19ca07ac01d01e9250e00e944a811b00740464091803a02424a0c01d285924fe00e94129277007496f40d1803a0342066c01d019919b600e866c850300741404939803a4a1a0b1c01d02c524ce00e923682cf00740b34031803a00c22e6c01d0b9924662b993e88d571aac29784d0845724643a687e30fce23b447586bb0b5208aa497c2f91f6122c604188b09257048c0b948fb84b64202421c1290d22210a459d6971f5a3e62457cdcb04be3932426c6ef2a79200612d902a80cf078c033452b8b6614aa1e9c3c307a51dce39a95b28bcf03b49a745bf8a1a223a171c5c905c516de02389688aef1ea4b34456f8f525b6a07cc01d05320b3407c452da64e1392295c5bb2c250d562868354894715fc4264483842a4bea1c0c3b728150b8e37a82e286e709942f3420d872a59c206ec54526fd030e2ed8642817f07e43f48169252a217c486876f0795006e4ef801a805b1bbc259401b859a0a6400d80c3005a0b0200dc0bf041a006a061c4ad003500b605f8b470035008e17990908037)))) (q (q (ReplayFast.packedGroup 6 0x774029841f000213a40608063009e03c473a87070ca903c60ee8053083e15e2031c02b04da135403180f11cbd0306029800109d2077420f9553005609b46d88ad110e221a43ff87c7018213540318da32a723b8a060c1dd1b62011402780c11e9655947698edc818307741f285d5009e1c1cb4a868d09c2077402785870b0a21042684053805609b402980c108e6377a060c5a72aa5014eaa985a703ba109c06080f100a6395a078c1dd009e096c5e340538182077421385d500820fb443487c72a723b8443688ed01e2554c027877f0f1a368c38a8f290e0e50740b883131d8d00060ee841f009e014c2ea83e710ce21c443692530ffe229c3e484070a32018c00087071c7d077627181dd1e0d07aea4f92b683bb13140ee41e59922143c64641dd848a3c5c38381eb03ba05d4122804f0efe1e340f2871502e1079612284e1096e279470d84ef1e2e279c02781eb03ba0794a2f83711a1e0b4c35c86b70bc217641d28e531e222df414a81b885a704a402788fd120a05ec3fe82d3072e0522277c2451e2e279c02784ef0ba61c1c35c88a50a3513be122877f0f1a1c541228f170ba61c1c02989e7009e1ae448287fd11fa494c0b89553005609b40f581dd0b0a138470d8175096e00041a88371086a27942778ef508b6085c48b880b11b63bec21e8d2c848b5574015826d09aa09147809553009e368c7298e1b0256010ca43926b1026018c12d82268cab278cb4a45a1901e1f1ca73458d8d360b4a2c1c2a7052d15e60278fb08483177c120452186ca59fa27ad54f09c113be1ea83d71de9096601c82591b3d138e015846b04d9131620e84270b19013e711804e85f7109cb47424580561364136404f85f6554c031804f048a00ac13685870b12397c1638e6509b2394c02284270baa0fb44339253140a55dc72b42fb85f6013c73a83091c7d12c621489d8880300e402e825901110bee027830b061a380a122c02b04da12dc26a82fa809f1004015826d098a013c26a95651db9013e262955d08020bbc0278edd1b46369c0318245258e3b0a122c26113de100470780370856510a027c78703ca0a141c884c505de013c9638db1007a06bc12284b11e963af46de8f1707b604ac10a809f13de4d64a984245aaba0bbc6d192c72a9a3af478b957b1ed5013e262955d009e368c122404f8f0e07941428391098a0bbc96380532aba0bbc2588f4b1bfa3af46de8f1707b6013c14a953112e23dac4338ea3248a52dc13094030d1a0c9c17344b185de17b425844c5861a36c2258d4832ad1100620082f705ea0bcc71f8e1503d607747018da302e5036e21180da88030d44aae43fba63a094a1c0c5ed00961b4411a4245851e37f2120c2fd264108a692e8897098906a64e5854b0a8a2d020cfc129142103be02284f481b713a450294b128d100aeaae802b046e030401580ef01b6150cb0040db83d607740b981a9033e088401582370436150c3c3877f0b061e342c2806f00c61c5426f822909ca12dc1fb894705f62eec06d8c8f02e21d8c32a96ce845307742a1802b00de0794ac482292682251a114c02b00de067c11b854300c6562421182c709be251c7af956508de12c4187819f044227a416385432c02160c2c28ed11bde27f409481b12d9e37320d4c02b046e018c0cf82210a86161c2c2963f0645067e2c3858900564c5c2a1819f255a0fc40d492c7277628044f98291045211bc22c8241048a06cc1fd42458b0e16245c38b8e848308a47948e1f1e46377c78c85d9007a08b6a728e7e8453150c50b41a9833e4ab473a846d1cde1d340d4819f255a3994114854307e21e1c0f5877f03ba1d8ca2f8a1c8453380c73a85430f0e1dfc0ee81e508da11bc3b18e6f037635343a68b48835300ac11b806305de150c95692c709be12dc17d419f805603be11b8062805728340158e4301de554c1148e65033e394c36f8e57083e17541f3886724a6281472f8e7d024e380c2a188991291067e0158a0d01de554c36f8e570452135c72f84e90846161c2c28d4708b227fa084c42d01121fdc0a34069857e251a015c0ef0452018c12d802b09ae01a40d48423085a36bc0cf84590211067e236846f2aa61b7c791819f1bbd06a679f846d08de11647ac8def1e66067e31195ef250253da034c22901de00ac031825b03d607740cf959700d1067e2c28bfa80d308a407782c70056067c35283f5043e1e443c686050b9a187c16184d70086175c031825b00a6150c2c181dd03ca15e42c489d1035209146cd8f1b00d213bc278845909c61484291846d08de08b46f381bb0362570c745951316f210040fd8683048109161ed822901de0b1c015819f0d4a0fd410f87910f1a18142e6861f0086175c031825b00a608440d484b910165c7a0d4c58717f1067e26b804300c6160c2c3858518161a64768959914063b1c6a38d490f92151caba887c80570b1c114806301de28341a885430b0e16142c4802b09ba2bf4ab281270042105451380430bae096c1f38bc710ce21c417c9253248a1ffc763814700d20914a9b88db0f92067c0d480f3070100ae163822900c6096c0778a0d0bae150c26e858d2aca00ac21389f68b1b56242c385891e0e3bd421695451b5503be2d086ff01de10745068a07058e0fc42a18a0f09ba55942c64a0780a60b1c1848a06941f0fc420e8a212aca) (ReplayFast.packedGroup 6 0x382a4dfc665137d0d5e37d8356960707fc581494b843e252a4a0c6771281391694b82492be938fe184830b21a138de0ff9309146119b6aa0954e8cab006c33640ad815a19525a1ce371c7e0e8c1d28b429c07380c1d083a72c5e34ea4fbc9f71685302e605821b068d390eb1d8b6e9c7f32141d38b6a9c6f2e6469a83a1196d38c63d08d3a9c5b1d3c5e44e29827a0302713c2dd0719388e4528c109c3f2c5c60183a517cd2d365b7835d1699142e0b093f10f1e142a70dce1f1c352d6e5ad8e23190a0e6c6754e23a64a0e8463a4b5b96d64c945ad4e1fadba0e941cb8be49c372c94b718b149c2f0b6c1c54b2f965e03cc5c24e159786307c1d38b1e9c1f594c0b84937926e31c2702c20d1e41380e70185132c522dba701cb750a1e2df20b3c1670a0d37f64bb83a517130e5c67c466d8cda2e223b9c7730331330e5f38c3d0472330a6f9cc4f0472334a6f7c0b10505128e6838c3d198634143cd866b094516fe5f58be9179a16fc5d24de789ba04ec57e4c8d991a13926efcb3b18fa0e9464b402f8f3600bc2cb4a7994f2031207bce61040e01dc07b92849bbb1eb43b44dd9abaa0c2453644cd899a1732065c35f06ca05c2048c0cb023602449e440cb819649da613c737184d374e39a80c49b9309847734dc38f0a1da24b6c96d1f5136f62ed96c90c8d355e9528d569b6308dc12781ef9b9607ba6abd3950cd901e603c817292cb25944208b7f0a8e355a6d7cc0317fa152c58b416383be02dc0b14dab870e04f41764da78722063c4fe838c99b30efc0b18031018204f41a74ad981e62b62541c2d51505229645285130a1a33641ac8d248a17142cb7d85cc9b3f011c80d46f7808a4002207c6f7081d366e8ad825b2235363e12f826322012006400901a9b13096c8a246718ce25aea5e8cbd106b62fa234cc3bd01810d4e1a9869888372c8c588835b162901e603c8161083535fe09d84e0947b011c2fb825b147935deb518fa29a9b02cc0ca84569a4324cc0ba4ccb97ce5a2c5fe44e38f661c543c787b30e2a5c9c2714cb58df605ac1a683131c51138e3c184e298cf38a403d93f286e73ff489e837324111a6634c817106ca319a655cbd917ea0d6c6124c8d8d561382613c7ad0ec9302e37a834a976b1bd49cb4b9d83ce07640ba4b898c7617325c3c3f109c12e0e3d087971b1d2d1e0c08ce894f736242a58545172103c61de80c501e229ea594c78316512d064ac87149657152cb354b298c761bd2562c7412b612abe30285cc8cb7196c32786f4951b13bca024a8b89de4b1220cc00108312a2603b824c950f070c8fb4a858dea031253fca7f08563dd2541c369272d2a0606281ef0dea094a53fd055084a3dca0a5c1c3029529f63178a7b8e76173253cce170dee17324b8c331084e3d8c4b895f1227d29de213842320a929d621384232251103e20786048193509c0644a73a1ba10ac7c94a718ae211f2537c707209929b6536842b08423e2a536cf89084a434a37ac6f90dea1732535c933018119d614c82cd0cf219d44af95da94d31c4438980c494cf44ac210913294cb3e94215912a94c702b40814a61a63e0532384c7091fd210847f84a5fa2fe10842158fc094bb10848e44a5792b21c5a529c601295d294611b8dcb058e0d142c485cc949b1eac3b24a4b97e6143c5f54a4985b600c2522c6c70649290627785cc947b1754a9d4a3b82de05b42bc4a3982de05b40604a3792ba030251ac5d70ba24092519c453016d28c64998872945b135c2824a29a666332a513ca171029288613f863a943b1ce429c49d193a2528250bc03d14231ff43f29348941f3a5c1134a0da3ae06c482545e18bc2010caa447e390a61f8a503d25d112e4f3c00784c29407229c28a41e583ca05c2500c6232b811336266845693ff0e0c14b49fd858e0ba24fbccb7074a321229bc5370c6b18d422b45358a6a019a4f9c7530c9127be15e837893d303944e140bf817e179a4f3c1b504ad279605081b1007a031ca97814887130e2414149e38e6a06624ebd1df13a34db4aa741e583ca272e2898511194526760ca8451016d25c67b1830f05f246ba48fd01b224606c484048a5ad4a348244cc45912a521062a5854516ed20660c9880f831e00c205fc359047202fa3fdc3bf02be030207bc20701ee0302101c2d504051e5626496108f2313242ad94408f1b56e41b295ba8f0f082cb72477f8bc6574a3b1c93b0e3f03e4159407780ee01cc06046df856e093235cc1410d5e545a354c5d324791a6e17e95948d330d4c5da817106b62ee2000c001133917ee00085fa8cab00044eb462d80025be22d3c0011ecd1626000862c8b0f000497244cf8002133a285c0010a15161600093e48af30004b0e451980025bda277c0012709138e000926e898b00049aa44178002105a203c001244d0b4e000871e858f0004354413b800204ea14ac001276509b600092ea848b00043fd41ef80024bd20eec001123d03c60008818818b00043ca40c1800207ba031c0012dee0312029c03f007a4202027c5bb0d4e00ae9c5834e80030004015841d03ba0f942c485872aa65514ac48f1e805755740008e2d000200ac02780531e7d013e0ee83e527a500ae03181dd009e00ac13684d526623cfa031c1dd2aa6178c2ef8e651b463d7a029c1dd005609b426a95651ebe09047684001858e)) (q (ReplayFast.packedGroup 6 0x3dba207c785081d35fe737928499fb3f041604ceb8e3e0b0263ad42118452e265c48d109597408c1604943928633ac1d1839519f92a16b84927506f108fe0b085070ef608fa4a1cc75190916d622e85b48ec7006c713838b12763ea208ad4cf022914d616d8762847f1e0c3c58a7883270ba40ad8172824307ec9d64115849e2a246d581ee811b3eac130910a805700ac2b3802b0ad205bc04685e52e0608fc18a8acb051216743bc838d0526070479f408d8056159c272404f81f23ca2015c53512860da41df801b056e048408a816d06de03d402785e5011a1d847a18e791c521bd4015408d8bca0efc11f8de71eaa3dac9f9404f8ff60efc6bf84e1011a013c0c983571db9250e29a8369077e006c70585e502da0dbc1b582c112863d0c73c87bf151a1bd47b149438bca19444a18a84a1cf0a248735101835e2862873d0e705813dae36187570bf6258229ac12300360a2429a837506e20b0470583150bca1b5c363893b21ce1efc16083c102de006c14482930126023c21a81ab0ca611c42858f47055a3dac6f34f47856607841c58f3e9c1711c42724c3b9e8e134250bc1af142d14d60b7816d00360a24330865f0ca611c422e84e52c2e13741bb89590e26257c16086750782408c25a8e0b086a253c15680c10a6a379a5f2cc3b17ca08e466050fb89c2070c593478f8f061e2c3c78a788d331a6417450e7896a436e22e9022a1b320c47e050239f8220c43b64f339e66408a86bcb4519760e7c63b50c9a6c23b9a842c2d515061e0c1c6502fa05e191a4f1c24f03de1cdc11b8dcb049e093454481ef003e00844f14ff3976e2c3c1cb8bb896a33fcc215842523d92d3631187c28837106c5a6836506b22d42806c3a517d11dd62898f1e852b0a548068774932342144c850998dea4e32843d39917d5421606f80cf1f7b24cc9784775852a3ef22e3c7750856171a838d5cd23ca1d448f04fed8dda3fb2836cdb90e9e36da29fc1fb0a7d030e06183eea0b3597cb3a8a949bbf3d446ef4fdb95522a3c1d28ab88eeb1dd47ed50318082542a817d2ab07d9058e0f3816281e31814078502b85ee0c3485840c3a556030a6c1c5491b0528be2a58a2e94934be4524838ca0533f6c132911aa04f0ae4ad750258d861b4c2e6502188565a3a80fcbfd17ce2c5c5fd8547122d404e11985f08f8717743e1822e9c0707947018b42a02309fc1c8500d84fe17327eecfdd17ce2eec1b08c009e3f59fc78f4e5f9cbe580c031500b8c6e1d0a7e3c07b1f8d3fe653a82e89fc710b47f147bb84121eec9334ff182c24fccb7d82529fdb1e0c37586549dd73bac55b4fe5977e05c42878bc29fbb032c687836318f928ce0188a330b993f4e8908fb123753f262e0845b089e4fb27e3d5cb082653bc2ff834c9f8319ec7e04fc39f4a10948994fc182020aca7deccaf0b993ede06285fb0df93ed601d80849f5b06bc5154fa983c20aca501ca7505d91af6436870714051ade35e85a30d6d1fde3fb814894df29bc8294fa38a8a50e437988bf039622ac9a64f99a62e10e27c5c9d709b5140e9c192751062140c282860122693dd6378953c9ee304f41c84f6f94ea0baa7a6c1c309bd340e1cd83a71a05285e50b8855075137f66fe8cc29e7f386c7a68f3f0c223c7a7b5c195133a29aa65bd69107964e246c64c7598ea0e6465b4f1f9e3e33bc1cf8d3a9ea33d4468883a716c53d9e8d590ef05f244ea791c71309de3c8a7b1c2af069d3d7e6878f5b8c2234327acc39917b93d461d183a116fd289e82d8a2721b13d2e60183a5162d33ae675839d1a692be6a298af9192d3d1e71381989e7f386c7a686112cfd3cce0d7908898a7314cb744aaf92760acc13d86f5155d3cb612d91729e531e141594f238e8629a2790c25b22d53c6e78d905d0366402a78fd67f16dd3c6e0da81af21b53c663be82b29e2f3acc1174a858eb61d5c5424f11991a031276ec4e51dba13821d5c66107553c1e36884e49ceb0c24a4c4b298f162ca2714c5af265d29d609c8e28881f103c49c466f8cde1812533ca7514cd0f1e3da83c68f5739d43d54ed19da25952780c249129d3bee5dc968b17853bd63ac87351dc718d423e4ee1a6da477a76fd6450d4a1a6609e81390d320b9a580c17116022eec3088c92960318545804edd8a62134276cc24900393b569b185ed0e35374e3d88dd29da7580c2774a578ab65002319c6370c6629a232ec65d14ad3b462118427236d3ace0238eb29ceb185473a8d368f5739d45f847678f561d9a766c1d909252a161df8a849d9341c40d790ee9d8f0e0ca6b82ec9ccb09ec7324ec38df24e2a75ed5ed0a591bde02086f69d6700fc021900a9d471e0c3bc87149d3f3a7ca5f4a17835e285a74fd73b2ad53a5e1d28ce29d2708740a094a104fa00c2747c1db03713a268fc8421240d286650c8b9b0c2a2c8273ec4712c01289e0d78a269ceb184c3078bf29cdf23440f74e658492173272fc4e509c215542684e5b8c222d7a6dec6231b7929ee2c58a7a930f151c4c349df82be277a4e7c2f7139d06ae00d81aa8a0317fc280404f8d5e013a72bc5dd0f89059635281649ca70104abd452b8b8214aa713c73b1c4d2e0e3cf8b828f2b07dc927473d8e7a1e52403c6a5100d36ae3568daa83df08dc0f74e4f8c020312725c57f27c5382e76a95a487d718941f545ab8b56) (q (ReplayFast.packedGroup 6 0x3d6257812312560afc07a83710f7e0fc418c8369062a136426b85eb040e518ca2492cf02e6057407b8c1106e614447d38e61080e093446882a707150dce15f87bf003614ec29e8b550f061e1436f873881ef03d418c831509b2135c07b8f67227609947fd40f7a59e136426b80f708b214ea07bc20707e203d40b9815d28920afc18c82ef125604144b28b93093611b420a83730ea65b3c63a40f5925617ac36d84cb07e21364257859f057e17ac71486db0b923d0c73c820705760de472183bf02be03dc0b981e101ea29ec0f28c112266352c3098611069114464b28b93283e14446bd85251ae129ee8838965172629ecb67942494f7183c53d4f67a1de485c89d8f67025651f2899cc111af218446ba51079ece2c02495c6c9040e1b5c15d837902be24aa6bccd591af214446c64d758c26356a5c6cd7517193eae6a586110c26245c6874d758a26143c7d54b8d9aea563c2a38b8c9aeb35542868d74a1cf59045b74fab96ea151c6a34f019a6234cc3088bee9db315242a58c149cfb018caef84d096572cacb19414ba7e6052a4fed0e713f9393e17b830d2121362e2b884e4814b02940814d678af615fc2c08d66976f023c4d04a498ef63eaa4ccd1331909042e0fc943d0215203e1c58ecb101d254e12796b311a2393a39cc0c50c0a1ce216cca5117690ac61588a628123024432c8d8a81230a44144801b01221964192817706362914049808f05b20b04104926702ea51743bc815b14910b6600e931307e20b6423884dd0282059426842d98cbe194c4cc82d91db1024614982890036198432f8091176e08241f881772c2e05d4049846712a52ede048865f0ca6006c3db89590e3902461448bb71cfa1984048848102312ede329866105260a2400d871b08e20fc44af84dd25aa4c4c276845d13ae0e3408c475f976e2f241cc8bb88cbb1f6c00680888ca319443af865c8f1f1e3cafc46c584361b12763c0b11d8d19e633c8f00a02301cc88340ff8b1603fa6e9c73f202114de1dd8dd2816702cc29b49c784c2271a504c57b141125f61eb897c94a3087c528484385fa210a725c3b71c95391672295ca9b075aa4a5940c986a203225c9cd83172e2e7c2a28b9293330b6437a834d1276266229ac1b50366402216ec2dd0a69362e1f8802a941f00fc5074d839b06152c2a38d8a9ee30ba47b882e6a27f038c02a434b82c60d2a09ec2e905ce04f497151399b1a5a2c69b4e3f9c7e0bfc1818301211d38fe71f9127061a420289bc093226b023c018478f8ef61e3a899c1fb157d292652482eca26307ecaf24a7d94fa0e42894c36506ba2b3a88bca7505c9443e236802a953f59ecb378adb072e2a7a2fdc5fb02e144360378946a2172c7c591850f16353e6e418876d1f35441e158824c9d7b5a0c75e4e439c860de2882c0192207545c2dd9520a1fb175c2ea85d32261399e73381b11bfd439e1de82e49f9f10847e74ff98ffe05227ddc2e50d5a0e42681c50f19492146428890096bf340c5cf839d16bd360e6c18d909f0307dc2cc4f47984a30742a58b229e17103c53c41a1835e0682137c37d04dd333601d80451efd33066608ccd072e2d4a4b0c0cf01be3c2a362c7570eb61b144b04f0b83fe2682639cc7318fa0e5c59d4255a70649d412a4e97872a2c4a721c6f5004938160e184e081234b34a02402b851200ac04882910526117400d805504163ea25c4c33b067a0e1c03380c096a351445a8965b16fd2d461d3839b19f125de4bb8b891d2e0dec1cf8976926f34346b086a7874a2dea2fdd6291c85123eb4790de8693358c1d38b7c84af099412d8fba83d70de41059336824b096c7c04119926e095c1e98e048123123c146848f06ea123c353841d1e8e11c41498291051200ac33082b70232006c092809103d62e0c106d2cf071507ae2fd8e1a824b0dbc2474119ab5e08dc6e58119024a041400d8a7f14be575404f926d1e1616ec22e94c70fbe1f9c3f2925b10e220543bf88c916a21b441b78ff9012207ac10682f306924662353c48f051a1a9a7cdd5af049a5acc03984928d4f1a9c24784711e8e04941ba866115f24fa46ef4f4788ba006c14484b505822b2c7e0876d04924e0caf4801c9e170dbc12746a789561a9a49bc3d3126e095a353c48f051a1a9a5c1c1c309b91a9e353848f00560a2416086751371279e98e824c8d4f00ac00d865f0ca6125421c88311e164c5a34fc36f1061123e247812505261174015801b05120a4402a8fa8891f1a7c1b886a7091e439a353c3690d3f11c432f86612c2d18be33388f6891f12ac247407980f210e22fdcfa713ce268a27ec23915b103fe5c1879b0f4a364a07dc0fb01fd123e238848f0f0a18bc1e783bb0cc213941b88a8c891f18bc015843908e20eec1e782b5091e1e2c00d85fb09b613f4353836b1f6d17ee1dd85fb091e1a7c00e448f8b12123c062462f88e20b0433087bf005610e400d8289052613942f28f9b280a24ec18a81c121fa18bc2e686031e8d43f616083c1005610e400d85fb00393e6e16083c10d3e1b1c3528f9b09dd3ece1ca8b568cdb19b48ef4fab8efa18127d4c95302e53e6e16082af004b00941bc4ed387760ad4769496183de25827b5c09d084e08f27b1c61117753d563c785069e5343f41308f9a9cdf0c2418590de9c17096c7d94dab8bee544a1c3c0c1070e) (ReplayFast.packedGroup 6 0x1e84289808303591dfe57a8aed0a1e2bc22dbd3f112e5058e0b18b2906990c761a889ba856f06cc0a4422780ba271a005d08d2232002c8ac825b211a4464113881510de0adc3bf91a0856f0adc2379042856f27ac8da908d2232177411388112552203492e845908d646a48d980a124be3a6c2a493ce844f423488c82b7208600fc5938226856f423488c846f0b6e4682067c06f2325002e535908d2232033c7ec8265229a0a9c8ba8299056e1184406925b107646a44ae800b236a024418e92291775002e0678fd9229a0a9c8ba8299211a4464230880d24b620ec8d4895d04ca175c31282730016530a535d08d2232033c7ec82650bae4534153917505320ae4230910f101a46d492d8625107609cc8d4800b2986257621584592341033e06789eb23690c1638d8b00819f453415a806f054e45d415682990436423488c8edb1a064654131830525264304821831d2452203c7f980cf03fe257453550c1a11a446401f9154860b423488c80492086430418292b29a07453415a82b700de0a9c8ba82ad0532086c84691191db605b40b791af0182340c949910d009246848218427285e4a3ca964d03a11a4464860804322ea189420e809312ba45548218323101e43bc08c8d032341455620e908d2232175ca96882d10de0fb421b91a08b43175c1328461084a16828a6d08d2232175c8608043229a2c9c117514dab5e468c8469119228e3f6406690c1102a21bcad791a300de2b448d0914b886e251a8a4c5d70b4256fa8a3c5d7228b0994a625143884a539a89cc3ed22673fec43542e380964a4a118c219046608c413c82e31cc94236148908ca20f020c5925101885228aa877c9250ea611cc8d9508da36a174484691a1050a0a3c8ba904300823fec43592d0a11b174414782852182410c8ba803d035e3e843a9846b2365421e12683692e0127ae148911921820a4c8218b27035e27ac23691a093d727ac73a4ffb813e48fc3f08ffaa057027c46c88df11ba496c3f28ffba552523c063839f0f893f967f283a7074a2ee27f2cb0f07462c527e1c0450082405a47ac8f513793eee815963721a13ee69b092bc9f6703340484c31850e30c2512c287144924563bd89149d1f078c7474ceb850a33aa7d5c6f725453ea624b956a9d3700fc74d95549f43524c9de87c49f3f50dc25a4b89ad8e5b0a34ccb890d313a062d985af1d013d9e0918f5f809607c277dc1c328824ff276cc3750da22122765c5d314c31a440948a609d93143c74c4ec79d8e1e94ad64ec798361e7c60e4ec38c4a09d26e1d1bd1f62448a58dc74f20c10ffe02083ff257d1bde75986f6907f46ec4c191208c871df46e145ad8bb220f441f817b255216b447e86430c0e1ad24b7c96f163e307c60684c91db125be4b7854b0a8e304c2648c1892df2c6c59284c9145d15562aa84c912de16743c195d89d27146453c84d085fb0bf4ace40978032008404b4e5f80d6040a3c7c4110f1d389e1a0824e80571a2401542b1856203026fec659221d2f368438bcc9af706bc7294d758c26364a0a7c541029e4ec2261c89709853556a118ec89a0711ec23c876a997b2df468783a51ac532363be87850ec931ce0ad817496ab0d1c7619396948317c45a047138bba4de4af746338bd61c4c3198a4094fb377c9778c73113322641d08fb28ec335543088d528ca30ca45e543898ec21942033c0b100ce18dc1c44a7b8ed218dc39b8dee94db02849e74a4d94322c5c5be861116f527867c9826521191116009888b08891dce00d8a7c81b33c4c3b940cd8246033406c8cbd019924ae1b5938d0ef6499a468c5d50ba2174c901459b8b36437244cd65116c50e0e1c191168a7b208429e4739861251aa36fc78127a9166e18692028967176432592ab24f9033608f80cc895f340c0b844ab8ab6114423e40cd824603340bb40f597fa03d46ad44a59b960ef46fe449b86123192066c1230199101e2168f9e840f278425940f7a7060acc7e09638819b12ac15d849b095e081c0b9815b271e518ca248351019a0afc15b840706ea0c6427284a50a8603da203c4af040e05cc967815f050a0afc066802b02b6512436f83790716226408c40f78b36101c07b8fb88937081c0b99449093653ba2dfc5bf1995101e2038ccb0b3729fc8808a6c894b139415f84a50aaa166c39c48998d92323452647399cbe138236fc17302be14ac0c944af840e05cc0af92cf28c6033402a84ab095e1ce41ba83710036268436f82b7075609f45448e1b12ee592478f888f8a2625b239cc207019a015415f802b0576006c4d086df04fa02d453881188dbf26840b9815d02b64e3ca248fa9133a116c57e40cd8246033406c8cbd019917267f28efa880f101cb4585248b7f1724b4585be8b932eb46068bd3111e301a29ece270b9914963d58f5e880f03d46ba913881eb18543088d58819b048c103817302b6006c0ae80cd0576149407a846d01aa101c08c801b02e609f41fb89328a4b048c103817302b6006c0ae80cd0a4a0a14203422b8bb208aa292c46d01ea0c8c9c7820702e6056c00d815d019a4b3c3fd829707ee11ac74984de8a23245c68844cb9f76064a203c3f711310dce7e1842d08463e820dbc0c114ea3b1a07bcfab226503d607a812302ed03d60db8123040e03d435f86d106de064c1bb892b07ee006c4d08ecb0231)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437cb478fb104ca098c12d8f9521a2427c009945b06722c9a009c06921be12c41f5801321f2176c247901707da219c92d8086896343cc034842721bd123e223908f21e601a486f8427091e4344131968e891f01a486f90f3084e111c847801321f212c47ca8049091e096c84f806f050e4a4c8578625088e423c12d909f002643e403490df21e6109c1f585db086a43941f68fb1205e21b41778b270c22229c96e86b921d9123e223908f00d2123a258c447211e43cc03484b121bd111e03490df21e6148c7ca8429002643e42ed8285215e0a3c2d5901687d701a486f80470076423c2918f948793122cad0401385220334009431d836a283a164c42b13b1004e009910f012238fc1928013060901a6034846f202d01a6034845921d501a60348f950a46423c23690f9059257bc406925d0bae111a164c0691f2a10dc09182c885630284af782b114010b260348f950a46423c12d910d213d0ac63118e9b0a921c4a09bc5d71116497440b88e327b2184c95a406988de405c03490f9063a0b24868851b0bae0a2423090af101a027c92d8137228a439209bd5af25320a64137800a80d311bc80b89bb006a01a48478285026e42bca48882d0fca1164875846b1cfe43da034c5d104ca1184406925d0979004e15890af0d1243e40348f950026437c33f842b07d5004e00990af05630a1484780691f2a19fc28d85a12e5a4392009c0691f2a19fc0099017051e423c28d85a1204e4392009c68921f2174415880691f2a19fc01a845921d6004c815902722864392158c68921f201a47ca867f04ca099c13085d1211e434484f828f050a409c80b90af21ca10941e490df0c56267ca4740698cb2148c847806900de427c03890e5056219fc87c84f904b6175c6da88e111ba205c9549555256a405c23290ea80d3167c87282b1086e167c8728069056119c602495b48b3f10d415f859f128e437a2cfc59f0a46260c847459f8a46423c12d9027213d127e02481f08563148c84790df0bae19fc21082b10b3e5962158c523211e0fe415f826304b6434484f806f0ce2294c158809702da142471d869c8563148c84790df084250bc43592a904b6427c037826321a219fc02385d7057e006c04882b921f240bc95a824d21d6057c0b78093093e0ac234ec68b1e2118ae1be8136856338ec30f86251a9a0ac4857461d80de4a4a30dc04d2525167e46f886f285d148e14890f90ba20a1414790af202e167c29185ab21be11ac06a95fd29c243da2d5cfc32271167e1479017050a42bc14890f90ba210dc21a90df21e643947e191332a19148e025929300e2439427cc42321e50f26142828f215e3f0c312902e85930a44847424388b61db2043c2a7053254b48574013a13e09842fb86230142004ca01881f103a1f9444492a908d6031c9e783c90c95004e27c909f0b3e004c23590f68027028427c909f04c201742fb8e3d1c72021c00988eb2b01004e05093cf0a46188ca7b952507b2084c3e987e70026090c063815301e6152440287cf05921f422cfc26100ba52f4445451ba13e089c27cc42d21e513de1309020897b116487584478c46028474d8713088e11ac1e4c54921ed03de94b8a512b9501d69c18fc100ea03da1bfc6250ea62492188c36506b23382165c7b30e3109ce5949396842b1074b4741c7819a0b020d3c1230121060e142828f206904de963859f0626002a042c2150c56028c2c083b50e520b2c1e48085026e09cc416882b10f623b4a3686e5119e23dc3a487050d6d04de09b861d06fd04de42587d524a64914a3693e72a3a0dfa042c2150792060c1658729076a109402f85811142071c92d9253107651b40aa86e509f204dc0e981a70fee069c4b3808504c23b9c56c81f910661c2c4698749075e214435b41c78fbe1f5442c87ed042a0f24212805f0622071c0aa808528da043c43b8e7f110a061473b43118fea1f540c182cb084a017c09b831102910f260c18729076a109402f85a3014617d42c085ab025e12f434987d5109e2364a36887d105e20ec30e837f03a60c4456c83c9075e1e5c3cc861686ff20dc7734311876a160488c4215884a017c2d180a30bea08541eb85810f9a004c3e08815105a215446f887d0faa1fd423092cb107651b41da87290dca186c3f488450c3a2b64773883710720dfc1be851b29ce185c13387050f2e1e8c34e84f703a60c4487783ae86230e6c188451b87ae028c10a805f0f9a20b4965837d06fe20ec2d18ee7106e20cc44f801310fa51b4372872915b2205423087c10fea1f7c3ea88a9120a237c42a84250f3e1e943cc87a72a36099c860839b0622021428d84f9038e524c08743118d1e051c18850c18e520ed402f8581075e430427b911983a643be0f98084a1831b9435b88d28c3b0984a78461b884a17d42c0929511aa3b9c130861d0f3e186a846d73b072604625ebc0412af90536022814d17ae4a8a821c5db24b1258600d89609fb30334b9a41bd83fe4c24072818783fe006c9e49417226e4b3a053c1ff003606f40e092cf014e061c02491349db7006c0ff817502ee024c98489329c4f07fc48c4d9b83fe006c995930901be24ca6c7cd8f1b351a6605c810c858f0b1c34c4d0385e63ec2576c62525124a7a535d5691c7d27ae40c92e2938f2cacb6c497384a616ec501495d8f061dec0f78e26835b) (ReplayFast.packedGroup 6 0xc6414880d508d6000c15c8627020e04b406b8b6b15ca020c7b640d786a2035c7b6808306ea185458240d795362e64597808301ad04b658f83ef17dd041e14895fd063203540018351020e0dd4096891725e63d1a096cbf5162a2fcc2a585132c61041e14882bf2bfa0c6406a80030522001c189831905de0d441ba8107122e4bcc5c9973b0259041e0838f6d01060612313c291050a57f418c80030626189a335ccc3187a4324682462781aa189a314cfed0e29189e967838b12ed08661898499057a0c64235846f095a0864afe829101aa000c00382ef050a4b3c1c5812d825a3c7c4bb85132c9114f60d7853c84330c642f782190f665bb420985b91681185e34892ae8b4b00f4252453da0ee1d3c83c44b388fa1264ab544a5806e01147b944059bd60b021d4c47d092a55aa001c3710005061630a8ae8820f2c5430a8b6e80070ea42ad800306321384240829101aa05bc0b680cd04660da4025831304320a14083929303e230cc04b96ff030a1014136809d047a109c252440583321c64b7d853c830b025c61983c10ec606642624107850a000c18c84e1096e0ea42ad856709020a4406a854306ea0334025807d0626088410c83510952023c160880f020e24c42028f01090622fc45584b32d02061467844b39a562fb43088d2c890703fc2cb4405820e24c4385885d10c2208c46388591e9210142418ab12d022ae2241c611122e2c12202c7a726760fbc13482370c223f044e28d6c87df0e9460f4107880a041c5478b21164a2c7458f81f91f45041e20281072d0a2d72083c4050f4e041c43083ef118e2e5c99d8a9c880b2dac54a8b6d16d22dc43cb8fa287df218442c80f30c2206145c843c583ea4cb21d4c31909ca000e147846b06320a441f880d50902012c2198375000e0c4c1778351025a0ea41d681490fea1fe492987e100060f14833907b0846537a1e2c2ef000e05243fc87e106320a4406a848106ea00f4ac8826f0ea60a148c84003875a4a4c02b807d20f2482c00184230bea2d8c5be897f08090eb60d981af20f10ea61d481b3035e41dc83287070e9e108c6b143a982921fe43fe92a9120a04c41378751283a46c2137cb25173e18545bf412d9aaa05243fc87fd25522414096813120e648748d6803d0ea23b2a098c74f0bb21f2a096d21f24421d4c526867f0c91041e1e581f9153d02161f785a9096500362ef81290d2252b2003c28f000e02141488f93202a00d418990bf0632004c177800d050a42b41be810708d643d2083c751036a56443f183ac801b02141489015019a0a141488007010a29cc7c9831906260bbc00990dd006a22b400985d321ba42b404f90bf06fa38d4719886710e221a492d817b109e1f743e3826f1dfa1694314862705320034096813107520b0433f86171f6a1c143808106875342fc856837d10ce496c96590e910e2215c1e183a9036a116c87a40f39626396c5ae400785220a1400380850632004c18990bf0d22174c856804b0866438c2fa837d090611648744007810a0c64009831305de0a4487890bf21ba23443488707084e51fc95888fd008205ec80a8007051642b2042c31900260bbc3a780f3010a0f141f7c5d90d764c8c96843c5851e0c640098313200e273c8024085878a021418c8013050a273c852408588b202121e2c0850626116485940f38632004c3a785d906260bbc2d486910c96239c47686b70e0e42ea042c28f0632004c3a785d90626021407985a90d22192c80390b311d2010443783ee81e70a3c042831900261d3c2ec82ef0d762414480886f2552192c311900f25a24352042c31900261d3c2ec82ef010a1a440798623248503ce18c8013010a273c14290a6810b0a14189828f200e42dc18c80130bb21d3c311864b11c6496ca8083d905de0d4485083c52a5a0a6433580f310aa42443e895af1f0a42d401a85f5010a52da42ac37b06260a3c8038319002617643a7864b11c6496ca9688eb10ae18f4177885510f607043b590bd036a0ebc59283c304720da4660487b8d1e134c85c48558e9e17642fb92ec909f496c0bd884e90a30df41e2484f8d22378a219c07108664a4a19fc33f1511212e96b88328ec31d845fd484599a2080c67a42a58cce0a92415c5bb2be6094a32ec04d0c3916262e689390b121da22f0c0430bc251ac32e8814903f04a4348955e903b0c4c8ef45ab902a010c1878d94805300a42d54805803627aa158c5dd05611fde2ed92b48f5f082449543878f120e1a2abc7af0aad1f4e091914a879310d41e4411380e6044a3e8c06f210d1bde1f286f6831f063c70b479783fa0334898474983f624a238cc13f18751c4e17790fa8e17220465b46e580362aba33bc4591f910b7610f82dc869719dc1a546b98bb640ba14ac01b05291a761de8da68c571d5c77a45ab803e26722d0c2bd1da50e1e356838683b3087473240e1831a157c00d93a508961e240c880e103fe006c06880c081c3076407080fa8ac7158c07281be8aaf1cd42ab459f807e1f0a2a4c3b70f2e1b8c3bb453588464522291cfe517ea2f241d08b248a3714d482781af219913e67e393f2897b1b3438d44b189621e843d18d0a8963356c3d48d0e891f51cc2c84137826e5492223d2d51e7a18ea1f5c03d07da21c43ff806907fd021e01e8e8d035e01a60078146802712c4223908f00d2)) (q (ReplayFast.packedGroup 6 0x97c5e542199b960efc7528e091d4e0ca40d7825f162107b604e8dcb077a0f04a6886310172010414b94bf019a53b411e867f084e0fb451e886b1cda396495487f6830b06146df86310f021e243b28dcb077a0efc1e0828f050a37446fa8df91b9e1d3c1be8be4830b02741e083bd030a52fc142804103da086406694ed26ce19fc1778c652505086604e8041115e372c2fb823d1dde4b820f6cdcb1cda096c4c14185817202742ea87810f121d946e583bd07760a5c0c281ed04323bb412f82748433000c9b341ed809601041e083bb03da3ae43a780cd058219fc32488e910de0fb420e842103e23aba0f6c1230c4a372c2fb804107aa084c1de83bf07820eec160867f0c8e2bb435c88e30d1a1074210925b012e07c4115418581720a5c04e804104320a2c0c28da520da18947b58924830b01046e582370f2607b41dd81850cfe1012145c0b90f021e243b28dcb077a0eec6db826104eb3a3c70d42199b96041410c805d04c230da115c2ed29223b1210cc0411b4a36dc83685db277d085e3ac875d03dd083647d90928393052c336419f8f620f3415389e2828b000c963410987e212d201bc0370211003602e812d0e0e0032098c131028a0a3c9dc4145800605148cf91df034213820a2c1c9050a46141be8131033643740949247013e00f40a287f524b605ec7868274826343741429185000604c40e4819f233e0df459b81af248d067e09881c921ba000c0d0920311a2067a0d0c0030341072686e800305ea166c8cf81a1993a0064ab44131850a000c09892030bd2519c64e92cd003206841b786db259e4b8a0d0c807041904c61bd90dd0006174c1868131233e067e0cf81a10e0e47ea0d0c17103920dbc543419fa1ba00f4923413185fa05ec47e81a0825b10b44b3400da5d20032061d347028d00463a785d90d220df431282fd109e20f447188fd247e191435a8ec30c0e0044421400d84c21aa2003c03d035e2982001c2ef000e030c20e812d01ae175400181312669000e061841d0522035c2ea8007266a21b447688710ffe219c0bd812d00060c4c177800d1fae067c0d9853d08e646c20cfc41d266a21b447688710ffe219c0bd800d0455035e06183f101ae0c6495640d7851e067c0968003000e0c4c17785d3043206bc3a780d708d63db481f8037103d035e09682190e9e001c0d785d306260bbc78d903d042e1a4422d905707b2188c06b85ad0bee17d434d902d20aa0c9c4184219825a0c4c00382910a7a04a400182ef035e3dec48e9072833f030c1f8800700061694148831911a204b418982ef033e40f4145905e833f001c00185a5025a0a4418982ef033e467c0948705120e0686a0e91fa833f001c096814d05220c6446880030b4a1d3c18982ef033e116c10c9198833f1d448ce414d8c46028494593bd1d1904b6148800706260c6400584a5006e185c147812d240641840d783ee825b0a4418c861711a2001c189800b02520bbc09681b3029904b61478007094a00dc189831900160a440cf907924460eb4096419f85de0c6400382910626002c094861711a20a3c061841d266a219c92d845b034241ec83580a3033d068620e81a08c2f0fc406144a58632000c1488fff0626002c003828f1efa00f40d794e3050a3f2a145c74f14c108ae88091ac81470df40518ec2830b10ac1308ef681af085c3e740c38006001c06b81850186129411581af01ae06140618291063223441898617240246748ff905d0e9e0a2a30bc00701ae030c148831911a20c4c177847308b6418482f903d20ae2c6c10b869107b2188c2d6869b064e1f3c2fb85f5205a1f2c82a44a5807a00dc25284731fcd08ae18c8313000e0a4400180d7030a030c11582ef0e3247fc7f4919f08e6116c10b812920be47cc1ec80a1290a185c02e805f064e45ac8f587cb9f3601ea38cc3190626001c148800301ae0614061822b11a21c648ce874f0ea20a2e22f91f110a20a2c8c14751a0ba538c14291828e33116c23983190626001c148800301ae0614061822b0e3240f48cc80a10c4639ac063471986320c4c00382910006035c0c280c304560bbc468874f043108ae005920124063fac239803707de4182096d4e30259030e1778319000e0a44001818501860c4c005812901ae08ac38c800706260c640058129008a0bbc4fd4719808a3ffc6cb95308e0b1ffc0a2422b8456488c0d7847320f508ae468828f075a116c0d7906b1efa54c4433886b24b64aa4a81819f850a40e2061c185000e0bbc115847308be067c14883190ed6001c93e886d11da0114001831305de46c48d38fd508561d3c31186b70186189e3088c028457001c93e88710ffe0bbc0a4800724fa21b447688710ffe219c0bd829106260bbc115800d0a7b06bc820422b85de001c93e813190d64aa443688ed02610616148831901ae2344001800706260bbc2a18185051e16940e0822b25463fe4438422b8b4a150c3b588d105de14f4115919f0ea22982115c5a505de1d345308b7f207a3f34883822a8a7b002c830920307df538c14291868433286c53080371fd2273c1428fbe830b06cc00340d7800e11bc22c846b01ae06cc148800706260c6417781af075a14f48349077207e174c3118691248504b6142918e81af035c23795fd06ea2932083cc751805035e15e8219095a126415f846f2bfa) (q (ReplayFast.packedGroup 6 0x11264da97128883109c7a743d785220f5a204d27f1d05100e21386bd11590f5e1498057051211c422e846d1bfa0f5c2018ddb1312375a201c03f11fe3aac77c840311910f5e6e38e511c8e39a42ef809f2b09084e2108e8280af015c7b484411e76084c739846d1e2a10246fd875b07ad110602b845d1ed1102602b948088074a0422443d78bc65caa109d71700af084c02b8f3b08b2122c1eb84a72e5256ac6b343d78426015c79d848b07ae18f42c0857d0af634fc6a0855708b635143a98f6485c701c421a82e280af0f5c02b8e7308063c542ed972b2e09100e2be857b08de11ac6fd97191eca221c45c81b50a9d0f5e1eb8dbb085a3d721ebc41d0426015c7b38e7284273c9c10984231eb904de02081368427015c7398e8324a61d8475088670426097c77881451eba3c5414784408427015c7398e830ec23a842fc85d108060084109887d105e21d41eb857f12d20c9c14782851bf63aeca488625291e002c466837b0d1a0bb2201c4031b763a0c929886708111d862018dbb1d06494c433806f08131f4c78a84091eba1106a868dfa8813015cb8d44038b0215fc02f840310f2229c2bd85171eb904de2ed83ec80af04dc78a8057081210a47ae4409826e3c547ce813708123c5209bc13708de37ea09bc0570b021184406925d2a4a116479d40579b76048c6dd80571bf604dc78a843708d611647b28f3b0562096c220413780ae37ec01f85dd0b021d847b2845b1e7604dcb95476180ae37ec2ee8f5d0026109c10c475b884e3d72220d10d1d41015e02b846f1e29015e02b845f1e75102673a801280af012408e85810afa15fc31184411106497443a8867285e1074ada91931e4e015c03784090bf23a823a8c88d115612243b8852884eb212c48640df89da037c13a4719802a007c5db46df937a581c9534133808604ca0c4c1f915a503e600d80f904f21b7a0c3d3c90312061a382c42321a51c064b08b028d731ae491746df9266030235cc42708463f8a0dcd2cf03fe25840dc46b5aa7a0b02354c5dd26f248b234dc73319291a4620a8413004255a4a1d466da78218142c44651849250ea324c6451001191e13186468c8b098c322464784be4422322c25f203118ce801825b20010cfe358876a801b003419f4589801a1622318c00d147118be0068a028c5b00344b94619801a28ea30bc00d1d250b1e00682c6870700341c145f5801a18ca2f0c00d222d173e0068e7c836f00340db45ad801a254a11fc00d047d169e0068f0a8b4b00347db459b801a3c8a2c2c00d1edd15e60068a748ac700346f3453d801a29e220cc00d083114d60068a8c8a4b00345454519801a29a2277c00d151101de006807680c700340314001801a0002056c00d0159136e006862c899f00342d344c5801a133a252c00d0b0910ce006857887df003428c43eb801a13ba1ecc00d09890f060068eb0877b003492a413b801a04ea136c00d04d909160068244818b003406240c1801a03021ddc091052d0eb60068a808653112c3b641bfa80e1324b5c403780e2464a017c0f518062ffc1d683bb155607ec1e0802f17ba00dc1de92ba806f15142b18bfa805f0f0407a83bb155607ec1d68c0301fe0ca405c802f2872165c5fd85432ced00be60080f5117e4a544638725155607ec5ff857b006e06fc017839d0d022eeca2b86e10dc62fe45e78903046e0ad44868ba6837f150c2a281bf17f500de3928bff0e0200dc15a8ba687830eec55583ad17fe300c07a8a4d077f4ffc1de839f17b90ef64ca8993056a1d245d343bb85760eb65f38c03074a29341d680b927723d621d6cc0317ce0e9452681ff065224645ee432998060ca41cc8be6865303d4601839f149a2ffc15a8ba70ac61d842a292c105762aaa191c983218504f609e931085ef0bd417b8012863314943d58be686270b0c35881da85fb175c6d542f1801a07fc51b428b82be21ca0f7c5e504361a94b3e85cd0eae1d6c0f74275803638da11ec46b09bd08ae2e7812d21f906ae0ff81aa843306c41f541e98612010ca7d41e380063a0411a41db8646000c18f418587ea136a096c00326c5036e066972481af0bfc178830120fd00de1dc862e8057006c14380e3101d0036a3a802b07ca003406b92c6801b00ac6e5800d2a0e04b47248037009a135c219823d1cba036c72a4037805637fca608da1030a371426c8e671b96098402e803704790616237802a825b00ac237812d019a2304a76412d801a00ac26c81db03c606ec6e583bd07760a2436f825b1c3500360f4800d030a372c12d802b025a36e40668013086653b411e8f250cfe14d2096c461102a1f6c6e5825b1b960174009812d0479061600685d71b9617dc12d80cd26ce53b411e82ef0cfe1c1c30c400d801a39c40f481850056372c1df83c1086608f4a378e550e0e108c6f98c00801b39c46d08dcb04c237fc11e842d001907a601581e903b601340b941ed861e17820c2c02b086e518a04ec459092500ae0c281ed013a086401588af1c9a0bec11e421983da534404e86311b96010411e9539084e4f5a0f6c291030b518c0c2809d03da54646d181db03c60a3c0dc82850baa08ac02082191b960ef41dd82751c1a3b5c75f81af04be3e843a28e1a84eb0df413a8eed2d62384213acdcb077a0efc12f86508457372c1de83bf1ba2373c6ea832906fa) (ReplayFast.packedGroup 6 0x1106002945688630014a044429800a200a0e9c00503a5102600287f087bb00143f943d7800a1dda109c00511f1081600288f6837f001446a41bbac5e342a08fc07704a504760af82f0816b21243b3405784ca3e1a01dc2c7164d001601d8409000a015c1648e62807700146d980b5000a00ec78e40b5823a02d202bc005016a11bc7824005800a015c022857f0af6109c1ee851680af00ec05a805708de3bca02bc1bf016a015c6d4811d823a19c2042c2092891015e0df842d07ae15fc2bd9715110d001605a81bb016a047c02b84a700ae00ec70e9729000a12542f1405780ae367421482050afa15fc2bd8d49010a3542102c0571b3a10a42c0857f040a015c6ce8429000a16042be84970eb50216264800480af00ec70e8671016900162be857f0af6389421380570a2e001426188a280af15fc2bd85170afa15fc45188a7112e21b426085a307d900ee02b8431007606fc1fc86b91d06494c43383e880af10c4220841f0426494c4338879114e021402b857f0af650bc28a8e010e1a368c70944419c5602160428431837e3c1421185f91d05102614780b487af02d423a845f1e1e5c6477c41bf88de02d20ddc46f1c3102d6221845b07ae02d471584270376153421885810afa11520ddc3d7016a38ac2a68443086216042bf8427081238740df848b1a7902d62188449037e10c422481bb092e15341eb80b50b0215fc5c084411a79112621884970a9a112422183d7016a16042be8fa91a7e153c220c1b10881153e1eb80b525a221b445c857d0af6153c7298eb48a9b129c21844498886117405a83d7008215f42bd8f611eae1544a7a814c88130f5c2ea80b50082108420483ec8887112422183d7016a15f42bd8f351c4206c42a788b910da2852224c3d7016a175422444438ace10c62be857b086215346a885811ad61264221454d8afa15ec2188581092a35aa218c55b086112760668a9a8863127433f843107ae02d42c0857d0afe15ec24c8b850cb215442a692d12062219c2d48897098238940d88f408a9b127424c85e2893b033424e854d086215ec2aa8b79172a184c58f454d886210742a680910aa115562aa80b4893b0f5c31e83e5093a11f22aac1af036a38ba2a8c55101691276225849c8aa338d40d88f60893b0f5c1f285e309b910c62e285730862126424a83d707ca15f42bd847d08963544221cd810c263052208c0cd096906fe2aa877b037d0f5e05a841100ae136422c846d09ae110c1eb849c888715f42bd8f351c425c4479543d7ae26221c44e88b907ae110cb868f4087af0f5c717449d9c6a3ce42218f608823127405a84111e1e3c2422e8ef9088638620dfc779037d104624e8f09016a15f42bd84111172153c0d88e188823104420e80b50b02204c44395251df2154472895ef04b63a147828b4b08463bca2a8c8e70ba2127478487530f8a1af224ec49d08e23c3a24ec0b508b63be470c85812a4a222c3f380a11d1910c62c0857d0af60e4c6b54411882210c424e8e19094e16042be857b092a35ac78284c92e3a3bfa24ec431094e177a102c4971a7906ee2ac818d040a06ea218c4111c3202d4218849d1e1206c42a6449d8ace15f42bd855b1aa110c62be857b086215ac2af8d50886316042be8431040a06ec0c68455892e34fa218c57d0af659dc6a8441180ae16042be857f0af617ac2a885d90a86116424e84311aa235046a48a550d46063422a86730376104476644318a8648cc02b8431145a177e24a8d66893b154491985810afa15fc10281bb031a177c218849d26ae51146b245df80ae15f42bf8d4709ae3cbc3eb45d980ae13642a8819b016a38bc01e84591e6a5c4c2abd2631c81154605a845908d615442ab454d8b0215ec2a684a7092a2e122abc46b08b211b47178e351c425c4c44388b907ad154602b84d707e215340d88f411e6a4944b86454d8b0215ec5b9849716f1100e2e8950087af15f42bd81b50ea6154205acdc11bda02d46ed857f0af60f5caac886487af02d42138dda829b109c1f440b580ae135c6f2970d113622dc26c8df10afa15ec0d9854e810b10842048ad080af02140a683d71bee02d402b84031bca134c6f888b508b23782201c0570afa02140a68dc124e2226c442808507ae05346fb80b508b25c646f0414d88de02d605a84e4807700ec0228d9c816b02141eb805708e6116c6fb8ddb1bc25c6492e886724fa3702042c0b500ae100c2ec8449010a053422d8e20829b01042ec92a310da22e42a68e2e810b015c20180b50e9e0c3404240b58806015c0a680b508b211ac79a874d0a9a22ec48285571e621c1c18686b68aaf053405a84591c4102d60a6805708063be42ef814d1df2100c1eb80570b0215fc3b08f090e9a153445c88e729f23aac05a8fa90aae112c2648d68816b02d422585e2816b02d431c83d70afa15fc2bd933f1ae2361498793f08ec3053422d8ef88bbf3bfc9f0845b1e11053602b84030bbe053470c45df88d61604a928887117215340a68e2e888702842c0857d2e16177a201c3d708063c3c22c8f3901420f5c2018f0f00ae16042be8443110e227445c97211e8a38d42ef84d31ec1100e1eb84028eb7132469f440380823d5c20180568bf321e445385f88d7b0a1475545f98afe15ec28b45e38992359a297c52f0189100e2bf857b0805177e2be857b2e1d)))) (q (q (ReplayFast.packedGroup 6 0x37321bfc9bb1fbe048c1d482971f660dfa1d4c9bb1fbe015c147904d237601042ea89bb1fbe0a44171828523ba3b4489c917a86ff11b41bf829122425b4c41f437fa37626ec7ef96ff2242126c02943299fa60c8e184805286170ca425a42c988b210e2158c047199909be02280432b4d09461059448842f0584653420d95ee2b741d28a9680770bbc01d8e3e834b0f3c3df419d86120c2c009412b80860c24a6e40ff81fe1662030ceeb2252018207bcc110b7d030e3f287fd0362030a048c92f0025019613d82c080c32adc574835915a9015e029846d00c2015c23790512036174422c828508d65a84963904f0a360bbc3a981491426192a02bc46b08de015c029822100c210dc091910d08da19248288a35209e412c82684592092019440695be80cb147c07b405780a6018426b8057061e0194472881311da11bc827874d14de1ada032c46d08de4142030c06109a610dc03084d7017211b438d80d50a360704838826e80c3014c01e80b9086e048c88680910986136422c820d042e247c50681b1033a069410885dd07b604ac77491611712473c2fb95bf0c4602844068e8b0f82202c341868100c2019434b86930891085e22c843709b2048c8868216845359142bf4217807a085c88f9123223a04ac11442178bba085c74d8b890612279210bd1cb22ba04ac12d8738841b116426c8053007a02e414294670a360bbc0a487f90fc23904a4991788123014c236803d017211ac22c809081ef4974503957309ce13a423f9545208d024682891d123b2478409581b10451015e23591e300a606cc4dd8fe108da41c48f28437024644342e8846f20a600f47d0917d08b20a148e991272d8a0ac2029c05300ae11ac861405780ae433c048837e80af014c02b84732011015e07b89bb1f0e015c84080410bb6014ca17968f1f62340c435820d05de38fc8588ffb02461a9485182a72716516c2d78601042e1b6c34a86b480af010419185d280a70b248618053219e176c12890090082015a029c29100a50b260298291219e174412890090bbe3e1c01a805784a2402486680530a361d4c7d082852145014e02b90c32102014c1648f8680a70ea486280572186014c84083e90122094402b847c87d32d2c10689828753420402b90c3219a0ea433f8689219e1084a17886b255227ca1d4c05721860ea420f90ca8753015c86189bb1f0e048c840809113060834867805304a2433428d81c1052e1d4c5bf82a715320b0202bc25120124204866846d219e015c1588459218d015e2ef805680a7014c1bfc9bb1f0d014e20e82512012014c8668091086e430c1f4887110da1f9c45c837f2b22428a1bfc251219e433428d87530aa614741d44251a19a11bc86182510526433c20e828f050e4204851804706fd09461498250864710ac2108f8705c64312128c46f2186432c86784270646118c308968f04a1118e86584270bb60f9c43592a9253e1762191c46f2186433c86585db084e0f9c43487c710e2205c147908112b6424c23080cf1f0d09461479080834f0abcb5d4091834e0a4404890c3009a118c30e820c81230a4c80482892146027c1489081007e175c04883ff07d23ec428d88670736119c92d92cb218d02461f28291084243141918091041903de21390ca81230944b9688312b5e180c73080cd0122409c15a80750f0e1984329865f08ee03dcb8487be88ef57d4605432385220c8c8404463852242042eb847b2012118c86384770a363a6a2efd0cf08d6433422c90c7009a10dc05c812301b61f4c886801b218a01b42ef82b121024b1c84d81c1075636bc21190ca8bbf424c86680b9219e174410685ef050a4b1c0b181c10a361b2c851875316a61f147d0823911c6496c92b45d9850e428a2e9c291051e0a1486790092146176c89c45c58f521e6c71845bd8eb21d7406245a98a1e5b9a2d1c7a301da06222c0c4a10b7a0c7a250c1d5094115fe12d914e8aeb08240af8e8683db174c13281ec8487090c25a454d8da20dd438d4447888e1bc41b7953c888f0a3c143845f08de0a4c3d984470be218a2223c2bd050e1a1c07284a908be11bc2a682930d9215d42bf82bf012e253c3d9801b088e27f408c882112bd111e1ba84470d8115fe36486b90afb1b446ef45758d9211bc15e80e50952117c2a680cf0aea0dd42bdc6b91bbd15d614987b30af60ae42ba457b8d9a54f41438fec8aeb1c5c424856b8de236c22afc7a3031115663d0848e8aab47bc41d91808aa313140ed454d8aa21b4424c84a900f61b242a68037051e25b407282bd0a4515362a6855189521264271454d8a9a12a436486d1057a03946ef454d8952126403d847308de0afc00d84e50d9215341ba83770e22127c2a88415127e005464e84070a92148a2a8c07b13f24b4c0e1893f259e0a1c1c581188a9f1a1c062454daa7a444c0bb4549884e10b47054407884e101a28bc06b0925145689e898323f5130e11e84e0807300e4b49422984521f7c72044c1891a397a245c44f143911d631191ee88ab3fcc22a8b1507362f6a22ac3a11d2d087e01382df050500662ba80190381047691c96e6803330c446b86a5043e115417582e70032008408e44558d4a0c5422a42cd85320b3449d445583fe4f0497e88d727d24bfc219862f00922504037834c800b00142a44449800a4b0a221c0051911) (ReplayFast.packedGroup 6 0x80c6078bd51d220c4c9f343ef8456053461183a517e10bee13b9084825b04b41468bf0825b04b4115c481164107d6072857306a2270a096c14d025907267d98206829b12041d58bc516420e845f885710cc232fc1cd8be0828f051c63c8b20828f56f45f88569025b0e94611412983ea151ca5a411b9a1e0e945be40c98cca1e949fc40918bc6516a038c2b5083e0a341048285051e0ad415d8091079e0dac038812d002616cc0a2822b0006046c06490751af6463208dc013230e418401e811b1ff61fe208dc013007a06bc0a4814705ee049c174800a8193004c03884271f860534433887110d6494c3ff87e72552021c81990390c4a410c83c80c905c6419a064c5b30b5e1f24abc8a0509ce11fc83786fd2c5a14bc1f740918412499c3bd938d01921de4142804b046a16cc7b8800b258e2344019841d051a004c08d812902e24c3404840c9850a082463992670ef64e343bc858100660c7c21b852a812347f438691c080e3072403891410026010c90180c92442024412d814d22e621c406788171ae641ea0e4c0c900e24504048804d252601bc79640c9a44203240e4842301b648320e4c0c90122004c0e4907b08d6488c0d895fd162d072623780c980e2450490182fb244101c6048804b252601c490682cf22e6488421180c9025a0514115828f050a17a483d9191002606bc04f83fe8193032438d91e504be154a048c463039202448a0841d0baa4794009828f20f60c047d641c980260f940489141000608ac360800b050a0a3c20e907b035e253421a81c924351b061f2822b0026107409482f7261902460488463886e480a048c6e723ca006c20e809100161b0423191728dcf0d44064871b04c6154a360c41d14451af62b8864f278100060cc800083c7000c0f1801522091ade1338261066d1ad68ef8c668d4702e49e144339812403458c427984f210cc1dd46979aea358a31ed6650c791a4e25a867188de10e2337cf8f04ca422227ac4f503b5196600d8718831b063410b465786125ad2325c611197518f6643839918ed173e0fe81fb15d10326a1380c9015506b60fd81ac8b7f16cc2df44c18e7e288208bc1170981077e0018e9c801b077c00644678dda1c7208dc11b1f7500a600b8028808f1bdc2334039808e00e2091c1232b690e0e0f0838281b31ec406c43ef87de173a31cc3e51f5518a62c58b8c8c3b0f0c38545f983f63e8a2fac647138108c6001823085fb096c17e45e382be2d5210ec21d0be9177e6a58d788b83006c4074407880e29921c1c1d507050d1e16a834684a7014c131825f20f9086e10d85bb04a616fe2e086a5176915fe15c945a82130b043b681088aa715fc60e95bd0afe30742b4857f183a31e42a9457f890216fc6128b230afe0e7c5f1457f890216fc6128b230afe177c5d884810b1616fc7a389ab13520aec55b8517057a30822efc5bf09020ad42a945bf8bbe2fcc24085bf1645177e0668ab70bc61cdc2ef8c21135626a415a8bb10dce4cec2a196668bef4d449c945e397c6120459183ab073605c22efc48116460af45f985df072e2f8a2efc6570e6e15c46ee45d9852a174e19481788b7f0e841d581708aff0e945f9455396462fcc1d28c248033504400c8c268a7f0b34b4f451f94ee5bf228bc6e72675134e08c849f84ee0a5a24dc6ed0cdd11ee17f8a6688ef00cc160409d8036027425a44679d66407401e908288c70ce4231434b96520d2a231c08f02de09341568631065218b2167c0cd2dfd00ce3dd8829051a2e7410484a1077a4fd401982cf182218543098d4b1b190fa6038851681f703ec066817709420f6207dc04b02ed00ce0bb80cd04120a343dd82b501560b3c54c84a10aea0f642778033009a012402596cd1432041c1d38f3327b2282c513409d81f60272167c1770412499cb72828d0f760fa463982ef0ef220a454c83c3019a0ad42318c11094215d41ec84ef009a01240258d8f0c92172c5228fb105da0dec1c882891e6e3eac50b886900a60b3c83e4463856a03340558a4d005e03d40fb84631ac62bd4233854b0a7d118e308846288cf2bd46af93ad189d118e6b08bff16f60e7c1ae884487d30a3454c834904121eec414828d1532033423196e507d1118e5a88ac113b6277464b8b3b1922324c9ff8749056a30aa1f4c3e9074e29321f4cc031aba0d8c50f80aa86930d240b843db82ee006c2768049146105460c8815083db10b40f643a9841215d45ce8ede86ff006ca2a82f085070ad414183ba8653023c0498818860725749f842eb8f2e24c45b542478e925b9a118c2470461046e1818301002502d636480b4815702ac08d82eb08f2476a175c0ab052647741d491210ea60bac021805285d70ea489080ab050e45ec14991dd1cae23ac40b85dd064608ba08dc3a922420ca44dd8fdf0156046c20e849f1da102ae4dd8fdf02460dfc14483a9224247742ee904d13763f7c055804d08ce3b44029972d1ae65b4c1ed40ab875244841bf8289209a02acb6983e88157118c15c867f06fe0a248ee821d07524484826803f13763f7c055806f2716516c2dc85bb176a087c4a5898505d647341778b4c88cf0ea489089bb1fbe0134194446386fe0a2482683a9224226ec7ef83e92da60a9c160841f8aea516a1f4c3a9224247742ee803f27b20f6e40a87e500a60c240d78e8d001e)) (q (ReplayFast.packedGroup 6 0x27144a2886100fa224c93b8541165904a60b080ed03f20f0c12e83cb138a245c430807d0a86231c44992770a821214596843b02524e1c624429f878609740fc83cb17fa0a7c15dc2b918950a7e42d929510c2224c2a096f507f24fcc66741e583f20f0c12e83cb10c2231c0d18569043603b40f281890d461e0210dcd431a823b2469e41e5834607e41e1825d0796216c94a89c505720eac10d83a103c9086e1e1825d0f2637241ff41d385720d5a0d1c21b088e12642568d451aba068c0e98551122e01f42a18b0312c9074e0e98c028347300c24c8d45095a357410d84471236068c0e9c35106be0d6464b8cd50de21b4416541a39a9e03b40fc83b30796154448b818910c201f42a188932cee5cc45bf81a303a628240ac94a919aa10ec98189d702a1086e0fc83c304ba358c1e58861118e224c10d8499095a35146ae9433122e287c2a18161274213244d68783083214e210dc3c304ba12b46ae8917095a0f0c12e896504365adc03e8499138a351210dc4ad1aba0f0c12e8d63143e5a2a0c9c1fb0a6a31e468541658d4a0aec1b59645012e064a070c16501c2324c019837102c903860b2820902ca086c2408b7b01c20f441d38d60843712045bd839b19e905960b2821b01ca24da10dc1652bfa24da0b2cd0d02ca4f0c10d416581ca086c68640e1819a05946ac8af303f603846a985711ac21c8c3cd8a5914b612d4a1c857308fe22fc46288cb16f64a5445581690302261c1cf9681074a244468682b5189a0ee4075829f07ba043c08882a300ba04bc05d80bd0cd211120b2c6d52b7a343463c86a681c3059417689372b7a03820b2cc7901c3059408284b50ab60bb46b080e126de2dec1cf8cf485db0bb4686831d8e6a1574b3342ed87860bb44c6893685db263410dcb7b07420eac6494165819a2bca07cc0cd1f6603e43448dfd08ed03e61448fb3019a006c15a82ad055e03e418e806f10560f8c301801c81f30abc15682b50512033418e80cd05120abc2b685e50d8a3ecc03d8dfd003601bc886809704363fc4250831b003a0924176816507221de496a847101f115b66fe8324863b3ecc6fe865f0ca60c740be83e38d12125c2da431d9f66006c03d86611f6637f4177831d17ce26447a5431d88da11c452f8a7f2baa0f8c04f831c80ab37f40668f970512197c330846d0f920ad42b68e1b0ec6015416e456d819a3ecc3e482891f821a242b684b48f931a2416087c79bfa1f167d980328f830d9c27747bb90e21ffc0348bd68b0b0aa413b85848f5729ac06b455183f64f1c939435d8aa20d741b28cc48f270974665478ba22654f23c4d0e103623a223b3c3531da11d861e7837106d627f23aec0b924d11b96a1993f729511b562b48d608183003403380c0831b2a5c0c68aee848724f4b55835104860b3c145825d0daa343c7ad8be68dab5aac1a8875d07be0e5c3b34243ad5657cc0af80cd04ba0d449c6834712c61e2c3b084b502023f043728a250512090c36a81c112ed1e065be8b7516f2143c2bb425dad560d4412e87778df64fc4224c4991f8d097615f825d08921d84258893d00fa1ddc1b28bfd18224e7424c8bf68eef3f74b55815f06a21a240ba81ff0236358c36b86cb0aba11ac27a476797ba0d9467b4761ad56057c1a8909a8ebb2c5c1b28b7c84bb5aac0af83512136342c2588d0f2d562f9c24c83511f8e341412e93f32c5d097615f8add03f616649ce88bf04ba4a543adcee7057230f239fd0272b951126555836515e90cae0758213089220e4195890c8a6b07cc0fc8b6287c70f8c21591e881f3139429a818f15f9035e06b805306120bd4888409d87e21d6c2359703019a3f6407c80db009a025c25a867b013903e63ad80cd1fb20fc439f930308d65c0c967817302b612d422c902307ee03e23adc75b02ee19643e9475b819a05d40bb806d128d1d3603692928e7f11ac39f8c6d0e9a1c6c1ba8f4c8e9b31b43688ede8e7f03340f0938f086e01341ec42d984920b6239cd6e11972387a19dc33b1dbd0df638b80f4826b0df409a47198a3a5b5c517854716491c5e307858d8c26154a09ac1350b191c2e1f889648dfb1774117411586720f341e78114871f0e3c08c46f7a6ba4fdc99d42d784920b5c519450789aa141a376c421238d1b9e13b8ac48d83025c1ec8c33033117a6617823918d5172e14a84c4899f0ad41e684ce8b03074c41b82a48aa3335c1ac8d1a898f131c23997028a5f14dc2b1448f81da123a137c26f210509169e08244825704ac02944e78aa20de2249d1df0049087e10f89de88c71434a19441f8a1a5a2a20cc43b07f252a21e8ccbf1bfa0f421ffcc3d2d16312a1c4ca8f1566152c55c40b580360e2405a43ef8d921daa1dbc2771f8106ae047809303550c4e15687fb023d050e0ad81428457096c7d742039cf605e420c417dab5e20c49c18e4524e905362158fce828f117c249412d828e306c096855307de05f42878c0f04125b941f7814d184608ac1b8820282fb0534611822b02fa080e1d38bc482fb0c4c1a883ef0412051c60d814d184608ac3ca88c3113e152c3cd80cd156a0e7cb728be1181e080c5ea9267076e05643748779096e0ad45d780eb124e24d40be960b182d0c5e18b82850b950c4e1f78209028e306c0a68c2304561e54461890b108e04b42a983a7178a0e7c1b88be12dca) (q (ReplayFast.packedGroup 6 0xf6606683d883e303340f846a7819a2a4a351c0cd2c351a4600d95ea8ce7006c3394669803624e22f7c01b1265040e06681028b9b033456645cb819a2afa2dac0cd1585163e0668ac68063006c018456d819a2a822b5c0cd154515460668aa48a7303345474531819a2aa228fc0cd15ad142e0668ada8a0b033455344b580361732249c0cd155912160668afa88ef033456f4445819a2c1220cc0cd15b90ffe0668af687c7033455543db819a2b9a1eac0cd15910f460668ab28733033457a4361819a2af21abc0cd15210bb60668ab8859f033458542cb819a2b3a160c0cd15290afe0668a9685770334584429f819a2b82122c0cd15d108d60668b06843703345754211819a2ac20f2c0cd15c5077e4798e5683a73ab44bb418d87ee44fa0b1c719183228bc60a40fba1c2109c382406d80960b3c0668f5f252630cc04b806d00d6058ca3392c7046a0a142d980fb0c62063463c81df03a627e40f241d3a58e074a0efc18d18f2012c949806b01f618c40b182350b660a14963946700da033404b8c331ebe0dac0f2418d80964a4c03580fb0c62058c11a85b3050a4b1ca33806d019a025c6198f5f059e077c0c6836b0902079627084e51dba14c428481990f06566a0efc04b252601ac07d863102c608d42d992c728ce01b406680971ebe077cad28edc83bf0af4949806b0c62033404b81d386f24fcc76e40fb8096058c11a85b328ce4a4c03680cd012e30cc14882cf1daa03ec01983db0416077c10881e503a624541a642118066128400c82e914f9077e16780cd0319058e06682cf000603ec019820b02c606360c684b482c7000c07d820b094200cc0668c3307b6077c16781631b5a3e44142838b051e0844001804b252601b40668f5f00fa1b5c10d84d50a0a25dc7688a9f1c363c7cb248521114a590c9ce84992dbd086e4bb8ed10a3e3c7cb24841b0a261e22108c00300ae136412e841b1b061b5c3ba8d5482c7000c06684a1012e3d7c148804b059e006c0ed868b0d0e08442f78459050a0a3c23584c302c627442628caf0a150846343868b03b6012c949806d019a025c7af823304224fccb7d85ca84233af40ed41e5819a3d7c963876683a71c6c0e2c5230c2a17ea0d1c0cd0f9106361428cfc826f0f549828136829b0f343e041058c4a08444058809101a20bc92b86fc81830a9c4ae82c106ce0f341e790112d660302068c7b32a7a4b5415c856a812b0d7c1b08552805b11cc01686890ed500b6254802d019e00dc3d6801b0d12190c1f586d30cd900b60bb809508de00b204ac0e509521eb434482bf009205bc04a86c10e6a1da204ac6890e6e3772016c6d30dae293c22387ad09320ae425486890cfe190c6ee824507d61cdca64809500f6163c15e8379003257543848a5f005a00e431282f30f85025636b84470f5a1a2432183eb1bba1cdc9e084990952006c336801b057a038c0698379092624cc9698690805b05348cb84251f990066256801906a20af40684019803200b415e8095278a344204ac02d057a006406f836918fa0dbc68780cd15ba064c68586b31ef2341c06f836906de07fc15e899b27e600dc99581d2805b0af400c8d0b16c600b40b488c5012a12c4082409580324ffc04a8d10805b06347ba8499003203346858d0505d600b4258801916c6041445f929517ce09843ad418d80322d8c0668d0b09323414175802d17ce0dbc25882b9187a041445f92951b9104166878f811d5258bc9ed8d08805b033456e92730932341200cc4ad020a00641e19657005a0dbc00c83c30962033457884991a820a7c00c80cd15e200b41b783c3096212643a281e4820b1264066801918f22bc41e1802d06de12c40af83511a82271403e9276805b0f0c0c686ff04ba00b400c80cd271a041411b81f9265a216c94a84ad0932350477382ba831b00b400c953d031900b600c80cd0de20414016818d895a356a082c4ad15e100b624c83c30de209743d18019095a35044dd89c48033006406f818c803300b404a81052d16245c2a1802d0d12033400d81a300320da46ab87ad05a6031439a862924ea126435a40198f5a1a2400c8687018a1cc40af9277012e277c06781c08347041448b8543005a1a249e0418d820a5a2c48b8543005a1a249e08f750a861eb43448643018a1cd43bb8628820b0f0c1a880d19eea0972016c10503ea057c08280cd0f5207f42c583cb2d16034443088c724ee01f4016877f138a126410d402d820a057c93b80cd0f5204a448b85450a8603442c593f3005a00dcb3b84991a7d041608280cd0f5204a41d283c304ba046c48b968b0a1e21049ed8b74820b03441a880cd0f5204a41d281f51eea0f0c70f8359169d034622387b3019a1ea409481fd07860f2c48b894510ba150c42380d12cee246c70f8a9716ea12645b989c500fa5cc408286f106de1c72082cb3b169e3bec1cc81c516ae1b9c59640d1922e162c00d884103fe0344a2f8105191d04a60d18af6820b245c2a288411c4e0e74679402d819a11fc25a87a90786097408282b90059041648b8543019a2bdc4a28545031900b6082847f096a0b2c01683c304ba245c2a1868902520fe49e093f08597041423f84b503f20f0c0d18161059609741e589c5122e251442d807d0a8a4a5493b8b771c3e2cb49ed96f5169d0b2e0b081f913a60fe442683510796) (ReplayFast.packedGroup 6 0x5dc0368057208a3ecc8df85d1059e0bbc029803d050a45dc0d78ffb0ff20522167c17700da3b540558057009651948e0870702e2129c8228fb3237e174414285b109da03542fd8b5f0e9e0ad4aa08d91059e318c5c989b68b630a148bb809f253e23a43f28e8d00a5167621b806c8b231df43e545818c9206c45c4454fa2ba096c88e405780ae05da27cd273228e1b7a25cc05b00ba50a2259c36b056a279a101c2030bfe1c721fec05d0321054e0a984fe87c3199c07587a503f64a9ca7f854b1361064601a80891ff61f6209bc191026e159c2594137883a0fc41f081910ace32142408b390816321c2e584f90ab6320c2b88c8b0e463b0425b85430cca07cc07687a529fe0fe437b843d030200744ea8e9519020ff425c84e92ace3d4c6f48f030c8204da1f0c473032300741f084b30322120459c83e1190a16042a38c8309f20074259854f19160fbc0b883f10816321c2e5843b089e03242878c81262611c22c0c3e10966102c6438c850f4a13e400e85cb01da156637b843b0eba27222a7c3e1096632142408b3909f200742e5840b190e152c37b843b032306444e444b3990a172c2408b3903e6102c64384f90cca03b463e84b31916152cb3084250de50f8625383e089f331fc24a83e187c2102e256840b1916172c642879b09022ce42548c7d27fe23140b4849918fe13e4939440b8ad2102c64285cb016a05c424c8c7f01da06b45dc44fb81da49a2205c4a918f9064605c8c850b96039459c8191190e00b424c8c8b275e31fa0c8c67f03220f861f08c7c8323117c237847301a602e424a8c7f0b9603b464287a50cfe120459c840b24d2151c64184390322006a27cc083177112ce63e80b502e2183c64344718eea56aa205c3e118fa0fe46428c870b961e6c2458c7f081632042388171016a322c2a5839f24764b04638807d185209dc7e0869f02ed122e2fb92a688e3143c37084fb039a04721f0cc870c262ee21e3c41108b21db205ac2071bfa02d21a6c16f01390cbe3a48596818b105c062869d04fe1ad218bc6890ca90abe1b88316832707e40c941178e6e2422057c0af022d075e2d882ae801b075c00641319bfa04c2196c6891bb90c163448c2685d70bbc00e42e58eae1a6a061c03d0185001e186800685c3144c2ac42d98d1212ca008c30d00210abe2dc848a8523107433d841084ab389c4a142358d16153a107cc1f046a33746b780bf18b9077e22381de827b4b3409e41ef87720cb41978580823b04742c8417d9f6637f40be817682731b1409c405585260a4402a41398f2e19b4175411f804e55a200ecfb3052200746fe8304803b37f43e286610bca007436d86a1023e37f4144838d01be046200ec689038e0074344828902723ecc3f8401d9bfa3cf43da846707d6007209cc11f1bfa179432986f4823f095410781ef02720ba42dd8dfd0416047a12acfb303de04e46fe82e902fa0b940bc85b30b760952107c1ef02720ba435682e5041e3ecc2d985bb1bfa05f40bc825585121dca107c689041e082c0e38289281a078478c82ae823f4bdc0bc811e841f083c12a41399bfa04e47d981771bfa426c0be41ef9f6607ba12acdfd0f7a499a0f7c2551bfa0f1c17089f50c9e196c16c81d703de0d32170c2551bfa0f1cb3e82d99bfa11b422e8471092e13e47c542af88e2167212ac6610cbe194c16c817d0d1237f438d83e10b7e1efc0d18a51003a57d415782e104aa11b435c8af88b7f05f441343e19bfa197c329876685b31a246fe85e50d4a19841448e7925aa3cf420b8695003a068cae58a4900ea071a0d1c249038d05f63448dfd0066071c0be82890d121fc20bec2d907c2197c3298dfd13f216fc0d1817d0cf2007216ccdfd0066198432f86530d121efc3f98767034e0b640d147f39bfa00cc1448689038e1fc686d841087c30a446fe83251bfa0a44182ce3f0d1237f418240f987c25b9a02ac0f900a91bbe377869082a33b840a847e39b32374c25a42e785ca0b9c010952a814302842a28557279d0f761dc80eb07b90c063f183090602448a3f1d08b05fe014a336c1f909390ac61b382b5049909be321866c80730ac401c826e8fc30bcc85941df803227ba066c04303bd030606680c08037006c89b4129819a04a216cc01b05b10b5e00d82d6899f033426745d38036174a1c4c0cd0711173e06685ce84f3033413c45bf803616fa349c0cd0d250d2e00d834a8fbf006c52047dd819a3e7a084c0cd0211176600d85d885d703341754283819a0a0a3ebc0cd2bbd0836066820c8653006c1944065819a0192185c0cd0615029606680a48917006c24543bb819a0eea336c01b0cd90bc600d82f0875b006c1d647d180363ef22c4c01b0b111016066840484e7006c13947cb819a28923bfc0cd0efd16de06685b68f9303346754097819a025a3c7c01b0f1d1f060668e5e8c2f006c30b40f1803603c23cdc0cd13311e4e00d8e42847f006c11f478980363d52207c01b081d169e00d85a68f0303345654777819a298a030c0cd00c11dd600d90248ecf006c84c475b819a3f6a38cc0cd20b1059e00d8166899b006c266453d803614f2384c01b16511c1600d8cd88dfb006c690465b8036196a37ac01b17691bc600d86f48dab006c4d046c5819a24c200ec01b00391b0600d895e832b006c0ca41d1819a074235ac01b12b1))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc03384990a32000c64e8185002a13546ef86b92e121052059c689040e1c6c059800300ce02bc24c84e30af502ce3d9871500ce02bc24c84e30d721c6c0b382e10d0e1a243ef820701a2116c2608976815f019c3d98097015e1c54b9386eb0a5902be34380af08b601b403e806705c21ecc01686890cfe02cc96a809f082e119c0ee8647043a1912059c6870f660fac36480af00da126428c871106de05b42ad85072a8a1b34059857f01e102ce016868920160a5a057c06d02ce019c170868709321ecc016868908fa06240d892d501660ae405741b1882e14640ee8b888313019c016868908fa06c44e9809700da1ecc136416780ce1ecc01686890a8611f40b3806d012e06c44e9818904db19dc3ef418982ce019c016868900da0b843d986870cfe062496a841708ce07742fa8649043b363c818861f0d81062634380670a8612640c441b196661a1c24c878b222655142718519274218d20b3c6890a860fbc03386870932059c2718177031314640c2c02d0d1211f40c2853309b90616016868908fa0b6431a8297002e32720b3c0670d72006401686890a8611f42568965057212ac22781670da21b0477d849b2e764ca464a416780ce1ecc344871b0fbe000c6ef40d1856e3e9a062c1b12c61019e03380d1028a1a1c23584ad08b20b840168689016a031428c8711030a2d0c6ef81190e32135c14b827d070a020c1fb8f6d02ce06242868b3f171e0e8c5b34189a94a0a220c2c6d1018b03441ba87b31d4602d4343811907ea0312033c0d1028a1a1c23584590f6600b43448b3306ea025c32e87d3009a036c1b7816f13fa126c03586ef04da02d40c4811909a6423410e84c100ce018c0c286b481a31a1c22c82e10f66273438d92d507d617ac20b8467062e0a1406880971d3a1284b22838e81a303447cb4301805a0702174c0b50a450b8605a854d059f120429142578e9e023612b808c8253358c68887a30251074e0e982cf180e168c5f742cf8f42245c93480ed17d10ade15c895c851300b4344867f1ffa3ddc7fa8fa50c46167a11ec17f168d02be057863083bf18049c541d38a62245c1e840e981d204420c4c8c1005b1204016846f08e61392016c4a9057a111c24c84ad005a02e414381d303be154c3ad8e1b0a460624b2190851dca10cc289848e83bf077c254803708de01b453386891e6e11cc06780fb00860c2411788150ffa0adc632912c83a7077c024828709522ccc15e846f08e6111c01b806d012e01f4016825d1bbe25dc0e9809b062a0e3457e87830d2108366888d5d0f5204a20efc7b9095205dc24081df06d20dd400182bd06a200b42378473093208f414489772cae08347568cbd12ca143c7d389171a0e0ae44188302851305dc0ef836900061ae420388310a9225b211ec1770902077c1ba82bd06a2154c0c4c499005a02e470f875b086603b4170818917dd083605c84b112ee595c1068ead2d16259427d8d0483bf111c2398177057a07ac4cd92cf03be00b42728465258e0d442918119168617ec9b6823d0e164bcc595423d9f4e0a1c183838a83bf12a42238177057a07ac4cd802d02ee2e2c0ef846f0d72409c2918b43111e17ea116c0cb08150866344867f0a2a086463284750f8508664bc912a83e300f421680aa831302e401684470abe58ac0c441e989022daa0d8c42d08463fba0a5cb271c7e0bac177814b09be138421b804d02de0f6423c89ff0ae6035408c414b964e38fc0d8833d05de052c8ef954f0e8208d4095414b964e050417791df0d5e38fc0d8833905d6052c06d85f103d2071c13b82cd052e012438f41e99c7e0bbc593814b05d606c48ef833d02da05bc18284a9090207c401b8499046a0e1c26986a283630bbc0e181b1047a5a0a0d8c2ef03860ba411e852a825754240e34123835e2842077c1af1d1a003c099404188b2117479b845b08be03bc01e804107da21c440b8053043239d480d40ef8602370a034c09b018e00f41f286891e6e014c31c887100d2247c2c0898280d3014c0bb8b33007a026c0208069079255142dc85ff2742115a034c7e70ffe198c03492be818f00f41f286891e6e010403d8053018e1bb433181b10f7618e2063c0ef02ed027e24c8177013600f404f807b018e03be00c857e818f1a2433f8041018e54fc52e409f807a026c04f80418082367a04fc03d0d1219fc04f91252a7e4472063c4212385027e344867f130617d4a9f854e813700f40bb80490246026c33f868901be00b4254845f019e0af41f28ed11c3e17d46de854e8137117c04d81770092048c04f919308220fa43b6877d25ce071a04fc473013600f41f2817d1e6e034c0bb801b024e107401e805301de25240d98300813705dc25380cf232601acade8591286900f602b803d013e46fc88d809b059e117c23991b9025646f204dc057007a026c8228473013e46fc88d91bd08be04ac8dc409b80ae00f404f91bf2236175c01f8289237a13b43a9809b03d208b48dc409b80ae00f404f91bf0ea6446c01f85d72aaa570c40a881310221f9442992a9018e27cc04d86832dd20c8c1d741e9a236175c6c782a7297e0dec0f4805289db02e404f82968513014c88d803f08b646e472087e5102a35ca04fd11b05260a248229177007e027c17592b7102a1f940638293059f41140d7805282931e1c0be403d851e) (ReplayFast.packedGroup 6 0x12b400c80c702720eac04f846b093200b4020800d00fa007c12e8d8300c201a42e285972866388c28984a1042e2e4a04fc02d003200342568499057a0eac063813900f601f400f825d1b06171403485990b2e388c289854309ba13245c9406980c223140b4927306ba10ca00fc06d00fa010400f804108b6027a016c02d0082006417780b32be605dc03e806d012e007c0348053007a156c7d885d52662134488f402d818a120415e80b102be0104036802d0032003412e846b017e0d1c0578d8f084e5b3205fc0b1017e0ae40ef40bf805a02c4345801915060ae4037855b1afd02c6058800d005a0af412e846b0d7102ce0b586fb0a12010439f402d803201ec020806d005a1a2433f82b90bc60b54059865d015e19143238b8904a6030c47489f2816701ec15c80190082178c16a806d005a1a2423e8985052d02c60208448815f0af470d407b808205da034c04100fa126404f845b00d1019e12b867c808300b400c80030d120a5c13582b9057a1204033868b08d6116434380c507ea0fdc03d84c126da09f405985ef0082076c1c282db0c2e130a020c06707ea003402082bd08d61264256848102720d4401684d70f1203dc07d80af017e35544ba407b8032000c345804100ce0ae40168689052e11ac062845900f6135c058853b0b5a03c2058c4811bde02c496781d7012e0662078c06705720064001846b018a116424c800d057a1204256853b0166045c0788b3301a1045e0b180fb8c2a2e4a078cfa71c3501ee020801903b652842614067857a00b400c800300f6019c344868b0d0e404c078829703b609fc1c2853d09e903c6343868b001a010400c806703b65a0c27340d18f8218c2062c3ab003102ce2568351203e0034258849902720104094896502360ae405989170cd6165a059cccf1a8235440598c4a80f7019c2ad84e480cf126400c8003062a019c26a855b0a861b641d5802d0d120af4256800d0082120414b826b05720d4403d80bf12ee04a413f811b047e06140dd40bf827202bc05f8513018a154a05fcbef188234cc69a8d29198e345cb2180b38e461b8c27e40af922e083c3ce83cb10c21fb41d28b1f170a179c24e407b8d1200b400c8003062a034403384d50db20eac15e84ad001a01042408139052e09ac15c80470d620d44177821900f618540628c5b19b634cc6b680bf088901ee2568139001a0d444bb81292cae09fc08d8f792d1608fc6834067805a1a2424c816680830da400c401f80fa00f41f2806d005a1a2424c847d00d2010200cc499003e006403380b3001a00b43448297057a0ae403d8351015e03c437c86fb067a104c08f81170de217ac533830901f5047e0a59114822f1af47a140f182be08d41a786ad0c6e0e1410f40c5818a346c1228c45010628a2062c88110c2216c3f69295018a31544588484818b179c9d88360815f0034256817108161e8c9798bc30b1e020c629407b857a12b4006801f00ce031c09c82b90032572c03d817108161e8c30a8ba1177e2ef41aa8bc280f7007c033807b057a4e343c180c7015e148a03dc01f095a003403382bd271a1be47c895cb018e00b40598689052e1a1c3458f97012e129413f89971c7e1dd47014067803e126400c807b01e2031408b8345046a062415e811f00ce1ae208fc02d0e6e047c3154189831219740bb41178312031407886b109320af4256801f003200340b892971396102c3d18481272e04e436e890f045a2ef45e18455177e148c1aa8117174106261a8800d018a05c424c807b003e006425693f3057a18542e440c58d0e1a2c07883eb093201ec00f801901660034256802d0312035c1a0823503621ae42f5846b0db64fcc06293c3294a0af439a87370c522d6a0d8c01f0166126403d80f10312035c1a08235001a12b40168b33090201bc32e82bd0c5652947f88e028313126403d801f003202cc19c8345068608d40c48177005a1a2459980970cba4fec771418988d611ec76840f1803e02cc0788b27067238fa078c0b30d1203c423585f108b6126403d801f057a06c40e281dd03120244153827283bb102c0068171003e0064256835125e612044fb41c58d1203520d8c49900f603c415e86870d16007c1a28189012e019c16984a4831311ac00f86b90031019e00f8339093202cc006807d0902019c116852281e3007c05986890ed6062419c8e3f01e10626344876b01662c9c078416781a211f2078c2bd095a00340b8801f0032102c180852306ca4bcc5a140d1805a1a2415c8e9f052d031e01695fc8167007c0598019001a0af424081c481671a2406a8499258e00b4a3280170c5602be2b8832c803f126400689ef005a1a2400f87ad057a0d4c06382b9052e1a1c0bb807d01a1007e24c800d13de00b434482bd06a602cc06382970d161a1c15c801f015e126400689ef1f2e43fc068c097013e27f474f401f8166031c15c800d13de0af41a9801f21fe010404f401fa8b6093400a801f0fa2377a063c00d13de01b40bb40b3857a0b3a006c2bd09020032057c07b00ce01f402b85c680cf00b404f845b018d00361708067015e05dc068800d12da02cc2a48406816702cc364857c801b1a1c0598067015e05dc28c872106a21b240b38499095a08dc03d86b90032083415c824f001a5bec0788185922e595a078c4a31a15034634380b30d92)) (q (ReplayFast.packedGroup 6 0x3e44af993970dea0924118853f0ef61c24229801b028613549e083c906ca1c346aa861103bd00460038da300220824639804b173a1bf425083bd051e0a1405b859d08b600a457e401182261bfc03e827300c2129c6c18241092a0042120c79f0e1a4e72008c6ff00210766a338006826336b40034113800e36b4003804b28ca1b1c0038da30942012c5ce828f02260a1410486fd016e499c15a80910bda04c41718a488263114c25a4113800e012ca32828f0bda368c7d980df0942044c2f193031f2257cc0ec939712260d2c78f845b2781044e0038da30942023c0259465051e17b42ce8fb302260fec4f3882b0b7217f448981310dae129c12e83ad0e86295c255803082630e040034113800e368c0258b9d28ca17b40e383410d8e0b32038c03d0baa4cd4029401f8dfe02d400f401186ba2f42003c285051e16740258fb3083a023c0c380d50022044c0988003000e007e08c828d003d001e06a859d00060a3c08c8071000e1c1c85d90ab139e43c2003c003061a001c16c87070c2238b48d64131809616741478fb3011e004408980d5030e0c7c0988c7304120462098c28f0b3a04c400d4233869e2f22098c4e509422e7422d80b682270a3cb4184e10a563af4b26881d29420a6c11984a1173a0b5c65a40118b3a023c02595410652170465783910f061de43c2873b002208cc27a931309690046025859d011e5a0c008801b051e4d8c4fe85af271a044c897845b09c9004600191030ec20c62003c8d1048204c4008874f000e40da083c3ef020e18541aa4403892e0d121ffc4b901d10fbe1f7815929b635721fbc299038d0cce0ac95bd1ab905661ff840500fa03840ac89b718a20fdc199415987de162c0be854302b2102c4b2840307fa128496a95c48807101403e83f719aa0ffc05c810d02d2217c20882091a22100c4404411880a0564024874d02e9102e0ac854313d105661fb8cd507de0ddc1ba81591c4e2be2202c3f719aa10142a181770e0205661f78375192e150c2c58b7f12ca246c0ac8d4e87fb0ff423e415982b20fbc1ff80e106a20ddc6888881090e21746a2884726de35f467c440587de05dc1a883770a21100e1ac8c0287ef0fbc1b783f702ed0ff6225826c87ef0fbc4fc80cf0b1605f41f7806d0d2a27e41fac583038d0fbe6b1862701c10a961fe82a486670ccc66a43d58f4a3aa446288f102d222fc94a88cb0302151c0fd83dd257a1d544db93ad28b2016c2e8819086670ad460183331a210f2e3b884030d09003605a8edb001a150c1f88f070a4500360068edb094e0f2c09682ed135e26cc3d281390b2e386c3a485d325aa50345d943cb816a307a006cedb094e04e409687990e8a0f544a88b1f12aa14e458a83cb001a386c3a985d325aa0cbca068b0c801b04b43a289bf1c36003451743d59db6129c09c812d0dfe0f541d2853107b60fa624a8be887b74ffc46288f102d2152c3cc866501da4ebca7f9273285602f449043d5894e0e945f743cb874a125458c43c98bb2386a1e3cbb9074a2c3a1d7c717025904ae5ee8b1707362eea006c00d02550a460068290869b00341a6438f801a0f1a060c00d0181038600680e0813b003404e437d801a0df21c6c00d0bd10e1e00684c6825b00340964385801a1a4a1aac00d0d2d0d3e006864a868f003431e4071801a01c21a2c00d0fb90426006810881ff003407f41a5801a0692032c00d00c90c2e006830a805f003401740f3801a03ca083c00d020d0d0e006848286830034202432d801a1f2a18cc00d0f910c5e0068ec681eb003407a4305801a2932181c00d095d0c06006831885cf00342ef42e1801a1e0216cc00d21ad0b56006861c85a7003479f42cf801a2c0215ec00d2c410aee0068a18857300342b742b7801a588a144c00d2c4909fe006938884e700343c641c7801a071a136c00d0821097600687be84af00345a24253801a31aa11fc00d18ed08d60068cfe845b0034621421f801a30ba10ec00d193508660068d18842f003462b420f801a0f6a106c00d07a9077e0068b6c83bb003465241d7801a33220e2c00d1a6d06ee0068cb28363003469841a3801a33b20ccc00d1a5506260068c5e830b003415d416b801a30e20b3c00d197504a60068c58823f00346c3411b801a363208bc00d19bd03ee00689ec81ef00344f840f1801a348a071c00d1735031e0068d38818b003468040c3801a318205fc00d1b2502ce0068cac815f1b4c05740b1890e13c436f40afacce1ec4350826e813f3c4c3d8836b09b501ee0068fd880d30ce4173400181c615c400040418dae076a016c43925b21692000c00d00d215a40be876b0d861b4c365864300820a1c05a800106f201ec0d1845f005901ee006938f0f950006034856902fa1dac36186d32782190c02082b50f6232fc29b83cd104e12042c489e30c0a000401386d4800312040698001006101a60bb8041850e15a40be828f00820eac2b883f1278201a403e80b5011e2a64402965d272e0d4c04d4069801a15a40be85712782035436186d300820fc41d580d3050e02d404785ef003605bc40284dd2cba04fc09d8069038e0ab40124069a7821ec425984cf0b12103413740418ad205f494980cf006e01ac00680d50ae21b4c361864304de1ec43e5402d8cd218ec25a401f96be05c200cc48d0fad0036254807b057a) (q (ReplayFast.packedGroup 6 0x533204dc58b02fa050c06e86ff0a6204b42a38bed07e2000424a8a7117d210ec064809b1495029e1358143083a037437f898b131e14c40968277174a04dc28b8a4b0a86029c3c88b1507aa2fb20a4cdfd029105462b394468287037437f830081f311ac21c40dd8aa603e40a180dd016a01f424097310a45050e0a181bd1629050e1f4855301f204b429881fb07b607245fa40f997de129c2a98bef0416100a06ec5310aa602d45fa812d01ba5c2425b85f909922fb206ecbe70a62154c05a8bf5025a1e942c58beb0a1a118c75b80f9118622fc5f481cb01d6227c4558ba501ba0fe49c189f9179903763b6830b087603745f641379f725b9a097c573139102de37f80b682274a44a74410f8da2020206bc31b01ae0202080c32124520202061c0c3073a05aa07dc67b0202051a07bce3f064a0202059c7372799028619492ce81030284253808081430204a6d82ce8137157404d408181ee05c404080a1016503de040848106ae02d42e6828d074a04da050c6110ad5020604081c701660a340b8860f1ec6120407d80a101ed03ee3088b0e814315c405040f781420c7410487b10102120454c836b13c60d44059810f03f60a340b8860f02fa599c3b586430e661ac43698f790b4e03ea050c28d02e2028411940d58a860cfa058c57101aa4f0436985888143020405980a117420a344ab40a1890202c407580b30cce2c3c30980a1167620dc48692650c22097c59a817106da01b2058c10f03f602cc333854b27fe4b044db94ab117e4eb42e89295257a243402e81910412107438b842d084a10ac3db8377013a25ec10191e6814302cc08788c70fda224c99d93ff0eaa150c0d480b90141020615a8080814305f405089c91675028621d844b022502060598137021e050c040819b074a02d409780a10c260562050c0f7021e151c05983a51962150c24a8c9f123632a405080b12d15028624a835106b212f4637815f260627e40a88249089e11440ba81d5099902060a180b501ee0204240963c810304dc0a180f70a8626340978b4912362cfc040835106b22cd498189f902a2092422786c10e35020605980f7021e07ec4de841f10c2217c59d87ed112623c424a8b3d022649cc9c98981010202820a1c10f01ee02cc0b88143278a184458785471782542422a4143890205c40598611025f0f1c5e440f78166043c99d88cb10c603dc15a8137137a0d4409780cb01be148a097c10f01660ad409b933b1196218c09780f7137a0d440a192d5281a07546364143826e0a2c1e940f7821e02cc99d88cb10c605f400080f7056a04dc4de80b501964f0c22a827719720a5c003817881ef043c059933b1196218c1a889bd01ed04d63ba81a10ca104be15a812f021e04d46378137122e02d41a94135825e120459a83a501ed04be08780b32676232c43182b5026e245c45e835b02e202d409783a50ebe389c587412f82e202d45e4407f80fe03a207dc0b3021e16d461683d5194103de15a81368167043c0a18171026a04dc106812d056a087c07581ad01ee059c54c836b04a602ccb7a821d092a0382059c10f026a04dc106814302e20ad409680f702ce2a641b5838d04a60d4424082570f4207ec0be8833106e211c46394310b2e3aa40ee8543013602ca07bc10f028605c4096820d026a04dc15a821f01d606b4070848104ae1e840fd80fb01ee152c9ff839f24d222fc46288cb047e02f405d9295115605a4088807f02aa5504059818127025a041ee812f0f9a125441689a70439055610f826b2762125410e4143826a0a3409b4135821e1ea41e1820d026a059c1d2825703fe0d1c6cd818b2656161c9ba80b901ce150c9344135826a05c408781431196218c61a812c828705c43d4820d03f615dc2cb83030a26150c0b080e1260e050c053825682873aa4059873d07e211c209ac3c3016a059c1d283471c4e095a098c0ed0f4a1562089c35704ae4d7459e410f822604dc0878bc3019602d412a8b4282270a340dd89571785043e5e1810f026a044a087c1bb0b1e050c09b89bd10c2224c09883f9254e043a098c58f037604dc3d3814302aa163c0dd8bc3026e26f442e8847022606ec308826102e20dbc4e9813118d105564e2810e828706ec6488613178504d60dd837712ad04c6a188ca2822702ac0bb807d005200f42138c90821f125464c406d805205da003c00700d902de30a83ae80e3079c19d404b80e226342ad8f1f00e234ec0258d33131a2dbc2a58245038a4dbc9b68d1b08761bda038c04b1a66173c12281c50ac201c45b793a70aca346c21d80ed26ba22543f7810f24e602e403e8b0280e30eac03881971c1d026e9e093a0810f0fc426e40718e8a07140258d330f4a173c1228a43147e24b4326937b0876346c076866501924d7444a888d112226c43f788ef188a32e42648cef1a4a0ed40bf8eb70852055c0aa84f307ae1ca4396810f285649cc2e887cf017a02ec30484fe80970714253858d1a1d011633380eb077207bc1954029802201f401e841d285e21c440b8e7500a50046003805300fa00f4022841d1f6644942ed83ed10e21ffc3f3809b010e406a003c41d000e0044098807d1b4600f4a3382ef00e2219c0bd80530baa0a3c515851b035e13540c1903b026a412a008c28f000e17b46d18fb3022604c40ec8011011e037c25085750bc6) (ReplayFast.packedGroup 6 0x44e03f821b0e46083c01a815100963b0425b811d0226106208ec50d0239044e0a8807f043603243629439117e223439182b9041e3b0425b88c7006a012c24a84770cca044c08ed709053d044e27484eb0912073c102407f816a012a01ac0c9006a012c0be8206806b012c01a848100fe34bc5b4854d033501fe0a882b90902012c08e807f018e077c0898219273a01f4b98819a822701fc0638151057203242408139006a2cac2ca88bf1156077cb4084b7270210ec08e839f034623140b4849500be0384041811101d608b43b68503076d01fe08e8151057203242408139006a2cac2ca88c502d222fc446817d00fe11fc07cc17904d901fe07c805f0c260fe40a882b90192120409c803516561654462816900be047403f88db10ee494c442886700be05440648481006a2cac3068113038e0f9c8fc83f1071d044e0be846b08e6116c1f391ef23f65494ac5905a81f303e406484810272054415c805f006a2cac2ca811d117e22340be92a70c260484903920908d611cc31f845b23ce418c90281132b15048602f81510192120409c811d0c260ae401a8b2b0b2a22fc44692a701f24eb445581211a0a2d8c61e9681096e140c1db929a8243071c0a880c9090204e408e82b9006a2cac2ca88bf111a4a9c07c88ab092a2d94b4084b7053a12045b2804b00be10d44b68675068207841d396df281a3b6404040f9823a054415c80c9090204e401a8b2b0b2a22fc446805f01f24a9c3098d1d092a056207cc05f02a204842408b710572032409c8035165616544628169023a01fc1fc81610c264e749be815900fa054401a84811656012c2a680f882c30fe452382b91a3a1db421d89870e4e1cac30686090c2625f208ec4810582054415c80c9027200d45958595117e22ac0f2821b2d0212dc02587190da2130a055c083021900d60a8805f02d600d4055898d010607ec15c80e10b324eb461e815916c60e7ca848ce2815700d402f817b041d00d60b5807d015600d40dc82c0806b05ac0a880ab006a01f40dc81df023a03b40b040ab806a054405580c7043604740768156806b00d40e34121818e086c62381212dcd00d60a882b9031605ac0cb80350a3a12540d081df03062d920d0c1a1018e0e7ca8481a28343062c0cb8495019204e428e81510572017c0558d1d0cca4fe4a38862314da183492640ab82d6012c02f826701560dd40cdc3a7010103e621c80f9258e44ea0cbc04b02d6054402f821b05821e54461884704ce0984055836f12360b2ca18829e831705ac03e81b8830707ec33293f928e2155c536416b82a20ae40c1939d031605ac24a821882d705440c196e7118a05a408680b902d6062c1c982b9273a05820c5c16b00be062c5b1861303bd062e0c18151057207ec2cc88c502d2043405c8392830705ac4c682c082f7184c20c416b82d6066c025854d0e3105ae06486c502a20ae42cc88c502d20444075939d02d605ec24a8c3e82f70ae49ce819b092a5424b6f416b81921b140a882b90b3223140b4811101d6043402f88c310fe05ac0bd8613085e08b41fc830a82f709b40cd93dd12ed05ae05c80c907ca05f42ad83fc82a303240a88d0b00be184c0d841518192012c0b5804b02a205c62a6808082a30e9c0a8416b839234d20a8c0c903d1012e0a88301019205f40b58d3302e234ec0258d2d0b9e50e44628169117e22342a2824502f2125468d417982624a9c93983f900fa03e20b8c16b009605440648d33048a0c040be93c521ce15c424a81311a3505ae0a8861100bd058624a8b6482af125468e4155892a34520a8c15700fa06e40ef8161010205441d380c682a3055c03e817700020584180815700fa06e40ef80c9038a09fc0d8820f02fa0de42b889c9092a10ec164821907f21b9428780f102aa05420b0c15700fa06e40ef81c502ee0da400181d702c20eac0634161819209fc0d8820f02fa017c2a5839f27fe068c461884702c202e414b816784ee071a0b0c6e324d2073435b4157860203240d8820f038a055c078850f1d3223140b4816103be1a640c34161838a03240d8820f02ae03c42878e991186242c370830102c20d4474886b102ce020438780c707e2362a0b3c20f0a1e3a64461890b06a23a44358889f06d2075c37484b7170d058602f806d04e60d8c0408177000e0f7c0d1839f2da2031a0abc3010192071413f81b100be05840ab806d10e609cc1b181df0df65af49ed80811506086411e815082af0c0406481c504fe06c410781fb037a077c24a83f102aa0864939815102d20de4462955127fe031a0aac17f0302068c3c8819882a3083c07693db27e649d40cc83f9096e3aa42a38751117d050e55d80d6826f001c06783f4825f3b3c0e340dd806e0542064c4a729b60c0204dc3a701021b4427a405f80be2fbc253814280bf017c2a1809b17ea152c2a28b1526ee2fb204dc05f0a86026c9dd8b14814f0394097405f825a14c499d805f014e2fa437b80ed019223140b481fb028610744b540c9825a14c499d88bf111a4a9c5f480a7892a050a02fc19b00be386c1d5845480bf04b429880dd014e181caa08bed1316263c02f87710e461c9c39584bb2955017e096853101ba029c303954117da262c99d88c502d207ec0a1841d0f3e261c760849517d203b433294ff272649cc21f843d00be182c05e84bf0faa)))) (q (q (ReplayFast.packedGroup 6 0x842022c0150aea307c2408b1f04122f4c031837124ce011460a807f073e2f7a03fd22b2e760b6c05b4045825a1e641e881f301d6199c3918181008a392c014928d1819018e2408e14805b1204253933d005a2c7c040839b01662f7a016d33d15320dac1a884a7051a0c5c2a98015025a199c24083b9005a14e42a881f700fe018c0e6831d04221b8c09692bb118622fc42381bf066a1cbc161850501424bba03fc5430a8e01fa031c28d0aa6154437183170f6204b40be8201117e018c18e821080f34aec0964063825a199c1dc9295037e0a8c390872f04d61d9409e8504805b082424087b115320dac4f18351002a04b433384a702fa10740318543258200b4a554063825a1d144d881fb051a154c3d896670ed61ccc39886b10da61dd41378f79081e0fe42068541180900b6075933b136e22fc2e89295004f0a9495e402183fa162c0be86e306b6243c06a874a802f1c0c34081be802b071c05f8371010201ec03a83cf06d60824053801501920fc42728b870cb21c4c2ad800728924e3c96c8062802b071c05f837106d6082400a802d2c8a3b7c0138021020612540e383710412059200ac0dd038e02fc03d8075079e0dac1b88209014e001c1478c9d2892005400b80c9000e4b6421c84950a4a0fac31585a4805b03740e395bd017e0dc4040807b00ea0f3c1b5820909021f1c05380c90966529432c84950b4200b403e843500f202c40528777052d01e63e3861106c22cc462d93ef0de6150c2a580af18c500b610486590f8e02140b9818d0daa01e4016815b01a612ac714875915f902c609481890a1e085c9899449077a02c419480c281bb02fc03d8075014e0fc406440cb84b64242064cc4f0c22038205fc0bf038e05dc063c0070412499c6398033003648ac04140bf838e02ae0af820902e9029e0e380a72b7a2eb2053c1c709022c3405f8081014e0e9c5d940a781561204586812d0f4a0c745d585471d5222fc462888d02d201d45d3858b02fa15b40fd80a7025902fe05f933d176502fe0558481161a0e7c5d182af04120dc416d926700ea48ac5d380b7803605da055c28d038d029e0bc84951751027615a84ee80eb017c03a8251013a020402f8c790ad2107408383a70575027602f841d00ea037400380b718f215a416881c7006a59fc13b8149052d01d604e8035038e02dc02f820b18f215a420e80a71bfa59fc2fd8277031e000c14b8075026e012438f877d2b6d01d604e80a700be15a463c80b70bf6000c6fe81c7006a59fc13b8297083a01d423786b8814f027401a81c7016e017c1058c79083a426c0bb8b9d02ba186c2b4967f2a12159c2b1409dab7a017a04dc2d10101017e05b805e8107050c07b405f8902020c01a805f0aa610742138717060a046c17383a5017e0eac06581f1122e2a142a384c9023d020e15a81c70902154c04d8717023606240c280e3010607cc07581110fd205a494a88c50b2e0d0c3b78a99121a0dac11c811681371c5c08d80e30a8e152c08f831d017d01fe0e8966680bf154c02f81c70e2e05f408d8189030a03ac04181fb022205a446280ff0b261ec42a187690e6a047c2a393c501c5017e2a9871702360ad401a968b01960d640fa811701c60bec1cb82348097098c814403581da01fc01a8151009603240be809b018e027436686d10d7e19cc040805f1a5e029c4e9878f089a13041ce8ce880bf012c063809d0da2020402f8151006a01fc08980ed013611fc07c850d09022cac05584b72e1203c41d38b6681f3012c063809d0da2020404d815100fe05641d3848116c5031e064809b04d9027604d80ed022601fc0a8804b00be11fc07c846b013a137c0ff84b71656031a07cc47f013603b40a8811300fe017c27284e10a8615cc25b80c7815634243098198815707ec15c8597118a23c40b488bf115602ac0ac968116c502ae04180ab0222072c07c40a79a12143468f409b81da054408981fb00fe03240be80a70136066499d88bf118a22340b4817902a9026e064807f01da026c053c1bd138d026e0a8811303f601fc15c80c902fa165c45f88c5111a05a404d80c702f2055a04dc151022607ec03f82b90b2e23140b480ed009603240be849501360864939807d03725cc40cd81de81371c8c0fd8597118a05a445f88ab111a0fc40bc811d0876029c5b28ec1096e5c2404d411da7024e445b28e2719c903e69a685290a4e0f2c06340ed931a156c025891b02a2044c03f82b9006a03240be80ed03be2dc45b3850d16c612541f88b651e0e04c407c843b26ba22344778753285503e62ad936d023103b6025891b022601fc01a81510192017c076849527ba03c494d850d073e339a078cd270a1a0fba076c55b123607ec0be80f1018e349c68e850d01da056409880f9087627249b680b919e2122c1da817f09e210c207cc0c726ba22543f781b5272503c62ad891b03f64ffc45f88c5111a05a407c839f01e208640d1850d24e64db4070807d08760fc463d94a881f34ffc4628169117e22342a5855b123607ec9d680f91a2630fc2868d0507e23c1c040839d0282339207cc1fb02fa03e2089c07f006a0544025821b0226079408e8419024212542ad83f11e0e02041ce851f038e05063a086e728824ea477d814100363e644fc41218096044c48d81e4823b143408e84c9053d044e08984810581) (ReplayFast.packedGroup 6 0x14aca5082cd2a121f8c09784d10c06092c7f84021806a5ab470d80212d3101b613280191c15013601781c7022a01340408dfd0032088479b806d061201e4b47807f84ca049203cc019212a09647c4406d809a020401781c7033a0f3400c8221083a01d46ec8695068a124476f406186124254a8e8f88809b00bc025c371038d00fe17786d1014d00be00c817680570064110804a803300fc21b802b010200bc00c8221007e0134030821500d501863528061004e0ad409685530f3e009c047809302da05bc1a8808100fa00d41bc830704f2161419e801b0e0a0eec16f80e70172042c1ca850480c30ddc36481bd0a45013600c803f083a00ac040968f1cdd0036002800c807f00fc237803f009a00ac00e808100320884030834d02de2ccc04b807507b20a5c2408b1702560e841d38277006a02841f74061807e00ac040805785fe015a01fc02b0102006403e803f01720bfc017806100ea0f8c036805d81ca59b4000805c80db04b447a803480c3033c143807b1f820e1a01fc02f02de0884015801d0102006401f80752d1e018414b806d02ca01aa036c1c7090209dc22a4061805639bc040403f805e0884015801d00f60ddc01f86c90902134a01fc02f005602041108019012225c4b478330805f00ac04082ff003201f4017402b803200ac1b882ef007e10dc1d8880d24b610d41ba80270532023c049841d006a154c096816d1bfa0d4403e8495094e0dfc5e3806101720a1c239845f11ea074c2aa85b727820e22030c03f005605b41108019004e0dc4049808f06fe0eec01ec277007900fe015837106ea0da424080350032154c3d1812d06a201f40e3807505322f3c58b83e30a6a1b8c1e2885d10c2211c3f696e911ea03a40e6803f05fa0cda015c061094e00aa030c019005600b4006855300fa01b40fa812d0442125403c80611b0609045e8407987be00f61d58e1a8057088401580471052006403e89830079011e10583250f6a5bc436784a118e63cf40418467052900f6031803c805f260c01e402b803209b40158047267a0a3402f802e808f025c00c82ef00fa08840e383b700f201d40318bc7007900ae057817d026d0066015801900fa00f440d808100560c8c00cc019008e00d41af80810a9a018a03cc9f90105011e044802b9bfa00ac110829700fe0dd403a82ef0032071c015822100f2011c6fe82a71e6e3ec478b96b522d2048c40a407f8032071c0b7802b044201fc0558093011e02c41bc8307067a02dc15480ad0e0902de110802b077602aa058c1c706de0eec15483830c6102ae04080190442052c00c807f012e071c01582211bfa127cab44091812e0dbcb228e0480ff020400c81c71bfa00ac110858306120bcc065401980fa0064048836b06ee01d403f80e08123006404b80b105de096c1318053061e0be4055809104524592048c0b105de02ac00c8097012255bc97b4091856a024200cc0190113098c0364019805601e43e380b1044208241b58377079e02dc15a8297015a006c044825b02da1074111822507da219c92e830905e6427431980cb036e1f5c23f95250032425a05bc08f01260bbc0d38a5328b64bdc49182ad0b5e16ec318803b0db606542de856281630204057c3710059029e03a8fb080f301e415a804d00f2082421b83d9012e2ccc146807508da00ac11082970902028401980e1051a0dc43088348814311b43d880d909b229ea03cc0db08da00ac11081c7052e09dc03c834d00ea021e21b838f0ad231e44bb4079838e11b40158221052e0aac13b803501b60f9403e803d06be020421b838f012e0c6c03196f10f6a1312035c3090fc100ae035826300da186400d8127050e37f420e802b01023ec41b8803500f211bc1108f372d6a3c846c48133074a033203cc1c700da186400d816f055a04ec2398086805701e417780e500d6098c03e806d02de023c1f88001094e0284636802b014b11cc5c140a1827200d405c82d510c21fb4086871880570bbc072802b003d01e6131806b00da0ad41b5945b00f20fc4044c2210cad01e615a826300d601b430c801b02de01e409d84950fad01e61f285c280d701f4035828d00ea038403c836b00ff18441cc8cd309020ad4182801503e62bfa03cc03300d7464c03580cf038e0cb43be867b04da11cc9804063838e01d4121405d825a2ff41f183ef077e2c5a022d40d1c35001615a8004805b15d40634027838e001624084a7083a0054096802d008a1e942ba805d0a722c944aa8951162207ec1468553000a2c4c197824702c61e4488540058dc607ec33380eb0f4a0ee43928441000a110c3f488350c161d54013811080bb129c0168575008a005414681f7025a1e9433384810772154c02e82ed071215443718079117e4a5422081bf0a0a1c8c108954104d64ec424a849280bb1204031812d0cce1074075807f0a964ffc1cf94ab258226dc45f863f017a017404492950faa573c151407f825a03ac0fb87a50cce10745ec823b00fe22fc462929502d223c4151875502225164305819080ff04b499d85a912de304c24a8e9518120fe41f0406383ee04b4333841d00c603ac4868833106e211c46387ed2dce4ffc3aa81110e1a1c0c4d989af17b202ec05e833707fe054a031c12d0f4a199c1dc82ed071215443718079117e4a5422081bf05421414391826b2a82)) (q (ReplayFast.packedGroup 6 0x71c03a87390026003c04092cf271e0da40008287038e0fc421c883105661e1402240138102071c0078003007a0a5a007c08106e20204009801706ea01d41a88035038e003c00c8287055218c4010801d0dae076c3b585612d8100860d581c118f25bac07a401d8102004c1ba800f002e071c00c827705a50066040800306ea0a5c02480e5000202040018019062a0b4c484818f009d006604081db0be20b74169400f838e0dd403a80db001e09dc043401780120dd41b4807d00060d4411b806f28b60ab413482b10b06209409b80350092217c0b682f1094e04e416a4013802602041b881c704ee0eac1ba81b905a5004e004808100060a5c00b831500263cdc203803900320ad41b3801d2d3a19f44598f2907da1894433892524b651e405184691aed0076b3689e7049a5accad7826d00e6051a00cc0810006005c14b80e5062a0dd4967838b07560b4a00bc01706e2020200bc0810026071c00185f100f2076a009c081001f000c237829680130024175800e801302040078dfd08da002400c822100aa00ac01f8100801f00bc009841d001e0bbc7d88017003a01b400c83692671003e040801d0026107400740178026005c143801d083a5a3c01382b500420da407280192672088400480012ba21d8c70d4021801201ac0404017803205dc0218375003a010c11082970182004c20e82ef1f6201b40218019044200741b88297038e09dc1b4926d002610741778fb106a2129c0dc82211e6e00d409687a70aa60ecc00c813905aa217442d8847009a3fa40108023002d013612c83b30aa6530c045805900b607e4a148409179605fc588404386a2004c11080810086007414b80b5009a0ad413b8035003210e41ca83a3092a0fe467d850b0dbe0312026c07b0087088414b801d0102010c11182250026107400c82f3087212541fc972d00da19f44d183ed10ce497402682b504ee00d44cd96270c220ada026c26b0012006400a8e9f029e54948a984f71fa1010e009841d2d1e0204004806b003b0fc4009c0090442035c00e837500260a1c00e804305de01d47d8804d056a0d9c237806d029a56bcb5981e1028e59b4136404d85de01d47d88287008603940e3803500ea0da4237806d106203ec136856900970fbc1d2830480870d44096837506d20dc403a8035038e0f8c4de88610fda010c86c80fa803b004c040805701ca007405a828d0a450076040807500ba01d40728b17074200d2009c02f04420a5c00980c105de013400c804b056a09dc00e89a30cfa177498d88150fca0bbc077807e803b1204b704013809a004c05a83ef04420a5c03d82b504ee514a009c01301020134110829700323cdc00e82b504ee06e444c401d803249b40e383cf010206741358009003212041b5801d05e60144132822a80a3071c0cf8e29049d007607080150cce0ee4004801907c65a3c2a9922d179e4af43cf88150dc620e43ed82130e4236c400e840105e63f32007c00900d6276400740138442004c028405784ca003a028c08104420a5c0048051056a160c13d87930bd60672028c081001e01340708351003200540e386670bae099423083e30aa6205441387db0802530c5e7805b0dc609d2026c07506ea01d4110801380f6160c009404381c200d41f18bf7032613e2011c6210e8e1aa200ec00905e64542009c08100120884a52800f085a089c00483090045003e004801906120bcc7c24009809a00240408057001e0f3400c8013009a0144004836b259e4e3c36a85790152132a007c04d0012020402b804d0012004c00781c70d4a17ac1668287003a006494c83392b4626942328108803b00644dc40138012004c00783a900320024009800f079a01c40b94013801202040268221001e00740e382970b0609dc26c81c101121152007c009033a0202004c091009a019c149805105de006411081c7006a0a64143802f062a175c1b492cf271e1194170808d001e4a641c2820b04a215e436a831300ee02642dd85f30c5a0a041bd922b26021aac0308043002627843a78069257208bc7c18f8d00121a3c08240698026175c406881324b623b4034969b2151010e2eb8043045e203492d806904ca020a030c5d7003208843378043045e2034409925b11da0182046c067050e00bc1b4804d003211941708051011a4a641c2820b01a61b52046c067052600bc18a8019271e4b3c0dc8287065a1e1464683911c35003e00c8221011a01fc33e88b300862394312880d102a496c3fe952904e2003c703406780ce02461b8802e80cf0bbc00c8221038e00bc6fe831507ea0a5c2eb9225055209dc117881311da0da40dc80910ad2082c317868d1c36023403386ba8123071c110802f1bfa0a5c13b8369003206e41ba922505de175c11788150ffa0aac1fa83ab062a0bbc0d284e7024e521c03f8e1a810700647e58f830b563f12034c0191d864b2c874921503da3fda030c061231a46248c592a12155018676192cb242101360418081005e013400c82b5006a018494c8069060e389c05a83a1074610e435c8b7e80c3020c030808101130c2403fc01900fd018602682b5010600bc00c81b900c20ba41bc4061810608840178dfd1e6e0c9c19c836f00ea02041108019007248b440692452d1e0182041c04d005e37f411083150be2006403cc369271e4b3c15a968309c2) (q (ReplayFast.packedGroup 5 0x3f4a52837d060a30443bf81f70c52006a00ec0190665006e15a93b7002900661778349074e1acc15f8b7916ea07ec7bc4013ab7a002e0dc8013038e002c00182ef259e4e3c00c801b00be1ae4148836f10620d0200dc1c7050a0a3c002800305de006c05a8dde80370bbc1bc815f00364b8c6c58a71026a1134136401b809600d200cc20b286e07aa00bc1c70002127a009c0090016101c9c792cf000a000c007801300562262009c00107e9003e0028f510005002e004800305de0514967938f001601d41b9807b06de19d400f8831025d002e00280031ea222640b392e2800b002c002800f0c32006c15a83f1092a034409f85c2801f00140038013052e02b4005800306d6003c389837705de005c14194bf14e23d0a00bc329092a0342009c2b50015003e21b8004801706f4002816f0006024c32c803505de002c143800107e2005c1b780a50b822d82005c00502da05bc0e3800704f2006c001814b052e019415482ab04ee0f0400580b50b35002e00c8034800b00144b08187000b00841bb8005004200740098003028a10e41e783cd05de4e3c1b5808502e6196496c82c7056a009c005852507d614042de400b85ee002c1868e4f04c23e12002c021079e0f34009800305de4e3c1b5808500463b7c0078004804705cc0ad8659259e4e3c00182ef164e00ec2f084cb25b209f41f986d48043004c00182ef00424e3c967802b003d008601a801300060bbc1a8837903d64e3c967813905aa2184463802b072a0e8493082892c4e2d6c35385a916b100760108003003a0f3c1e68145271e0ddc042865925b2008c9e0852e80470bbc29284e4804300741e6801300060bbc9c787af056a009c00781c31dbe137a007c0091e520bd4007401d838e004c00182ef271e4b3c00e8023016a0dbc0159497004100ae0e3827707221e14097402185de0082011d2cf038e000c00b803505de32e414496270c221152010c913023100769c781c70026000c177876b002e576c1a0832d09a5005e01a82ef2c520af430885228027004c0a284392b5e0ad40098145087220c41b7801303c60a1400e80028027004c00b802106de20c43384021802e0a1c00182ef060e007601a92cf071600661ca83a101e5005e1fa8013879a4b3c1b5809c801f3dfc130907c80070204007837100260dd403a81c7006a04b403e8351000604dc24083e303f226f443087ed24e62fdc1db96e0800702041b8801302da05bc1ba81c70006024c04782790062005c143818f01ca000416940178102003c1b8801302da05bc0e3800304f2024c0478031052e061c13b82a90af2010470d40138372003c0408375259e) (ReplayFast.packedGroup 4 0x8007001900060068003000a003c14683f7012e000496a84a10012002a007c003000a000401980df006a0e84182400d800205da002c00101ee043c00080030066000c03a8001000a00d4007805301ea245c06f81b30609001600080030ad2026c63c8035002201d402540019bfa0002001c003000a00b40bb40059f660012001c0031f6600040bb8029001a05c2001cfb3000500460238080801f018c040400b85de1eaa004d40d0029000e004800700050026004800b0102000406f96d10016020401a800f07be106c1d283111955003e01a85211c3500260048001002205da006c03506be0032005c0950069000e0bb80018012000c17780050016001c0008075069a0ddc03d8a67090200dc05a84d28003120400580051666001c001800f0026007415a8001279a02cc1724013800a003c1bb800306660e9c182400f801e02d4007800b000a025c003800305de052c09b8013002e55a2009c2ef058a0092005c01300160ddc03a40138902002c00d8013028a0f34042817302b60c742b88afc8027002c1bb800b00060014009833306a2021400c401b8902006a00ec2ef191a027c593401b80160ddc0098005079a000c1a8808502e6056c00e857106a2000c0028377003a0dac07087eb0e6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35657 : (runProg 6 (evenMask 217) (s35657,get4 s35657 0) p35657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h30 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R Z6884 u74 74),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4428,Z7765,(R u79 Z786 79)⟩,⟨Z1786,(R Z5275 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R Z6103 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z153,Z3661,(R Z7041 u74 74),Z153⟩,⟨Z1063,Z4716,Z1063,Z1063⟩,⟨Z1989,Z5536,Z1989,Z1989⟩,⟨(R u52 Z2860 52),Z6248,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u79 Z346 79),Z3845,Z7178,(R u79 Z346 79)⟩,⟨(R u30 Z1300 30),Z4895,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2235,Z5706,Z2235,Z2235⟩,⟨(R u52 Z3073 52),Z6548,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4194 u84 84),(R Z7448 u108 108),(R u15 Z622 15)⟩,⟨(R u30 Z1457 30),Z5166,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5863,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6732 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,Z6911,(R u65 Z25 65)⟩,⟨Z864,Z4498,(R Z7848 u108 108),Z864⟩,⟨(R u52 Z1821 52),(R Z5310 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2705 49),(R Z6139 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,(R Z7069 u74 74),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),(R Z4769 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2063 104),Z5572,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z6291,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3883,(R Z7233 u108 108),(R u88 Z396 88)⟩,⟨(R Z1338 u74 74),(R Z5070 u84 84),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2303,Z5739,Z2303,Z2303⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩,⟨⟨(R u30 Z679 30),(R Z4238 u84 84),Z7596,(R u30 Z679 30)⟩,⟨(R u30 Z1512 30),(R Z5208 u84 84),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2510 49),Z5962,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),Z6755,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z6969,(R u1 Z42 1)⟩,⟨Z937,Z4546,Z937,Z937⟩,⟨(R Z1892 u38 38),Z5460,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,Z6170,Z2764,Z2764⟩⟩,⟨⟨(R Z269 u38 38),Z3759,(R Z7106 u74 74),(R Z269 u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4816,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2104 u42 42),Z5597,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,Z6410,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z4020,Z7292,(R u65 Z452 65)⟩,⟨Z1376,Z5110,Z1376,Z1376⟩,⟨Z2347,Z5764,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6659,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4340,Z7651,(R (R Z722 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5230 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6031 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6784,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z7000,(R u1 Z100 1)⟩,⟨(R u52 Z980 52),Z4588,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u102 Z1955 102),Z5507,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6214 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3800,(R (R Z7140 u74 74) u108 108),(R u102 Z291 102)⟩,⟨Z1274,Z4853,Z1274,Z1274⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5652,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6460,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,Z7339,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R u102 Z2382 102),Z5787,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3220,Z6695,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),Z4392,Z7683,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z6828,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z6889 u74 74),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4458,(R Z7789 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,(R Z5291 u84 84),Z1791,Z1791⟩,⟨(R u52 Z2654 52),(R Z6110 u74 74),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R Z165 u12 12),Z3668,(R (R Z7048 u74 74) u108 108),(R Z165 u12 12)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4726,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2002 u40 40),Z5540,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6260,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z364,Z3854,Z7186,Z364⟩,⟨(R u30 Z1305 30),Z4901,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2240 u108 108),Z5712,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u52 Z3086 52),Z6555,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4208 u84 84),(R Z7474 u108 108),(R u79 Z646 79)⟩,⟨Z1493,Z5178,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5867,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6738 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z6919,(R u65 Z29 65)⟩,⟨(R Z886 u22 22),Z4516,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1833,Z5420,Z1833,Z1833⟩,⟨(R u49 Z2718 49),(R (R Z6150 u74 74) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3732,(R Z7076 u74 74),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4773 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5576,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2953 113),Z6310,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3934,Z7248,(R u1 Z414 1)⟩,⟨Z1343,Z5090,Z1343,Z1343⟩,⟨Z2318,Z5743,Z2318,Z2318⟩,⟨(R u63 Z3137 63),Z6600,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z684,(R Z4245 u84 84),Z7611,Z684⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5214 u84 84),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2518 49),Z5991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6762,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,Z6974,(R u65 Z62 65)⟩,⟨Z961,Z4550,Z961,Z961⟩,⟨Z1897,Z5468,Z1897,Z1897⟩,⟨(R (R Z2777 u22 22) u38 38),Z6182,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3763,(R Z7112 u74 74),(R (R Z273 u22 22) u38 38)⟩,⟨Z1251,Z4823,Z1251,Z1251⟩,⟨(R u106 Z2110 106),Z5605,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),Z6420,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4040,Z7303,(R (R Z482 u12 12) u42 42)⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨Z2358,Z5775,Z2358,Z2358⟩,⟨(R u30 Z3190 30),Z6670,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u15 Z728 15),Z4362,Z7658,(R u15 Z728 15)⟩,⟨(R u30 Z1622 30),(R Z5234 u84 84),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u113 Z2538 113),Z6036,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,Z6791,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7012,(R u1 Z104 1)⟩,⟨(R Z991 u24 24),Z4646,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1959 102),Z5517,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2821 63),Z6219,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R Z7150 u74 74),(R u15 Z305 15)⟩,⟨Z1285,Z4857,Z1285,Z1285⟩,⟨Z2191,Z5658,Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6477,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,Z7358,(R u79 Z556 79)⟩,⟨(R u76 Z1423 76),Z5143,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u106 Z2386 106),Z5827,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3227 u94 94),Z6711,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4406,Z7737,(R u79 Z752 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5260 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2574 113),(R Z6081 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3392,Z6846,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R Z6895 u74 74),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4466,(R Z7810 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5301 u84 84),Z1808,Z1808⟩,⟨(R u52 Z2665 52),(R Z6122 u74 74),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u76 Z178 76),Z3684,(R Z7055 u74 74),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4754,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2010 104),Z5547,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6272,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3866,Z7215,(R (R Z378 u24 24) u40 40)⟩,⟨Z1312,(R Z5060 u84 84),Z1312,Z1312⟩,⟨Z2250,Z5716,Z2250,Z2250⟩,⟨Z3101,Z6564,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),(R Z4212 u84 84),Z7488,(R u79 Z657 79)⟩,⟨(R Z1497 u94 94),Z5184,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2475 u40 40),Z5871,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),(R Z6744 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6928,(R u65 Z34 65)⟩,⟨(R u86 Z907 86),Z4532,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 Z1845 104),Z5429,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2733 113),(R Z6156 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R Z7095 u74 74),(R u65 Z237 65)⟩,⟨Z1167,(R Z4779 u84 84),Z1167,Z1167⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5580,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2965,Z6316,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z423 1),(R Z3984 u84 84),Z7256,(R u1 Z423 1)⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨Z2328,Z5747,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6611 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4250 u84 84),Z7628,Z689⟩,⟨Z1553,(R Z5220 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6008,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z6767,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3601,Z6980,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4568,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1906 102),Z5472,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2788 86),Z6195,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u102 Z282 102),Z3769,(R Z7117 u74 74),(R u102 Z282 102)⟩,⟨Z1259,Z4832,Z1259,Z1259⟩,⟨Z2135,Z5614,Z2135,Z2135⟩,⟨(R u106 Z3007 106),(R Z6432 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z512,(R Z4121 u84 84),Z7322,Z512⟩,⟨Z1394,Z5125,Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z5779,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u30 Z3196 30),(R Z6676 u108 108),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z739 15),Z4374,Z7665,(R u15 Z739 15)⟩,⟨(R Z1655 u94 94),(R Z5239 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6050,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7027 u108 108),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),Z4684,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5521,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2841 127),Z6230,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,(R (R Z7165 u74 74) u108 108),(R u15 Z318 15)⟩,⟨(R u30 Z1289 30),Z4864,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2198,Z5662,Z2198,Z2198⟩,⟨(R u127 Z3051 127),Z6491,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4174,Z7393,(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1432 76),Z5147,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5853,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3238 63),Z6715,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4411,Z7744,Z758⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5265 u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2593 u116 116),Z6087,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3403,Z6854,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z6901,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4476,(R Z7835 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R Z5306 u84 84),Z1815,Z1815⟩,⟨(R u52 Z2669 52),(R Z6131 u74 74),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z194,Z3699,(R (R Z7063 u74 74) u108 108),Z194⟩,⟨Z1129,Z4763,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5562,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2930 49),Z6280,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3875,Z7226,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1329,(R Z5065 u84 84),Z1329,Z1329⟩,⟨(R (R Z2266 u12 12) u42 42),Z5729,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z3120 u108 108),Z6572,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z669,(R Z4224 u84 84),Z7589,Z669⟩,⟨(R u30 Z1504 30),Z5189,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2479 u40 40),Z5915,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),Z6749,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,Z6945,(R u1 Z38 1)⟩,⟨Z922,Z4540,Z922,Z922⟩,⟨(R (R Z1868 u108 108) u116 116),Z5451,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6165 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3746,(R Z7101 u74 74),Z247⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,Z5584,Z2095,Z2095⟩,⟨(R Z2989 u42 42),Z6346,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4002,(R Z7278 u108 108),(R u65 Z446 65)⟩,⟨Z1369,Z5104,Z1369,Z1369⟩,⟨Z2342,Z5751,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4322,Z7644,(R (R Z718 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5224 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z6777,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z6995,(R u1 Z89 1)⟩,⟨Z973,Z4577,Z973,Z973⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5503,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6202,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3793,(R (R Z7132 u74 74) u108 108),(R u86 Z287 86)⟩,⟨Z1265,Z4844,Z1265,Z1265⟩,⟨(R u106 Z2179 106),Z5641,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),Z6444,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4134,Z7331,(R u15 Z531 15)⟩,⟨Z1399,Z5132,Z1399,Z1399⟩,⟨Z2378,Z5783,Z2378,Z2378⟩,⟨Z3209,(R Z6684 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4380,Z7676,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6062,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7033,(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),Z4700,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z1968 102),Z5530,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2850 127),Z6236,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3840,(R Z7172 u74 74),(R u79 Z340 79)⟩,⟨Z1296,Z4878,Z1296,Z1296⟩,⟨Z2212,Z5671,Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4182,Z7426,(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1442 u84 84),Z5153,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,Z5857,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4419,(R Z7759 u108 108),(R u15 Z766 15)⟩,⟨Z1765,(R Z5271 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6098,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R Z6869 u108 108),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z6885 u74 74),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4432,Z7768,(R u79 Z787 79)⟩,⟨Z1787,(R Z5276 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R Z6104 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z160,Z3663,(R Z7043 u74 74),Z160⟩,⟨Z1075,Z4718,Z1075,Z1075⟩,⟨Z1990,Z5537,Z1990,Z1990⟩,⟨(R u52 Z2870 52),Z6254,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z349,Z3847,Z7180,Z349⟩,⟨(R u30 Z1301 30),Z4896,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2236 u108 108),Z5707,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u52 Z3079 52),(R Z6549 u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4196 u84 84),Z7449,(R u15 Z630 15)⟩,⟨Z1490,Z5167,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5864,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6733 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3510,(R Z6912 u108 108),(R u65 Z26 65)⟩,⟨Z878,Z4502,Z7851,Z878⟩,⟨(R u52 Z1826 52),(R Z5311 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u49 Z2706 49),(R Z6140 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,(R Z7070 u74 74),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4770 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2064 104),Z5573,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6292,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3884,Z7234,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5071 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2304,Z5740,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6596,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,(R Z4240 u84 84),Z7604,Z680⟩,⟨(R u30 Z1513 30),(R Z5210 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2511 49),Z5968,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z6756,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,Z6970,(R u1 Z43 1)⟩,⟨Z940,Z4547,Z940,Z940⟩,⟨(R Z1893 u38 38),Z5461,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),Z6172,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3760,(R Z7108 u74 74),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨(R Z2105 u42 42),Z5598,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),Z6412,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z455 u74 74),Z4028,Z7294,(R Z455 u74 74)⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2348,Z5766,Z2348,Z2348⟩,⟨Z3175,Z6660,Z3175,Z3175⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4348,Z7652,(R (R Z723 u74 74) u94 94)⟩,⟨Z1606,(R Z5231 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R Z6032 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6785,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R Z7004 u108 108),(R u1 Z101 1)⟩,⟨(R u52 Z985 52),Z4636,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u102 Z1956 102),Z5508,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z6215 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3810,(R Z7143 u74 74),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,Z4854,Z1277,Z1277⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5653,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3025 63),Z6472,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,Z7341,(R u79 Z550 79)⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨(R u102 Z2383 102),Z5788,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3224,Z6696,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),Z4400,Z7684,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6078,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,Z6839,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R Z6891 u74 74),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4460,Z7793,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1796,(R Z5298 u84 84),Z1796,Z1796⟩,⟨(R u52 Z2658 52),(R Z6112 u74 74),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z167 u12 12),Z3670,(R Z7049 u74 74),(R Z167 u12 12)⟩,⟨(R u86 Z1108 86),Z4728,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 Z2004 104),Z5541,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6262,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3860,Z7187,(R Z374 u24 24)⟩,⟨(R u30 Z1306 30),Z4903,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2241,Z5713,Z2241,Z2241⟩,⟨(R u52 Z3088 52),Z6556,(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4209 u84 84),(R Z7481 u108 108),(R u79 Z647 79)⟩,⟨(R Z1494 u94 94),Z5179,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6739 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z6920,(R u65 Z30 65)⟩,⟨(R Z887 u22 22),Z4522,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u52 Z1834 52),Z5421,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u49 Z2719 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R Z7077 u74 74) u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4774 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5577,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2955 113),Z6311,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R Z7252 u108 108),(R u1 Z415 1)⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨Z2319,Z5744,Z2319,Z2319⟩,⟨(R u63 Z3138 63),Z6607,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4247 u84 84),(R Z7623 u108 108),(R u30 Z685 30)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z5217 u84 84),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u49 Z2522 49),Z5992,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),Z6763,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,Z6976,(R u65 Z64 65)⟩,⟨Z962,Z4552,Z962,Z962⟩,⟨(R u102 Z1899 102),Z5469,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6184,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z275,Z3764,(R (R Z7113 u74 74) u108 108),Z275⟩,⟨Z1254,Z4824,Z1254,Z1254⟩,⟨(R u106 Z2112 106),Z5606,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3004,Z6426,Z3004,Z3004⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4042,Z7305,(R (R Z483 u12 12) u42 42)⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2364,Z5776,Z2364,Z2364⟩,⟨(R u30 Z3192 30),Z6672,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u15 Z732 15),Z4364,Z7661,(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R Z5235 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2539 113),Z6038,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z6792,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7015,(R u65 Z115 65)⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5518,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2826 63),Z6220,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R Z7151 u74 74),(R u15 Z308 15)⟩,⟨Z1286,Z4858,Z1286,Z1286⟩,⟨Z2192,Z5659,Z2192,Z2192⟩,⟨(R u127 Z3045 127),Z6480,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4166,Z7360,(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),Z5144,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2387 106),Z5828,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3228 u94 94),Z6712,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),Z4408,Z7739,(R u79 Z753 79)⟩,⟨(R Z1735 u38 38),(R Z5262 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),(R Z6082 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z6847,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R Z6896 u74 74) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4470,(R Z7811 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5302 u84 84),Z1812,Z1812⟩,⟨(R u52 Z2666 52),(R Z6123 u74 74),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u76 Z182 76),Z3686,(R Z7056 u74 74),(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4756,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2029,Z5548,Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6274 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3868,Z7217,(R (R Z379 u24 24) u40 40)⟩,⟨Z1316,(R Z5061 u84 84),Z1316,Z1316⟩,⟨Z2259,Z5726,Z2259,Z2259⟩,⟨Z3110,Z6566,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),(R Z4213 u84 84),(R Z7573 u108 108),(R u79 Z658 79)⟩,⟨Z1499,Z5185,Z1499,Z1499⟩,⟨(R Z2476 u40 40),Z5872,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3261 127),(R Z6746 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z6931,Z35⟩,⟨(R u86 Z908 86),Z4534,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1848,Z5430,Z1848,Z1848⟩,⟨(R u113 Z2739 113),(R Z6161 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,(R Z7097 u74 74),(R u65 Z238 65)⟩,⟨Z1181,(R Z4780 u84 84),Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z5581,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2978,(R Z6330 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z424 1),Z3994,(R Z7260 u108 108),(R u1 Z424 1)⟩,⟨Z1363,Z5101,Z1363,Z1363⟩,⟨Z2338,Z5748,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6612 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4251 u84 84),Z7629,(R u30 Z690 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5221 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6011 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z6769,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,Z6981,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4572,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1907 102),Z5484,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6196,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3771,(R Z7128 u74 74),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1260,Z4833,Z1260,Z1260⟩,⟨(R u106 Z2167 106),Z5615,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),Z6434,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4122 u84 84),Z7324,(R u15 Z524 15)⟩,⟨Z1395,Z5126,Z1395,Z1395⟩,⟨(R (R Z2373 u38 38) u42 42),Z5780,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u30 Z3197 30),(R Z6681 u108 108),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z741 15),Z4376,Z7666,(R u15 Z741 15)⟩,⟨Z1659,(R Z5243 u84 84),Z1659,Z1659⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6052,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3328,(R Z6813 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7029 u108 108),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z4688,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5522,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2846 127),Z6231,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R (R Z7166 u74 74) u108 108),(R u15 Z320 15)⟩,⟨(R u30 Z1293 30),Z4865,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2199,Z5667,Z2199,Z2199⟩,⟨(R u127 Z3056 127),Z6535,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4176,Z7397,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1433,Z5149,Z1433,Z1433⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5854,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3241 63),Z6721,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4414,Z7746,(R u15 Z760 15)⟩,⟨(R u106 Z1753 106),(R Z5266 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2594,Z6088,Z2594,Z2594⟩,⟨Z3408,Z6855,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6905,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4482,Z7842,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5307 u84 84),Z1817,Z1817⟩,⟨(R u52 Z2670 52),(R Z6132 u74 74),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u1 Z195 1),Z3701,(R Z7064 u74 74),(R u1 Z195 1)⟩,⟨Z1141,Z4764,Z1141,Z1141⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5563,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2932 49),Z6286,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3878,Z7228,(R u88 Z391 88)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5067 u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5730,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6580,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z671,(R Z4232 u84 84),(R Z7592 u108 108),Z671⟩,⟨(R u30 Z1506 30),Z5190,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u104 Z2494 104),Z5930,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),Z6751,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z6959,(R u1 Z39 1)⟩,⟨Z934,Z4542,Z934,Z934⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨Z2750,(R Z6166 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z249,Z3747,(R (R Z7102 u74 74) u108 108),Z249⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4808,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2096,Z5585,Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6347,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R Z7283 u108 108),(R u65 Z447 65)⟩,⟨Z1370,Z5105,Z1370,Z1370⟩,⟨Z2343,Z5752,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6627,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4326,(R Z7647 u108 108),(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5225 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z6778,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z6996 u108 108),(R u1 Z90 1)⟩,⟨(R u52 Z974 52),Z4579,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5504,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2796 102),Z6204,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3794,(R Z7133 u74 74),(R u102 Z288 102)⟩,⟨Z1267,Z4848,Z1267,Z1267⟩,⟨(R (R u106 Z2183 106) u108 108),Z5648,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3013,Z6446,Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4136,Z7333,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5784,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3214,(R Z6686 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4381,(R Z7678 u108 108),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6063,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z6819,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7036,(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),Z4704,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z1969 102),Z5531,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2852 127),Z6242,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3841,Z7173,(R u79 Z341 79)⟩,⟨Z1297,Z4881,Z1297,Z1297⟩,⟨Z2214,Z5686,Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6540,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4184,(R Z7429 u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1447,Z5154,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6729,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4420,(R Z7761 u108 108),(R u15 Z767 15)⟩,⟨Z1770,(R Z5272 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6099,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6874 u108 108),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z6886 u74 74),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4448,(R Z7771 u108 108),(R u79 Z788 79)⟩,⟨Z1788,(R Z5286 u84 84),Z1788,Z1788⟩,⟨(R Z2645 u116 116),(R Z6106 u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z163 u12 12),Z3665,(R Z7044 u74 74),(R Z163 u12 12)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4720,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1999 u40 40),Z5538,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6255,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3848,(R Z7183 u108 108),Z353⟩,⟨Z1302,Z4899,Z1302,Z1302⟩,⟨(R Z2237 u108 108),Z5709,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u52 Z3082 52),(R Z6551 u108 108),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4198 u84 84),Z7451,(R u15 Z634 15)⟩,⟨Z1491,Z5168,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5865,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6735 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,Z6915,(R u65 Z27 65)⟩,⟨Z879,Z4506,Z879,Z879⟩,⟨(R u52 Z1828 52),(R Z5312 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2707 49),(R Z6147 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R Z7072 u74 74),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4771 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2065 104),Z5574,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6298,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3885,Z7236,(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5072 u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6598,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z682,(R Z4242 u84 84),(R Z7607 u108 108),Z682⟩,⟨(R u30 Z1516 30),(R Z5211 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2514 49),Z5970,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z6759 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z6972,(R u1 Z44 1)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R Z1894 u38 38),Z5462,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),Z6174,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3761,(R Z7109 u74 74),(R (R Z271 u22 22) u38 38)⟩,⟨Z1236,Z4821,Z1236,Z1236⟩,⟨(R Z2107 u42 42),Z5600,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,Z6414,Z2998,Z2998⟩⟩,⟨⟨(R Z480 u12 12),Z4032,Z7297,(R Z480 u12 12)⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2351,Z5767,Z2351,Z2351⟩,⟨Z3177,Z6667,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R Z7655 u108 108),(R u15 Z726 15)⟩,⟨(R u30 Z1618 30),(R Z5232 u84 84),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u113 Z2536 113),Z6034,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z6787,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7005,(R u1 Z102 1)⟩,⟨(R u52 Z986 52),Z4640,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u102 Z1957 102),Z5509,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R Z6216 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3813,(R Z7144 u74 74),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1282,Z4855,Z1282,Z1282⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5655,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6474 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4152,Z7342,(R u79 Z551 79)⟩,⟨Z1412,Z5140,Z1412,Z1412⟩,⟨Z2384,Z5823,Z2384,Z2384⟩,⟨(R Z3225 u94 94),Z6699,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4402,Z7687,(R u79 Z750 79)⟩,⟨Z1712,(R Z5257 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6079,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z6843 u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z6892 u74 74),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4462,Z7796,(R u79 Z793 79)⟩,⟨Z1797,(R Z5299 u84 84),Z1797,Z1797⟩,⟨(R u52 Z2660 52),(R Z6118 u74 74),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u76 Z172 76),Z3680,(R Z7051 u74 74),(R u76 Z172 76)⟩,⟨(R u86 Z1109 86),Z4732,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u104 Z2007 104),Z5545,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3861,Z7190,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1307 30),(R Z5058 u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2247,Z5714,Z2247,Z2247⟩,⟨(R u52 Z3091 52),Z6562,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4210 u84 84),(R Z7482 u108 108),(R u79 Z648 79)⟩,⟨(R Z1495 u94 94),Z5181,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2466,Z5869,Z2466,Z2466⟩,⟨(R u127 Z3258 127),(R Z6742 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z6922,(R u65 Z31 65)⟩,⟨Z888,Z4524,Z888,Z888⟩,⟨(R u52 Z1838 52),Z5425,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2727 113),(R (R Z6152 u74 74) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7080 u74 74),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z4776 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5578,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2956 113),Z6312,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3980,Z7253,(R u1 Z420 1)⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨Z2321,Z5745,Z2321,Z2321⟩,⟨(R u63 Z3139 63),Z6608,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z686,(R Z4248 u84 84),(R Z7625 u108 108),Z686⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5218 u84 84),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z6764,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z6977 u108 108),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z4560,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1900 102),Z5470,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6186,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3765,(R Z7114 u74 74),(R u86 Z276 86)⟩,⟨Z1256,Z4825,Z1256,Z1256⟩,⟨(R u106 Z2115 106),Z5607,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),Z6428,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4044,Z7306,(R Z484 u42 42)⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),Z5777,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,(R Z6674 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R Z7662 u108 108),(R u15 Z735 15)⟩,⟨(R u88 Z1649 88),(R Z5236 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2540 113),Z6040,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7022 u108 108),(R u65 Z116 65)⟩,⟨Z1038,Z4676,Z1038,Z1038⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5519,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2834 127),Z6226,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z7162 u74 74),(R u15 Z309 15)⟩,⟨Z1287,Z4862,Z1287,Z1287⟩,⟨Z2193,Z5660,Z2193,Z2193⟩,⟨(R u127 Z3049 127),Z6486,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4168,(R Z7372 u108 108),(R u76 Z599 76)⟩,⟨Z1427,Z5145,Z1427,Z1427⟩,⟨(R u102 Z2389 102),Z5833,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3229 u94 94),(R Z6713 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),Z4409,Z7740,(R u79 Z754 79)⟩,⟨(R Z1736 u42 42),(R Z5263 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2576 113),(R Z6083 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,(R Z6851 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z6899 u74 74),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4472,Z7817,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z5303 u84 84),Z1813,Z1813⟩,⟨(R u52 Z2667 52),(R Z6124 u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u76 Z185 76),Z3688,(R Z7058 u74 74),(R u76 Z185 76)⟩,⟨(R u86 Z1121 86),Z4757,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5549,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6276 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3873,Z7218,(R u88 Z385 88)⟩,⟨Z1318,(R Z5062 u84 84),Z1318,Z1318⟩,⟨(R Z2263 u42 42),Z5727,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6567,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4215 u84 84),Z7577,(R u79 Z659 79)⟩,⟨(R u30 Z1501 30),Z5187,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2477,(R Z5882 u74 74),Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z6747 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z6934,(R u1 Z36 1)⟩,⟨(R Z914 u84 84),Z4536,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1851 104),Z5431,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),(R Z6163 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R Z7098 u74 74),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4781 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u104 Z2081 104),Z5582,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2987,Z6335,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),Z3996,Z7264,(R u1 Z426 1)⟩,⟨Z1364,Z5102,Z1364,Z1364⟩,⟨Z2340,Z5749,Z2340,Z2340⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4252 u84 84),Z7632,(R u30 Z691 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6016,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z6774 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3603,Z6992,(R Z87 u74 74)⟩,⟨Z969,Z4574,Z969,Z969⟩,⟨Z1911,Z5486,Z1911,Z1911⟩,⟨(R u102 Z2793 102),Z6198,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z284,Z3773,(R Z7129 u74 74),Z284⟩,⟨Z1262,Z4836,Z1262,Z1262⟩,⟨(R u106 Z2168 106),Z5616,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3009,Z6436,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z525 15),(R Z4123 u84 84),Z7328,(R u15 Z525 15)⟩,⟨Z1396,Z5127,Z1396,Z1396⟩,⟨(R u106 Z2375 106),Z5781,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,(R Z6682 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),Z4377,(R Z7673 u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6054,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7030 u108 108),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),Z4692,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5528,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2847 127),Z6232,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,(R Z7168 u74 74),(R u79 Z328 79)⟩,⟨(R u30 Z1294 30),Z4866,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2203,Z5669,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6536,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4178,Z7422,(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u76 Z1436 76),Z5151,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u106 Z2393 106),Z5855,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3245 63),Z6722,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4416,(R Z7754 u108 108),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5267 u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6094,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3412,(R Z6858 u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,Z6907,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4492,(R Z7844 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R Z5308 u84 84),Z1818,Z1818⟩,⟨(R u52 Z2671 52),(R Z6135 u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u1 Z199 1),Z3703,(R Z7066 u74 74),(R u1 Z199 1)⟩,⟨Z1142,Z4766,Z1142,Z1142⟩,⟨(R u104 Z2061 104),Z5564,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2935,Z6288,Z2935,Z2935⟩⟩,⟨⟨(R u104 Z392 104),Z3880,Z7230,(R u104 Z392 104)⟩,⟨(R Z1336 u94 94),(R Z5068 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,Z5731,Z2295,Z2295⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6583 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z676,(R Z4234 u84 84),Z7593,Z676⟩,⟨(R u30 Z1507 30),Z5191,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2503 u108 108),(R Z5959 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),Z6752,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z6961,(R u1 Z40 1)⟩,⟨Z935,Z4544,Z935,Z935⟩,⟨Z1885,Z5454,Z1885,Z1885⟩,⟨Z2753,(R Z6167 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z258,Z3756,(R Z7103 u74 74),Z258⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4811,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2099,Z5586,Z2099,Z2099⟩,⟨(R Z2991 u42 42),Z6348,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R Z7285 u108 108),(R u65 Z449 65)⟩,⟨Z1371,Z5107,Z1371,Z1371⟩,⟨Z2344,Z5762,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6654 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4328,Z7648,(R (R Z720 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5227 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z6780,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z6997,(R u1 Z91 1)⟩,⟨Z978,Z4580,Z978,Z978⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5505,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u86 Z2797 86),Z6210,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3795,(R Z7135 u74 74),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1268,Z4849,Z1268,Z1268⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5649,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4138,Z7335,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5135,Z1403,Z1403⟩,⟨(R u106 Z2380 106),Z5785,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3215,(R Z6687 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4383,(R Z7680 u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6064,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7037 u74 74),Z141⟩,⟨(R u86 Z1057 86),Z4706,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z1975 102),Z5532,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2855,Z6244,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7175,(R u79 Z343 79)⟩,⟨Z1298,Z4889,Z1298,Z1298⟩,⟨Z2229,Z5704,Z2229,Z2229⟩,⟨Z3068,Z6546,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4186,Z7433,Z618⟩,⟨(R u30 Z1452 30),Z5155,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5860,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6730,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4422,(R Z7762 u108 108),(R u15 Z768 15)⟩,⟨Z1782,(R Z5273 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6100,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z6876 u108 108),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,(R Z6888 u74 74),(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4456,(R Z7787 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1789,(R Z5288 u84 84),Z1789,Z1789⟩,⟨(R u52 Z2652 52),(R Z6108 u74 74),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z164,Z3666,(R Z7047 u74 74),Z164⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4724,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2001 u40 40),Z5539,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6256,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z354,Z3849,Z7184,Z354⟩,⟨Z1304,Z4900,Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z5711,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u52 Z3085 52),(R Z6552 u108 108),(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4206 u84 84),Z7452,(R u79 Z645 79)⟩,⟨Z1492,Z5171,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5866,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6736 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z6917,(R u65 Z28 65)⟩,⟨(R Z885 u22 22),Z4510,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u52 Z1832 52),Z5419,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u49 Z2713 49),(R Z6148 u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3729,(R Z7074 u74 74),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z4772 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5575,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2952 113),Z6302,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z3886,Z7237,Z406⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨Z2317,Z5742,Z2317,Z2317⟩,⟨(R u63 Z3136 63),Z6599,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4244 u84 84),Z7608,(R u30 Z683 30)⟩,⟨(R u30 Z1519 30),(R Z5212 u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2515 49),Z5980,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z6760,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6973,(R u1 Z45 1)⟩,⟨Z960,Z4549,Z960,Z960⟩,⟨(R Z1896 u38 38),Z5463,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6175,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3762,(R Z7110 u74 74),(R (R Z272 u22 22) u38 38)⟩,⟨Z1242,Z4822,Z1242,Z1242⟩,⟨(R Z2108 u42 42),Z5604,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),Z6416,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4036,Z7299,(R (R Z481 u12 12) u42 42)⟩,⟨Z1388,Z5113,Z1388,Z1388⟩,⟨Z2352,Z5774,Z2352,Z2352⟩,⟨(R u30 Z3186 30),Z6668,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4358,Z7656,(R u15 Z727 15)⟩,⟨(R u30 Z1619 30),(R Z5233 u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2537 113),Z6035,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z6788 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7008,(R u1 Z103 1)⟩,⟨(R u52 Z990 52),Z4644,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u102 Z1958 102),Z5510,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2815 63),Z6218,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3814,(R (R Z7147 u74 74) u108 108),Z300⟩,⟨Z1283,Z4856,Z1283,Z1283⟩,⟨Z2189,Z5657,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z6476 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R Z7357 u108 108),(R u79 Z555 79)⟩,⟨Z1421,Z5142,Z1421,Z1421⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5824,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3226 u94 94),Z6700,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4404,(R Z7736 u108 108),(R u79 Z751 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5258 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2573 113),Z6080,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,Z6844,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z6893 u74 74),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4464,(R Z7803 u108 108),(R u79 Z794 79)⟩,⟨Z1799,(R Z5300 u84 84),Z1799,Z1799⟩,⟨(R u52 Z2664 52),(R Z6120 u74 74),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u76 Z176 76),Z3683,(R Z7052 u74 74),(R u76 Z176 76)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4751 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 Z2009 104),Z5546,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6270,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3864,(R Z7197 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R Z5059 u84 84),Z1308,Z1308⟩,⟨Z2248,Z5715,Z2248,Z2248⟩,⟨Z3094,Z6563,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),(R Z4211 u84 84),Z7485,(R u79 Z656 79)⟩,⟨(R Z1496 u94 94),Z5182,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2467,Z5870,Z2467,Z2467⟩,⟨(R u127 Z3259 127),(R (R Z6743 u74 74) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z6924,(R u65 Z32 65)⟩,⟨(R Z889 u22 22),Z4530,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1840 u40 40),Z5428,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2731 113),(R Z6155 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z7081 u74 74),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4778 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5579,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2958 113),Z6314,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3982 u84 84),Z7255,(R u1 Z421 1)⟩,⟨Z1351,Z5098,Z1351,Z1351⟩,⟨Z2327,Z5746,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6610 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4249 u84 84),(R Z7626 u108 108),(R u30 Z688 30)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5219 u84 84),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u113 Z2525 113),Z6000,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z6766,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,Z6978,(R u65 Z67 65)⟩,⟨(R Z965 u84 84),Z4565,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1905 102),Z5471,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),Z6194,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3767,(R Z7116 u74 74),(R u86 Z281 86)⟩,⟨Z1257,Z4827,Z1257,Z1257⟩,⟨(R u106 Z2116 106),Z5613,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3006,(R Z6430 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4048,Z7320,(R (R Z485 u12 12) u42 42)⟩,⟨Z1393,Z5117,Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),Z5778,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u30 Z3195 30),(R Z6675 u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z738 15),Z4370,Z7663,(R u15 Z738 15)⟩,⟨(R u88 Z1650 88),(R Z5237 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2541,Z6042,Z2541,Z2541⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7026,(R u65 Z117 65)⟩,⟨(R Z1044 u22 22),Z4680,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5520,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2837 127),Z6228,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R (R Z7163 u74 74) u108 108),(R u15 Z315 15)⟩,⟨Z1288,Z4863,Z1288,Z1288⟩,⟨Z2197,Z5661,Z2197,Z2197⟩,⟨(R u127 Z3050 127),Z6490,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4170,Z7375,(R u76 Z608 76)⟩,⟨(R u76 Z1430 76),Z5146,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,Z5834,Z2390,Z2390⟩,⟨(R u63 Z3234 63),Z6714,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4410,(R Z7743 u108 108),(R u79 Z757 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5264 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2577 113),(R Z6084 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3399,Z6852,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6900 u74 74),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4474,(R Z7833 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5304 u84 84),Z1814,Z1814⟩,⟨(R u52 Z2668 52),(R Z6130 u74 74),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3697,(R Z7060 u74 74),(R Z190 u84 84)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4758,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5550,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2929 49),Z6278,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3874,(R Z7222 u108 108),(R u104 Z386 104)⟩,⟨Z1323,(R Z5063 u84 84),Z1323,Z1323⟩,⟨(R (R Z2264 u12 12) u42 42),Z5728,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3119 u116 116),Z6568,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4216 u84 84),Z7588,(R u79 Z660 79)⟩,⟨(R u30 Z1503 30),Z5188,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2478 u40 40),Z5890,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),Z6748,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z6936,(R u1 Z37 1)⟩,⟨Z917,Z4538,Z917,Z917⟩,⟨(R u104 Z1857 104),Z5443,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2744 113),(R Z6164 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3745,(R Z7099 u74 74),Z244⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4782 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,Z5583,Z2083,Z2083⟩,⟨(R Z2988 u42 42),Z6336,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z429,Z4000,(R Z7267 u108 108),Z429⟩,⟨Z1366,Z5103,Z1366,Z1366⟩,⟨Z2341,Z5750,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4316,Z7643,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5223 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z6775,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z6993,Z88⟩,⟨Z972,Z4576,Z972,Z972⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u86 Z2794 86),Z6200,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3774,(R Z7131 u74 74),(R u86 Z285 86)⟩,⟨Z1264,Z4838,Z1264,Z1264⟩,⟨(R u106 Z2170 106),Z5630,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3010 106),Z6442,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z530 15),Z4130,Z7330,(R u15 Z530 15)⟩,⟨Z1398,Z5128,Z1398,Z1398⟩,⟨Z2377,Z5782,Z2377,Z2377⟩,⟨Z3208,(R Z6683 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),Z4378,Z7674,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6055,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3352,Z6816,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7032,(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),Z4696,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z1967 102),Z5529,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2849 127),Z6234,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3837,(R Z7169 u74 74),(R u79 Z334 79)⟩,⟨(R u30 Z1295 30),Z4867,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2204,Z5670,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6538,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4180,Z7424,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5152,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2394 102),Z5856,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z6726 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4418,Z7757,(R u15 Z762 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5269 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6095,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3413,Z6861,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6908,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4494,(R Z7845 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1820,(R Z5309 u84 84),Z1820,Z1820⟩,⟨Z2700,(R Z6136 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R Z7067 u74 74),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z4767,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2062 104),Z5565,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),Z6290,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3881,Z7232,(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5069 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2300,Z5738,Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6584 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z678,(R Z4236 u84 84),Z7595,Z678⟩,⟨(R u30 Z1510 30),Z5192,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2509 49),(R Z5960 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6754,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z6967,(R u1 Z41 1)⟩,⟨Z936,Z4545,Z936,Z936⟩,⟨Z1886,Z5456,Z1886,Z1886⟩,⟨Z2755,(R Z6168 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R Z268 u22 22),Z3758,(R Z7105 u74 74),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4815,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2102,Z5587,Z2102,Z2102⟩,⟨(R u106 Z2994 106),Z6402,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4012,(R Z7286 u108 108),(R u65 Z450 65)⟩,⟨Z1375,Z5109,Z1375,Z1375⟩,⟨Z2345,Z5763,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6656 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4332,Z7650,(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5229 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6030 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,Z6783,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z6999,(R u1 Z92 1)⟩,⟨(R u52 Z979 52),Z4584,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5506,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6212,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3799,(R Z7136 u74 74),(R u86 Z290 86)⟩,⟨Z1273,Z4851,Z1273,Z1273⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5650,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3019 63),Z6454,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,(R Z7338 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,Z5136,Z1405,Z1405⟩,⟨(R u106 Z2381 106),Z5786,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3217,(R Z6688 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),Z4384,(R Z7681 u108 108),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6068,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z6824 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3654,(R Z7040 u74 74),Z147⟩,⟨(R u86 Z1058 86),Z4712,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1977,Z5534,Z1977,Z1977⟩,⟨Z2859,Z6246,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3843,Z7176,(R u79 Z344 79)⟩,⟨(R u30 Z1299 30),Z4894,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2230,Z5705,Z2230,Z2230⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4188,Z7444,(R u15 Z621 15)⟩,⟨(R u30 Z1455 30),Z5156,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5862,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6731 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4426,Z7764,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1783,(R Z5274 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z6102 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6883,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35657 ok35657)
