import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s27509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 92370051022980) (lf 7895963154052764991516) (lf 92370051022980) (lf 92370051022980)) (node (lf 102158438020455122562727954) (lf 76972189843468) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566579) (lf 1098976173398310920) (lf 8389566579) (lf 8389566579))) (node (node (lf 1946263563) (lf 4496818220) (lf 1946263563) (lf 1946263563)) (node (lf 59926672416805) (lf 8265096200508301541416) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733439131) (lf 105014366863396) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 9003074034455920082956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946329093) (lf 6198790635077291409424) (lf 1946329093) (lf 1946329093)) (node (lf 135801968418967) (lf 927837185984954414) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843361) (lf 134153237332016) (lf 1843361) (lf 1843361)) (node (lf 3293449) (lf 8707854084876131860516) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 7822122132363240767512) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687948871) (lf 9298167937122211463254) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 1098989372571549770) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 129749620686916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 1008895936393117712) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 981870486714056732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734814781461) (lf 122604942589964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 666609715228344332) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973575) (lf 1008901980485435427) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 837765192095219756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 122606553202724) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 801722102096216084) (lf 1007711) (lf 1007711))) (node (node (lf 954848893111279748) (lf 756683906530738192) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8120623129) (lf 981884780365217846) (lf 8120623129) (lf 8120623129)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 93465468076074) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 83567179038744) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 81370235961352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1062970465587028060) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277139) (lf 9003074078436385194076) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 9298275991627431346204) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443416725) (lf 860285395295158292) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 8117333081340843999244) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 113262784528448) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1008908577555300396) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389369885) (lf 105014769516586) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111))) (node (node (lf 1677910025) (lf 1134986279256424464) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751532957843482) (lf 981901273039798336) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 129755190755396) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 990902974870536240) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 8855256894083166552088) (lf 1564815) (lf 1564815)) (node (lf 1495254456089526284) (lf 122609103093768) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16040911023) (lf 747674506507681800) (lf 16040911023) (lf 16040911023)) (lf 3514795))) (node (node (node (lf 2885804043) (lf 107213658521640) (lf 2885804043) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 9297942731852075089960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761433) (lf 1004423673115541524) (lf 1761433) (lf 1761433)) (node (lf 16846250171) (lf 990868890010025996) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1117005970372755534) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 1008922871206674476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794719) (lf 14965833776) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 990882084149395492) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 1134986279256588304) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 8265096221399022469198) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 14966128710) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1062947375842918450) (lf 3350935) (lf 3350935))) (node (node (lf 10805780625) (lf 8855392002071987912728) (lf 10805780625) (lf 10805780625)) (node (lf 16174932113) (lf 860268902083624972) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 801730896981164040) (lf 7852679219) (lf 7852679219)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 9150341751067296202780) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410819158163) (lf 122604942311436) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566565) (lf 6979878920) (lf 8389566565) (lf 8389566565))) (node (node (lf 3020005381) (lf 119857706909740) (lf 3020005381) (lf 3020005381)) (node (lf 11068532859376786243596) (lf 8265105207707556298792) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410684874907) (lf 90166329393188) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050861) (lf 738671709728833556) (lf 17249050861) (lf 17249050861))) (node (node (lf 86321931657363) (lf 8264825971336519286800) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161174) (lf 1080959575597252654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876647) (lf 97862910771250) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 765703199339659302) (lf 3375377) (lf 3375377))) (node (node (lf 10805813397) (lf 9150287705672744402968) (lf 10805813397) (lf 10805813397)) (node (lf 12027664488512300269574) (lf 9298276025712291807322) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 115461539561554) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 1099008059235991622) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 756694357796782104) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1134992876326354972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045589) (lf 1098983321835044876) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 9002677717688710758412) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 1116988376039227438) (lf 5301723143) (lf 5301723143)) (node (lf 26941189365777) (lf 1008901980485435436) (lf 26941189365777) (lf 26941189365777)) (node (lf 8389369947) (lf 1098983323445657636) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 909808493555908628) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 8855193839290336739344) (lf 5838921751) (lf 5838921751)) (node (lf 335897) (lf 1135007169977516086) (lf 335897) (lf 335897)) (node (lf 1925283) (lf 14965850180) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 97861098684464) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 1008889885857513496) (lf 1319067) (lf 1319067)) (node (lf 6241738821) (lf 105014500835336) (lf 6241738821) (lf 6241738821)) (node (lf 7584211047) (lf 1099000919389798492) (lf 7584211047) (lf 7584211047)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 89620667170844) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 92363272060968) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 81370236354580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200477940) (lf 76970511958028) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10035244958226898321416) (lf 119857706909760) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62125695639569) (lf 117653516058668) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103053766869) (lf 1004413778987139114) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 8707854076080038838292) (lf 2105473) (lf 2105473))) (node (node (lf 10805780629) (lf 9150368766067990708240) (lf 10805780629) (lf 10805780629)) (node (lf 12550758555) (lf 1135023662652096576) (lf 12550758555) (lf 12550758555)) (node (lf 15906676901) (lf 134148203995204) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 990907372917112880) (lf 3391789) (lf 3391789))) (node (node (lf 2214830105) (lf 954846689523925016) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 120959097602056) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 990868890009567240) (lf 62129856946281) (lf 62129856946281)) (lf 3309923))) (node (node (node (lf 5033517067) (lf 981877088682983464) (lf 5033517067) (lf 5033517067)) (node (lf 837765199679471754) (lf 8855256902879259574312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040021) (lf 1062954525352886292) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672658419804) (lf 990868890010042380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 1117009268907638868) (lf 12013723795) (lf 12013723795)) (node (lf 958515) (lf 1008923970718318636) (lf 958515) (lf 958515)) (node (lf 1843423) (lf 122609103093808) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 801730898189238308) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 8855391997673941401616) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9150593980134220103758) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 134153237332038) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473729) (lf 120952453644356) (lf 3473729) (lf 3473729))) (node (node (lf 303139) (lf 9298140881439586730008) (lf 303139) (lf 303139)) (node (lf 16175079569) (lf 738667311078342668) (lf 16175079569) (lf 16175079569)) (node (lf 7718199347) (lf 1098968476816801800) (lf 7718199347) (lf 7718199347)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 878297594512916496) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 954848888547016732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929188018558074372242) (lf 945832893937762316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1062960569982205960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321394720901) (lf 136350381572140) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 9298140890235679752232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191345281055680184474) (lf 945860936114782244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 801722100888240148) (lf 16980549853) (lf 16980549853))) (node (node (lf 117108525703317) (lf 702640711002193936) (lf 117108525703317) (lf 117108525703317)) (node (lf 450601) (lf 8265096203806836424750) (lf 450601) (lf 450601)) (node (lf 106994141370981130044981282) (lf 1004418177570586674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1062940778772693030) (lf 3522833) (lf 3522833))) (node (node (lf 10537312397) (lf 756688304577249304) (lf 10537312397) (lf 10537312397)) (node (lf 6107553867) (lf 12818571332) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1062964968028889170) (lf 8389500973) (lf 8389500973)) (node (lf 3359055) (lf 8707854105766852788298) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483200005) (lf 783715955561054232) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8265096193911231774748) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832804051) (lf 738671709124853780) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 8117306059743079727116) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 107214598045750) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 100059853537324) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057749) (lf 860285396503117862) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 1062930883168206868) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 819734300642869264) (lf 14429659287) (lf 14429659287)) (node (lf 8120705065) (lf 8265123229802647207990) (lf 8120705065) (lf 8120705065)) (node (lf 1876069) (lf 115461539381316) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 115454224400432) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 783709902341521432) (lf 1826977) (lf 1826977)) (node (lf 6241738765) (lf 105015306240008) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 134153237332072) (lf 7449731119) (lf 7449731119)) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 1116999920441557020) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766601) (lf 981877083783659560) (lf 7046766601) (lf 7046766601)) (node (lf 16577650839) (lf 122605479182356) (lf 16577650839) (lf 16577650839)) (node (lf 8255135803) (lf 76972793659404) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 131952334995520) (lf 9731956877) (lf 9731956877)) (node (lf 7717937171) (lf 136347495432236) (lf 7717937171) (lf 7717937171)) (node (lf 139103322218653) (lf 1062954526829281322) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 9003074038853966594068) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378251) (lf 9150404794865009737744) (lf 1946378251) (lf 1946378251)) (node (lf 16980074653) (lf 1080987063388209216) (lf 16980074653) (lf 16980074653)) (node (lf 7047274567) (lf 122609103093830) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 1098999263142838320) (lf 3408175) (lf 3408175))) (node (node (lf 2214797329) (lf 1116976278525181976) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 6980100104) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242032) (lf 81367081844744) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 1116985077504344104) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 963862685005905960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2039961) (lf 1099000914557960212) (lf 2039961) (lf 2039961)) (node (lf 14020088513050675347548) (lf 8707773006888699510796) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161436819) (lf 1135026963804553306) (lf 14161436819) (lf 14161436819)) (node (lf 303125) (lf 1117015860944044076) (lf 303125) (lf 303125)) (node (lf 1843297) (lf 120959097602096) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 909817289648930852) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 8855401004873196158992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1004418179181199434) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1062960569982206020) (lf 3178821) (lf 3178821))) (node (node (lf 1351843) (lf 9150666008041444212760) (lf 1351843) (lf 1351843)) (node (lf 63227757764691) (lf 1004396184787566604) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662515) (lf 990885382684229640) (lf 16443662515) (lf 16443662515)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 89619861864464) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 783712101364776988) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995625029) (lf 990868890211549196) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 129749620686856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85771571798154) (lf 95661806960675) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384938639) (lf 9150666016837537234984) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 990882084351082532) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 990873288056373268) (lf 1056879) (lf 1056879))) (node (node (lf 7822122132367603810436) (lf 9150287701274697891856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 9298167915131978907694) (lf 4362526745) (lf 4362526745)) (node (lf 1876163) (lf 105015306682418) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 9003074048749571244070) (lf 3375385) (lf 3375385))) (node (node (lf 8117288054694580748428) (lf 9150341748868272947224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 105012755791880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 120959097700444) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539279) (lf 8707854110164899299410) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074117765) (lf 927848735823216664) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 8265123215508996046876) (lf 2751782921) (lf 2751782921)) (node (lf 121510330785941) (lf 1004396185324437524) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 747674507178983436) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 107214866481210) (lf 11745222791) (lf 11745222791)) (node (lf 35737416605737) (lf 1080963973643681836) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057693) (lf 1098983323579875366) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 8117477200926966628372) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 981863889644126224) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 954876376337989696) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 122610311200836) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 134148203774000) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 9150368770466037219352) (lf 1826971) (lf 1826971)) (node (lf 7315431437) (lf 12818366472) (lf 7315431437) (lf 7315431437)) (node (lf 16175194287) (lf 1099008059235991647) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 9740061028098951421956) (lf 837761900606865448) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384614) (lf 1134999473395957800) (lf 1384614) (lf 1384614)) (node (lf 1761493) (lf 945837291984273428) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 8707664920497642422284) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 138549404860480) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 1008919572671741996) (lf 133602945163411) (lf 133602945163411)) (node (lf 9298167940976811344028) (lf 1099000916034355242) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969217) (lf 765702099828031524) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107127819) (lf 981863889644290064) (lf 6107127819) (lf 6107127819)) (node (lf 16912957596) (lf 1135039055815114816) (lf 16912957596) (lf 16912957596)) (node (lf 16040911015) (lf 120952655151174) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1098976173398458418) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 9150512885654113337368) (lf 6509830161) (lf 6509830161)) (node (lf 1974479) (lf 129757338238984) (lf 1974479) (lf 1974479)) (node (lf 17248952557) (lf 990873288056143880) (lf 17248952557) (lf 17248952557)) (lf 3285391))) (node (node (node (lf 13624369291) (lf 100066497314860) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 1116985074618204200) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033349713947) (lf 90166329212964) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599029) (lf 990868890815528972) (lf 16980599029) (lf 16980599029))) (node (node (lf 46731190509587) (lf 1135030262339436640) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 1135043453861691436) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 14966128688) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3383707) (lf 1098968476817063972) (lf 3383707) (lf 3383707))) (node (node (lf 10478164980977407000588) (lf 9150666003643397701648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 122609103339594) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 1098993765584617540) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 6715371533333206204444) (lf 1351717) (lf 1351717)) (node (lf 63227757748243) (lf 860285394758287372) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 120952453464072) (lf 16846315699) (lf 16846315699)) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 13086752803) (lf 155655) (lf 155655)) (node (lf 125355601207458) (lf 8043537106642709839900) (lf 125355601207458) (lf 125355601207458)) (node (lf 102158438020456222074355730) (lf 122604942295052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 111055641018376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 24740957921293) (lf 13086752812) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 8855392010868080934952) (lf 59926672416781) (lf 59926672416781)) (node (lf 138003542139083) (lf 90166329376804) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 738671705970737172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46731190509573) (lf 684626311150501904) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 954858784151830574) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 134148203995184) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1062939679261524004) (lf 3326217) (lf 3326217))) (node (node (lf 10537361549) (lf 8043483061248158040088) (lf 10537361549) (lf 10537361549)) (node (lf 47834057990151) (lf 8855446081551400173658) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 1098989367538212938) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 134148204068932) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1008892084880932892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158293) (lf 1062954524816015372) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 7453151215494289850380) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154255887) (lf 1008901980485607470) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 95661806960684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241869909) (lf 1062954526426628132) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 801722102230433812) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 7822176171160722800656) (lf 1237015) (lf 1237015)) (node (lf 532521) (lf 1008906378532094006) (lf 532521) (lf 532521)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1062942977795948586) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 927825091356885016) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 105014366601224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 1062972122370768988) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293523) (lf 1099008059235991656) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764803079) (lf 1116999920173121560) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 783718697226567720) (lf 57727649128485) (lf 57727649128485)) (node (lf 134705007206549) (lf 801722103908155412) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 8707628891700623392780) (lf 8121131113) (lf 8121131113))) (node (node (lf 26939175854089) (lf 116561319460928) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672337) (lf 1116994970222805036) (lf 62125695672337) (lf 62125695672337)) (node (lf 105181121531399715726983196) (lf 93464864260138) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958079) (lf 8707809040083765051412) (lf 1958079) (lf 1958079))) (node (node (lf 1677893641) (lf 783705504295010320) (lf 1677893641) (lf 1677893641)) (node (lf 12550824107) (lf 1008922871206674496) (lf 12550824107) (lf 12550824107)) (node (lf 7852564517) (lf 129749620613188) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 111057654333488) (lf 3195179) (lf 3195179))) (node (node (lf 1826959) (lf 9150404799263056248856) (lf 1826959) (lf 1826959)) (node (lf 1495254456089477132) (lf 115461539381256) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16040714415) (lf 76969035268104) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 5033287691) (lf 927833893154439208) (lf 5033287691) (lf 5033287691)) (node (lf 90068884532266470469812234) (lf 819747495453573160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711868569) (lf 105013293416468) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 76972793823244) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1135020366734786638) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 1080980466318344236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 12818366512) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 90166933192740) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 8265069165716397735952) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 8043744299713359953998) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 129755190755398) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 1098976173398753330) (lf 3375425) (lf 3375425))) (node (node (lf 15100813465) (lf 9150539907251877609496) (lf 15100813465) (lf 15100813465)) (node (lf 1974497) (lf 666609717040283660) (lf 1974497) (lf 1974497)) (node (lf 7986896947) (lf 90164517175304) (lf 7986896947) (lf 7986896947)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 909832137485139980) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 129749620391944) (lf 8389566549) (lf 8389566549))) (node (node (lf 3020136461) (lf 123156241842220) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 8265123222106065813544) (lf 1433647) (lf 1433647)) (node (lf 138003407855771) (lf 122606552924196) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050845) (lf 8707601874500905631764) (lf 17249050845) (lf 17249050845))) (node (node (lf 117108257235091) (lf 8855121781696298680336) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220062870) (lf 1116988373153087534) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 122607492431922) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 801731996492890150) (lf 3408145) (lf 3408145))) (node (node (lf 10805813389) (lf 9297861658262689251352) (lf 10805813389) (lf 10805813389)) (node (lf 12027736546106338197510) (lf 9298240000213807661152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 115455701016658) (lf 8389533805) (lf 8389533805)) (node (lf 3375437) (lf 8117513259410799607882) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 878294296514854936) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 8265069172313467502620) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 1098955282677751820) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 6272631652368769122316) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1116988373153112110) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 1080959575597105196) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869853) (lf 1098968476817285156) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 945837291111743508) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 9150341744470226436112) (lf 10268893331) (lf 10268893331)) (node (lf 991273) (lf 8265069186607118663734) (lf 991273) (lf 991273)) (node (lf 1990851) (lf 111063492804676) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1098976173398310960) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 1080947480969183256) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 105014769303560) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 129755190755432) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 107212853215260) (lf 11208351879) (lf 11208351879)) (node (lf 3288670217) (lf 927833887449907240) (lf 3288670217) (lf 3288670217)) (node (lf 12618104422856248573974) (lf 122605479165972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 909804095509233676) (lf 2056315) (lf 2056315))) (node (node (lf 10035244966473436872716) (lf 119859854393408) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 62126769446929) (lf 119852807749676) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733455517) (lf 1004423674591936554) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 9003001981259928535060) (lf 8658067577) (lf 8658067577))) (node (node (lf 87971199107220) (lf 819734301314039824) (lf 87971199107220) (lf 87971199107220)) (node (lf 16845856939) (lf 1080981565829988416) (lf 16845856939) (lf 16845856939)) (node (lf 16443547813) (lf 134155384815684) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 1098993765584617520) (lf 3457325) (lf 3457325))) (node (node (lf 2214830097) (lf 981868287690801176) (lf 2214830097) (lf 2214830097)) (node (lf 12322848423038629232654) (lf 120952655151112) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129722695729) (lf 76972793364488) (lf 62129722695729) (lf 62129722695729)) (lf 3342691))) (node (node (node (lf 9597722763) (lf 1008898686447255592) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422562) (lf 9150404808059149271080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1745049) (lf 1062930883168428052) (lf 1745049) (lf 1745049)) (node (lf 14020102025499227619436) (lf 1062926485121712140) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161207443) (lf 1117010368419266646) (lf 14161207443) (lf 14161207443)) (node (lf 3422855189) (lf 1080981565829988396) (lf 3422855189) (lf 3422855189)) (node (lf 1827035) (lf 115461539381296) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 801730898323456036) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 9150539902853831098384) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705503264) (lf 8043744303011894837332) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860028456) (lf 134148203995206) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506497) (lf 134148203790404) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 8855446045267516456984) (lf 319523) (lf 319523)) (node (lf 131956429406352) (lf 1004392886252634124) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896691) (lf 91264028819464) (lf 16577896691) (lf 16577896691)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 819744752043212816) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1008892084880769052) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206032956583854226) (lf 1004418175020449804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 990907372917112840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702640716170477700) (lf 136352529055788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 8855446054063609479208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029675162) (lf 945846088077295652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484317) (lf 81368424251412) (lf 16980484317) (lf 16980484317))) (node (node (lf 117108257235077) (lf 7822122127965194256400) (lf 117108257235077) (lf 117108257235077)) (node (lf 450585) (lf 9150539919346505515054) (lf 450585) (lf 450585)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3424531) (lf 1098969576328527910) (lf 3424531) (lf 3424531))) (node (node (lf 121506572181645) (lf 7822176175558769311768) (lf 121506572181645) (lf 121506572181645)) (node (lf 7181295691) (lf 14965850175) (lf 7181295691) (lf 7181295691)) (node (lf 110016824881924623630630956) (lf 1062972121699680338) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408207) (lf 1062960569982451786) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630683653) (lf 878297595049787416) (lf 4630683653) (lf 4630683653)) (node (lf 3288670247) (lf 8855392004271011168284) (lf 3288670247) (lf 3288670247)) (node (lf 16443416787) (lf 1004392886789505044) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 738667311682322444) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 1008906383028650038) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622097) (lf 927841584031383596) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555767837) (lf 91265841004582) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 1098959680724041748) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 837748699420786704) (lf 12282159251) (lf 12282159251)) (node (lf 8120705049) (lf 9150666024534118629430) (lf 8120705049) (lf 8120705049)) (node (lf 7315726437) (lf 115455096930372) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 120952453627952) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 7822203197156533583896) (lf 1269911) (lf 1269911)) (node (lf 7315480589) (lf 12818350088) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 134148204068959) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 9739988966106397196292) (lf 92369915838504) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11342758052) (lf 1008898681950535720) (lf 11342758052) (lf 11342758052)) (node (lf 135804116164759) (lf 909808494965243924) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 1062926485121531916) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 131954482479168) (lf 10805715085) (lf 10805715085)) (node (lf 63225878437907) (lf 138546787123244) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053717661) (lf 1062972119015325738) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 747687701318516772) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 837748699823554576) (lf 3959660571) (lf 3959660571)) (node (lf 1523868) (lf 1117015860944044096) (lf 1523868) (lf 1523868)) (node (lf 7047274535) (lf 115455096930374) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 129749620686896) (lf 3457327) (lf 3457327))) (node (node (lf 4362346521) (lf 1134990677303099416) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 14966128648) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323209264) (lf 801722100888010760) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342697))) (node (node (node (lf 11476787339) (lf 1134999476013858856) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 981877083783823400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1117015867253227672) (lf 860278799299035172) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020102025498824900700) (lf 9002920912068589207564) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7748434236364146507923) (lf 1080987068958376032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 958501) (lf 1135030259721961516) (lf 958501) (lf 958501)) (node (lf 1585337444088922204) (lf 120952655151152) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293443) (lf 990882084149559332) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 8265123208911926280208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8855419056655101018196) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 1098989367538040900) (lf 3195205) (lf 3195205))) (node (node (lf 1368227) (lf 9298239960631389061144) (lf 1368227) (lf 1368227)) (node (lf 47834460741651) (lf 105012756086796) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 1062942977795899400) (lf 16577880275) (lf 16577880275)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 107212047908880) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 9150368772665060474908) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045651) (lf 1004423672578670604) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 1099008059235991560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771370446980) (lf 95668450885678) (lf 85771370446980) (lf 85771370446980)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555817045) (lf 1004423674189283364) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 81370840170516) (lf 1056863) (lf 1056863))) (node (node (lf 954848893111279762) (lf 756683905188560912) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120705079) (lf 9150666020136072118318) (lf 8120705079) (lf 8120705079)) (node (lf 1876131) (lf 122607492726834) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 801734195516145706) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 9297915701458217795608) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 76972189384712) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 120953259155548) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162451) (lf 9003002015344788996178) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 9298140883638609985564) (lf 7046766631) (lf 7046766631)) (node (lf 134704470319253) (lf 105013292957716) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1008908582051905594) (lf 13892706439) (lf 13892706439)) (node (lf 26941055115281) (lf 1116992771199516716) (lf 26941055115281) (lf 26941055115281)) (node (lf 8389369941) (lf 105014769352746) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 909808495569223700) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 1008885487811002384) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 1080977167783411776) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 12818645060) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 120952453644336) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 9297942723055982067736) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 6375915528) (lf 7315628045) (lf 7315628045)) (node (lf 16040943823) (lf 1099008066416705644) (lf 16040943823) (lf 16040943823)) (lf 3440993))) (node (node (node (lf 1138699) (lf 92363272028195) (lf 1138699) (lf 1138699)) (node (lf 1384612) (lf 783718698434543656) (lf 1384612) (lf 1384612)) (node (lf 16711868629) (lf 1004418175557320724) (lf 16711868629) (lf 16711868629)) (node (lf 16846315739) (lf 9002812825677532119052) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 138551552344128) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 1117005965339246636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1135030266232520860) (lf 105015306240048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 8707628904894762926116) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 1008885487811166224) (lf 6107389979) (lf 6107389979)) (node (lf 2064540) (lf 1135043453861691456) (lf 2064540) (lf 2064540)) (node (lf 16577781927) (lf 122610311200838) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1098976173398474802) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 9298086838244058185752) (lf 6510092321) (lf 6510092321)) (node (lf 1695889) (lf 134153237331976) (lf 1695889) (lf 1695889)) (node (lf 140753663541484) (lf 1098959680723648520) (lf 140753663541484) (lf 140753663541484)) (lf 3375473))) (node (node (node (lf 13624500363) (lf 102265520603180) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 1134999473396121640) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357895706) (lf 122606552743972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 8707854071681992327180) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946361877) (lf 1117024662070427760) (lf 1946361877) (lf 1946361877)) (node (lf 65424633258007) (lf 819750793988456494) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922144) (lf 129755190755376) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178761) (lf 1098968476817080356) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875768844) (lf 6198808653873847435288) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6778691653) (lf 9150666041026793046100) (lf 6778691653) (lf 6778691653)) (node (lf 15906726059) (lf 1062960575552520266) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 120953259130948) (lf 3162439) (lf 3162439))) (node (node (lf 3020234789) (lf 756690503600504860) (lf 3020234789) (lf 3020234789)) (node (lf 102158438020456222141603906) (lf 801717705861644300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 6979715080) (lf 16309182643) (lf 16309182643)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734170311808974864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 8264898035527627112476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410953392339) (lf 105012756267020) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599349) (lf 115454224400392) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946296333) (lf 113260637044780) (lf 1946296333) (lf 1946296333)) (node (lf 59926403915789) (lf 9150539916047970631720) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 122606552907812) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 738671707312914452) (lf 17249050869) (lf 17249050869))) (node (node (lf 5704491029) (lf 6420151563962208682000) (lf 5704491029) (lf 5704491029)) (node (lf 855784546461073558) (lf 981880382318706734) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 876645) (lf 134155384815664) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1098968476817358884) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 8264843990133075312664) (lf 14832345243) (lf 14832345243)) (node (lf 56630687883271) (lf 9150593986731289870426) (lf 56630687883271) (lf 56630687883271)) (node (lf 15772246187) (lf 1099000918181838922) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 1099008059235991620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 1080949679992602652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045637) (lf 1062926485121916940) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748884) (lf 7748299120674179547148) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301739535) (lf 1080971124630487086) (lf 5301739535) (lf 5301739535)) (node (lf 26941189365801) (lf 954858784151683116) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718605909) (lf 1062939679261450276) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 801722104512135188) (lf 909407) (lf 909407))) (node (node (lf 5838675991) (lf 8043537100045640073232) (lf 5838675991) (lf 5838675991)) (node (lf 532505) (lf 1080963973643763766) (lf 532505) (lf 532505)) (node (lf 1990891) (lf 12818366532) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 1098971775351783466) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 954846689523761176) (lf 778255) (lf 778255)) (node (lf 1053962173196812426) (lf 90166329114632) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 1098999268176199772) (lf 1957999) (lf 1957999)) (lf 3424597))) (node (node (node (lf 4764852231) (lf 756694358065217564) (lf 4764852231) (lf 4764852231)) (node (lf 2751766537) (lf 819747494782402600) (lf 2751766537) (lf 2751766537)) (node (lf 1098999269653364884) (lf 1004400583371014164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130805) (lf 801717702841729036) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175837705) (lf 117658683621440) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 113254932676652) (lf 35737416572945) (lf 35737416572945)) (node (lf 139103322218715) (lf 122606955561002) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 9002956945263654748180) (lf 1827007) (lf 1827007))) (node (node (lf 10330320810210796666888) (lf 8264925050528321617936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550824091) (lf 1080980466318344256) (lf 12550824091) (lf 12550824091)) (node (lf 6778560549) (lf 129757338239044) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 1062960569982206000) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 9297978751853001097240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 115455096930312) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 76970377445384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467))) (node (node (node (lf 2885902347) (lf 954855490918711336) (lf 2885902347) (lf 2885902347)) (node (lf 102816082649227) (lf 7822239234749645635624) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843413) (lf 81370840555540) (lf 1843413) (lf 1843413)) (node (lf 2072701) (lf 1062926485121695756) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 981901273039798307) (lf 12013707411) (lf 12013707411)) (node (lf 417829) (lf 1117009263874179116) (lf 417829) (lf 417829)) (node (lf 778327) (lf 14965850160) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 1062939679261065252) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 8043735258429244735504) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 129749620613190) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 9003074055346641010738) (lf 3408193) (lf 3408193))) (node (node (lf 15100813457) (lf 9298113859841822457880) (lf 15100813457) (lf 15100813457)) (node (lf 1843345) (lf 1004384090159480844) (lf 1843345) (lf 1843345)) (node (lf 8255332435) (lf 90166933094408) (lf 8255332435) (lf 8255332435)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 89619861700624) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 783712100156801052) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 909804096918732812) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 134148203773960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 80999653353768227677749252) (lf 131948911886371) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 8855419032465845207080) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407790235) (lf 909832139095752740) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527069) (lf 9002749779680795328532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117108525670547) (lf 9150269686876188377104) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1135002771931004974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 105015306403890) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 91264028901414) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 756688303235072024) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 9298276029010826690656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 122609640210514) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391821) (lf 945866979402203210) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 89620398571544) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7896161312436369653788) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308438262509879316) (lf 1099000914021089292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 738667307924226060) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 1116999921649516590) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622121) (lf 1116988373152940076) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718605853) (lf 1099000915631702052) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 990873288056537108) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 9297915697060171284496) (lf 10268893319) (lf 10268893319)) (node (lf 991257) (lf 8855392018564662329398) (lf 991257) (lf 991257)) (node (lf 1990819) (lf 111057050353732) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 4698177584) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 1116976278525018136) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 12818186248) (lf 5033730061) (lf 5033730061)) (node (lf 7584210991) (lf 129749620686943) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 927831143905607708) (lf 11208417415) (lf 11208417415)) (node (lf 7046832169) (lf 954855485616783400) (lf 7046832169) (lf 7046832169)) (node (lf 16577650899) (lf 105013293137940) (lf 16577650899) (lf 16577650899)) (node (lf 8389615707) (lf 945832893065068556) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035244966473436872712) (lf 123156241842240) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1466419) (lf 123151745286188) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 105014769811498) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 1062930883168501780) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 7822239221555506102288) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1008926169741606976) (lf 102816351084699) (lf 102816351084699)) (node (lf 134156258156708) (lf 111063492804678) (lf 134156258156708) (lf 134156258156708)) (node (lf 3506477) (lf 120953259130928) (lf 3506477) (lf 3506477))) (node (node (lf 4362346525) (lf 1008889885857677336) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 122610311200776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 1062926485121237000) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178857))) (node (node (node (lf 10403029131) (lf 1080956280485314600) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981793255562) (lf 927833887450071080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040033) (lf 1062972117538930708) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619420) (lf 8117477196528920117260) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013756563) (lf 1008926174237950042) (lf 12013756563) (lf 12013756563)) (node (lf 7852154917) (lf 1008926169741606956) (lf 7852154917) (lf 7852154917)) (node (lf 1827031) (lf 115455096930352) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 801730900605157412) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 9298113855443775946768) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 134155384815686) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 990902974870536260) (lf 3522881) (lf 3522881))) (node (node (lf 352291) (lf 9150593950447406153752) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 860278797688422412) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 91266444738568) (lf 16846332147) (lf 16846332147)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 878301992559493136) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 1080949679992438812) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056095482002) (lf 990868890009985036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 1098993765584617480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 702640716170477700) (lf 138549404860460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 9150593959243499175976) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 1004418176631062564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 909808493555744788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108525670533) (lf 8264843985735028801552) (lf 117108525670533) (lf 117108525670533)) (node (lf 991287) (lf 9150566940944269787182) (lf 991287) (lf 991287)) (node (lf 1925349) (lf 990889780932476978) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 91266444984358) (lf 3277077) (lf 3277077))) (node (node (lf 14832345237) (lf 8264898033328603856920) (lf 14832345237) (lf 14832345237)) (node (lf 5302214667) (lf 14966128703) (lf 5302214667) (lf 5302214667)) (node (lf 139104396091627) (lf 1098993770618060882) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457359) (lf 1098989367538286666) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 878301993096364056) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 9298113862040845713436) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916693) (lf 860278798225293332) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 8707601870102859120652) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 954863182198259756) (lf 62126769446959) (lf 62126769446959)) (node (lf 8389402717) (lf 105014501376038) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 990873288056553492) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 79169132527632) (lf 14429642899) (lf 14429642899)) (node (lf 8120508441) (lf 1080966172667019322) (lf 8120508441) (lf 8120508441)) (node (lf 7852597349) (lf 122609640030276) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 6979878960) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 8264925054926368129048) (lf 1269903) (lf 1269903)) (node (lf 7315628101) (lf 6375899144) (lf 7315628101) (lf 7315628101)) (node (lf 16175194343) (lf 134155384815720) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 92363473387560) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342758052) (lf 1080956277062205480) (lf 11342758052) (lf 11342758052)) (node (lf 1108007568553951382) (lf 1004413777510744084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 1098955282677366796) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170764) (lf 136350381572160) (lf 87970662170764) (lf 87970662170764)) (node (lf 102816619585683) (lf 963883575726948396) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520916) (lf 1098983323848310826) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034785) (lf 747687702660694052) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 927820693310537744) (lf 6107144219) (lf 6107144219)) (node (lf 2064570) (lf 1135030259721961536) (lf 2064570) (lf 2064570)) (node (lf 7449927751) (lf 122609640030278) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 1099008059235991600) (lf 3506479) (lf 3506479))) (node (node (lf 6509830169) (lf 7822347312344609701912) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 129755190755336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991536) (lf 81368424022024) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3178861))) (node (node (node (lf 13624270987) (lf 95668450738220) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 1008898681950699560) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 860280998322323492) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 8117513225325939146764) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 1117015863829921888) (lf 1220629) (lf 1220629)) (node (lf 958485) (lf 1117024657037197356) (lf 958485) (lf 958485)) (node (lf 1585320401457348640) (lf 122610311200816) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 90166933356580) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 8855419019271705673744) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 8855446078252865290324) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 990907372917112900) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 756690502258327580) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 76972189679628) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 97859890708488) (lf 16577880243) (lf 16577880243)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 927831143100301328) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 819740898383806492) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 105012756545548) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 6051198665889813790732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771571798148) (lf 95662008434734) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 9298275998224501112872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510321755) (lf 105014367158308) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 1062930883168043028) (lf 1007735) (lf 1007735))) (node (node (lf 954846693886673028) (lf 6420223621556246741008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691323417) (lf 9298276001523035996206) (lf 3691323417) (lf 3691323417)) (node (lf 1925351) (lf 1062954527366152242) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 93463052156970) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 783709901133545496) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 122604941836296) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 122610311299164) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195219) (lf 1098993765584797778) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1105927) (lf 1008895936929988632) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 9150593952646429409308) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482325) (lf 81370236190740) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 1116999922454822970) (lf 13892968591) (lf 13892968591)) (node (lf 62125695672361) (lf 102258876825644) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241820701) (lf 122606955397162) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 8707773011286746021908) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 1080943082922672144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834533905444192282) (lf 1117005965339246656) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315693637) (lf 6980100164) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 129749620408368) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 819738699360550936) (lf 1564823) (lf 1564823)) (node (lf 1495254456089526340) (lf 14965850120) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16040943791) (lf 666609712007053320) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 1812045835) (lf 92369916002344) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 8855220874082240544808) (lf 1400875) (lf 1400875)) (node (lf 1843415) (lf 990896931314827284) (lf 1843415) (lf 1843415)) (node (lf 16846315707) (lf 909804095509397516) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 954876376337989667) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376620322978) (lf 963886874261880876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232471708) (lf 12818350128) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050873) (lf 801730896981262372) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 1080943082922835984) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 7896161339924160348238) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 12818645062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 9002920932959310135346) (lf 3506491) (lf 3506491))) (node (node (lf 10805813401) (lf 8043735262827291246616) (lf 10805813401) (lf 10805813401)) (node (lf 16175079631) (lf 134148203995144) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 747687700647411720) (lf 1990771) (lf 1990771)) (lf 3408241))) (node (node (node (lf 7453250302387237781643) (lf 4295327779) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7822347321140702724136) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 860285396368900132) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599021) (lf 9003001976861882023948) (lf 16980599021) (lf 16980599021))) (node (node (lf 46731190542357) (lf 1135043458626453624) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 8855256906177794457646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 129749620613168) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 8117477209723059650596) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 702645107706527768) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704818693) (lf 8265123247394833252438) (lf 5704818693) (lf 5704818693)) (node (lf 16040943819) (lf 1062960569982378058) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 1062970465587003460) (lf 3211591) (lf 3211591))) (node (node (lf 88255274378863047984037892) (lf 7600815248872875294748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102157552558725185994768402) (lf 1004400582834143244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 129749620228104) (lf 2007157) (lf 2007157)) (lf 3408255))))) (node (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 8855193845887406506012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605361361107) (lf 76972189859852) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131093) (lf 120952453627912) (lf 8121131093) (lf 8121131093))) (node (node (lf 3020038157) (lf 116559171977260) (lf 3020038157) (lf 3020038157)) (node (lf 11068532857727317475340) (lf 9298113868637915480104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 138003407855819) (lf 105014366879780) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 738671707447132180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980732527781374738436) (lf 684626312492679184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161190) (lf 1008901980485582894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942181) (lf 105015306387506) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 9003074047650059616292) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 8855139800492854706200) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 9298239996915272777818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 990907373118521426) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 111057654333510) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 1116999919636250640) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1116978477548437532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995510293) (lf 1062972117002059788) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 1116988373152940067) (lf 5301723147) (lf 5301723147)) (node (lf 35737416622125) (lf 963865983540641836) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133398294557) (lf 1062972118612672548) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 8707664924895688933396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659603) (lf 8264898028930557345808) (lf 5838659603) (lf 5838659603)) (node (lf 991297) (lf 1116992771199598646) (lf 991297) (lf 991297)) (node (lf 1925315) (lf 6375915588) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8707854088174666743850) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 981868287690637336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 122606552645640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1098999263142862940) (lf 7584211051) (lf 7584211051)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 89620667007004) (lf 4764917767) (lf 4764917767)) (node (lf 7046766629) (lf 837761893560320040) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 105013293121556) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 76970377740300) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035172900632860393480) (lf 117660831105088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 62126769446953) (lf 116553870213164) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709890977949) (lf 105014769532970) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 990873288862040084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893333) (lf 8855220860888101011472) (lf 10268893333) (lf 10268893333)) (node (lf 16845856947) (lf 1117009263874179136) (lf 16845856947) (lf 16845856947)) (node (lf 16443613413) (lf 134153237332036) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 1098989367538040880) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 927825091357048856) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 122609640030216) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 909804095508938760) (lf 1974385) (lf 1974385)) (lf 3195235))) (node (node (node (lf 5033385995) (lf 963862690173468712) (lf 5033385995) (lf 5033385995)) (node (lf 129205167055019) (lf 8264961092519480180776) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711950549) (lf 122605479460884) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366109) (lf 1098955282677530636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 1008922871206674467) (lf 14161191059) (lf 14161191059)) (node (lf 417813) (lf 1135023662652096556) (lf 417813) (lf 417813)) (node (lf 778319) (lf 111057050353712) (lf 778319) (lf 778319)) (node (lf 1157563659344281824) (lf 1098968476816900132) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698111123) (lf 8265096187314162008080) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 8265123242996786741326) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 129757338239046) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440961) (lf 111055641034820) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837687255184) (lf 8265123213309972791320) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1974417) (lf 860277698176778252) (lf 1974417) (lf 1974417)) (node (lf 8255332403) (lf 1062939679260966920) (lf 8255332403) (lf 8255332403)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 107212047745040) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 85766202294300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 1004413776973873164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 111057654333448) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321394720907) (lf 131952334995500) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 9150566937645734903848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675210) (lf 1004413778584485924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549869) (lf 765693303735009300) (lf 16980549869) (lf 16980549869))) (node (node (lf 86321931657349) (lf 6198808649475800924176) (lf 86321931657349) (lf 86321931657349)) (node (lf 532535) (lf 8043735274921919152174) (lf 532535) (lf 532535)) (node (lf 843811) (lf 122607492448306) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 91264163119142) (lf 3490065) (lf 3490065))) (node (node (lf 14832378013) (lf 6715371531134182948888) (lf 14832378013) (lf 14832378013)) (node (lf 1663051) (lf 9298276037806919712880) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 1062964973599031378) (lf 7584194605) (lf 7584194605)) (node (lf 3457357) (lf 990902975675990090) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 107212584615960) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 8043735265026314502172) (lf 2751782949) (lf 2751782949)) (node (lf 12544308438262509764628) (lf 860277698713649172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 738667309266403340) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 100066497396790) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 1135002771930857516) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510321749) (lf 105014500917286) (lf 6510321749) (lf 6510321749)) (node (lf 2105567) (lf 81370840334356) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 783705503087034384) (lf 12282175639) (lf 12282175639)) (node (lf 4362412057) (lf 9150539923744552026166) (lf 4362412057) (lf 4362412057)) (node (lf 8929278100447367282850) (lf 122609103093828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 111055641018416) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 1134990677302935576) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 14965669896) (lf 7315628107) (lf 7315628107)) (node (lf 7449960527) (lf 129757338239080) (lf 7449960527) (lf 7449960527)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 1008895937198424092) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128457) (lf 963862685005742120) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134423) (lf 81370236370964) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 990868890009862156) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035244966473436856328) (lf 123158389325888) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3959873587) (lf 131948912050220) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218709) (lf 122606955855914) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 1098959680724336660) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378259) (lf 8855256889685120040976) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 1080983764853276736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 111057050353734) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1062970465587003440) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 1080947480969347096) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 12818645000) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577312605488510992432) (lf 738671705165299720) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 1080971124227833896) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 954855485616947240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843353) (lf 1098983322371915796) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227553884) (lf 909804097522712588) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 7852154901) (lf 1080987063388209196) (lf 7852154901) (lf 7852154901)) (node (lf 1827023) (lf 122609640030256) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 9002812838871671652388) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 8265105194513416765456) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 9298122900026426048596) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 945866978798223434) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 111057654333508) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 860280996711710732) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1062940778772611080) (lf 16443662547) (lf 16443662547)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 837759150552727568) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 1116978477548273692) (lf 127005338443943) (lf 127005338443943)) (node (lf 1744981) (lf 990896930777956364) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1098999263142838280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79174300680324) (lf 819750800632234030) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971431) (lf 9298167911833444024360) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 990896932388569124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 945837291111579668) (lf 1056891) (lf 1056891))) (node (node (lf 702645114753925252) (lf 8855139796094808195088) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362526761) (lf 9150593962542034059310) (lf 4362526761) (lf 4362526761)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 1062940778773151782) (lf 3326229) (lf 3326229))) (node (node (lf 14832345229) (lf 8855193843688383250456) (lf 14832345229) (lf 14832345229)) (node (lf 50033081278475) (lf 134153237332063) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1098993765584724050) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490127) (lf 9003074068540780544074) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 107212584779800) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 8265105201110486532124) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206611) (lf 860280997248581652) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 9002749775282748817420) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 102265520652346) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 1008906378532012076) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321693) (lf 1062954526560845862) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 1098959680724058132) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 954842291477250064) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138040963096) (lf 8043735281518988918842) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 7047258181) (lf 120952655151172) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 129749620391984) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 8855220865286147522584) (lf 1564827) (lf 1564827)) (node (lf 6241689613) (lf 14965833736) (lf 6241689613) (lf 6241689613)) (node (lf 16175194319) (lf 1099008064269221996) (lf 16175194319) (lf 16175194319)) (lf 3375457))) (node (node (node (lf 9740061028098481635332) (lf 819747502097350696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342758052) (lf 1116985074618040360) (lf 11342758052) (lf 11342758052)) (node (lf 15101255893) (lf 945860935041040404) (lf 15101255893) (lf 15101255893)) (node (lf 16980599003) (lf 8117369110137863028748) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 136352529055808) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 981897974504865836) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008927827197329564) (lf 1098971775352168490) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 747687705076613156) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 954842291477413904) (lf 3959644179) (lf 3959644179)) (node (lf 16912957596) (lf 1117024657037197376) (lf 16912957596) (lf 16912957596)) (node (lf 6912794663) (lf 120959097602118) (lf 6912794663) (lf 6912794663)) (node (lf 3326265) (lf 945853783786160178) (lf 3326265) (lf 3326265))) (node (node (lf 4362346513) (lf 8265069170114444247064) (lf 4362346513) (lf 4362346513)) (node (lf 1843407) (lf 129749620613128) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 945837291111350280) (lf 16175194349) (lf 16175194349)) (lf 3244397))) (node (node (node (lf 11476885643) (lf 107214061027372) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 1080956277062369320) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133398278219) (lf 105014366699556) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 9002956940865608237068) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946329107) (lf 1117015865977405536) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 1135039055815114796) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450695200) (lf 12818645040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 1062939679261229092) (lf 3482023) (lf 3482023))) (node (node (lf 10478164982626875817996) (lf 9298140877041540218896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 111063493050442) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 115455700910148) (lf 3293509) (lf 3293509))) (node (node (lf 1466531) (lf 6420223628153316507676) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 122604942131212) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 4563795976) (lf 16846315731) (lf 16846315731)) (lf 3539325)))) (node (node (node (node (lf 7158066364012550996100) (lf 981874338628845584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 954848888547180572) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 76972794044428) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 666609713886167052) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1140973579) (lf 107214061174830) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 819750793317302316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 90166933577764) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 1098959680723877908) (lf 1007727) (lf 1007727))) (node (node (lf 954848892909928580) (lf 6715371526736136437776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623145) (lf 954863182198341686) (lf 8120623145) (lf 8120623145)) (node (lf 1990887) (lf 1062947375842844722) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 990885382684278826) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 819738698689380376) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 105013292728328) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 1062970471157170268) (lf 138554573168874) (lf 138554573168874)) (node (lf 3227987) (lf 1062970465587101788) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1543577607) (lf 1008913529116033048) (lf 1543577607) (lf 1543577607)) (node (lf 3288670245) (lf 9298167905236374257692) (lf 3288670245) (lf 3288670245)) (node (lf 14832803989) (lf 122605479002132) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 765688905688498188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 113260637044800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416605713) (lf 954865381221548076) (lf 35737416605713) (lf 35737416605713)) (node (lf 68725718556701) (lf 860285396771553322) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 9002920916466635718676) (lf 2023615) (lf 2023615))) (node (node (lf 1253401) (lf 1116971880478507024) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 1135020364117164096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 14966128708) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 134148203790384) (lf 3326247) (lf 3326247))) (node (node (lf 1826967) (lf 8264961083723387158552) (lf 1826967) (lf 1826967)) (node (lf 1495254454881517580) (lf 111063492804616) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16040911055) (lf 738667307118723080) (lf 16040911055) (lf 16040911055)) (lf 3490145))) (node (node (node (lf 2885787659) (lf 92363473551400) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 9150368779262130241576) (lf 32438747504683) (lf 32438747504683)) (node (lf 2040023) (lf 990873288258060308) (lf 2040023) (lf 2040023)) (node (lf 16846250203) (lf 945832893065232396) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 1008919577168183374) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1089971177395601554) (lf 981901273039798316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 6375899184) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 90164517273636) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 1116971880478670864) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8043735292514105196622) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 6980100166) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 9003001997752602951730) (lf 3522875) (lf 3522875))) (node (node (lf 10805813393) (lf 8265096191712208519192) (lf 10805813393) (lf 10805813393)) (node (lf 15101190289) (lf 134155384815624) (lf 15101190289) (lf 15101190289)) (node (lf 7852679251) (lf 90163174998024) (lf 7852679251) (lf 7852679251)) (lf 3457393))) (node (node (node (lf 1155085) (lf 10939269164) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9150512894450206359592) (lf 26941055082509) (lf 26941055082509)) (node (lf 138003542139091) (lf 1004400584444756004) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 1062926485121990668) (lf 16980599005) (lf 16980599005))) (node (node (lf 5704458261) (lf 5756068777307456864272) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 9150404811357684154414) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 129757338239024) (lf 15101304993) (lf 15101304993)) (node (lf 3260681) (lf 8707773020082839044132) (lf 3260681) (lf 3260681))) (node (node (lf 10537361557) (lf 702645109048705048) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565910645915652) (lf 8855446079352376918102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 1062972121162809418) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 1098999263142838340) (lf 3227975) (lf 3227975))) (node (node (lf 125905424130181) (lf 7822176177757792567324) (lf 125905424130181) (lf 125905424130181)) (node (lf 102158438002440724053245970) (lf 105012756250636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 134148203610120) (lf 68727329415253) (lf 68727329415253)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p27509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f4a7f8c3611fe13fee1bb8ffa9f9b0da47e64fb7899a3eda14ec36905390a8e1b482a2840307c4100420383e2080a1eac4ef07a909a60fa826884db07d4136426b83ea09aa247c4eb091d0e9e1bb83a687430ddc1d0439f86ee0e7a312c1f70c490c1e1b3830686170d9c185430d86ce0c32206c37908190d3e1b2834e844f07cc113422383e6088a114c1f3045109be0fa826e85b707dc16d42df83ee0b7a20ac3790829103e1bc840e844307cc110445589da1152182c36706090c261b3830885c707dc17142dd83ee0b72170c1f705c109c60fa827087470ddc1d143a586ee0e92209c3790825125e2758496892713ac249449189d6124224ac4eb09293ebe1bb8faea1171524801504986f2412281cc1f52071081e2a582069fd707dc7f54fd786ce3f5a38dc7e90e350a7e11082270ab20a7a844c17f0389421e019837e9c2f385c1bf50858a3e18723d4c7c10f51420e02581c4a10316e42ed507f887e046a83ec55b0c9141ee2ca85970a5d41e60b48120a0ef1b1c14c81c4a0eb02e405a801e86ff0dbc1bf507386ce18cc0978308a0e30aec15e895c88230de4208506f8966418a836c36901623f32835c51301393dd62118f749eef10ac2118f76a0d305a405681c4a0cf1b54259905b20cb073c3e181750e471dbc391506383b6413a830c1e1029513ee27084faa0bf16d42d9852ea0bb0d9c0978304a0b713840e784b309ed416682c905b13220c6c4c7505b86660c845315059866a0c7c19889bc96972d145a583ef169d415e1d583b91ce53dfe7658f7f08423e6a535c6ab0d661a52208c5fb0821270e53589c2a0ab3ce474f84211e9510460788410a0a712f42578a3ca0a31b7c7f690470a5d413e27086db09ee3fd41af4b27835206cc0a547478ec21d1a535cb27065e0c645354b2794f20c7459341bf836206fc0a549c39386266418b89d0a09b039c209504b89da13a4239504989d613b420650478ab61564363504583ba052a821c37901ce10427f6c6df1fd941061bc8410a07f1544021856700ae40f63e887018f6a1c0281dc0a3052140e62c2807b04dd40de36586050cd90a861b482a0841307c42a58208a06b14dc2b350338b8216f4297502d83da017c1314e5d9cba40b473083ab1cf540b672e902d07523992818c53706fd40be0f88309045140b61d78e5d9ce239b41da8e5ca05700ec08b4e3b849e08d471d4def9bde37f411b8e189e1b3c3411e8f34a0530d942f685f1069d409e1d883ad1ef940960f6806904c5407e0f8901e8eef1ed43bb50238a961872810c0390401407e01c8208a03b151c347861ca0371a4480cc43d0c3d385e3bc87178ec21c5a709ce131c2e107c7035017820a05d210fc6b90d6a1acc10f830d03760a8a80ac5ad06c60adc051828ea0271b34326858b095219bc2e890118fe21fcc3ee500f8b5a16342e844f989c21b5c27c500d9ffa1b74363500b80d20982804c58f0b162bca103c1f10076081a803c0f10829401637e8772a00700e404e500180e20e823a7c7fb0e9d05ce27084f902e63ffe3dc871d8fe61c723bdc77b0f213ff632a86530a5d08162be85c4813b07c410240998132002404e422583e608927fdc07107453fe60aa847a9fef01c41d24ff58ed61efe3e087be9fe700dc7e3801e9fe319440ad833e9fdf0d943308fed8b661b1a7f5c5fb01e20b7a7f4c5eb0a5e18bc3104fe79f5a3f9602a87ed8e621bf63f686fc9fc71dc43e6837f0c0e159a7f0c19701353f7e1248fac9fbb1bac3b84fdb8d26167a7ecc24304e63eb23ebc7e70fad3f5e31e813b06113f5628d851706860b820fec02f03da09e42a281fc9fa717e433182e08fb3073c0d384f70e4a1fec3db47158fb21c52393c47b034e1eb43f987269fa3110408d4fcf835a06ac15086bb06153f362dc82a08243195c249411b8242002c08d4fcb9f960a0413f8dcc9f9736fc1418de69f930ddc2c2807b07453f1e07180e103893ec61b4829e8fb713bc2e183d48e7f07dc7d846f58dea1cfa3c1c7b50f051dee3fd87da8dd71bac3bd4fc5825e07123e7c77b0fd61f323c7c7e10f1d1d063f587408f430ebc7994131826207123abc6f50ead1bc637887a08efb15441c546ef8dde1f3a3a1c6ef0ef90a6e1b4829a8e771cec3f687428e731fac39c4fc383e208227e0c5530acd3efe0738435023d3ef6067870d8f7a168e3f0870c8273077c0488198826b04d409c801e8b3f168c28a859e9f7704dc099801e9f7304b4095801e9f6f195c0b184928df3028c15980cc86d7164404383c086bf0d7c1b546f78b5a1b5c27180a303b213e43db87bd0df21bdc3d5870d0fbe11ec06583b30ba1189607282de8c3f189428b861e9f6b3ed4193830f064629aa7dacfb5164e0c4453c4fb5862a0cac5314f239e463ed4196831513793ed67918b2706262742791c327061e0c944e14f079c8638fc1428f229c870a0413f82731c853b667168ee504fa3b6271bcf071dce0a0c71b4fb3850a0a0472a4fb181ca17c416f4faf82be058c1d24fab82c2057c7d54fad83d207f27d4c1f30a3e0b5c11448a5914a234c40d82b7113d22967d488a5056620927d5c0e5003e14ac1704843864a0c9c4214fa9856a0b2c4084fa78d621abc7d2c04b009a071270ec037023d36f67d28dbd0046009c70e4dbd9f4a373c0168dbc9f4b009401580311b7d) (q (ReplayFast.packedGroup 6 0x4024577475f82a6073c7f6864f0ebd38ce719828505063b8a719ce51050238ca8bfcf031ea609fc73f517da01216445c5517b827611524c5c49f131545e632690509edb39743f88f6d07723e42077c0ef01d607128bbc58b14b128ee25a84b7093a28ea8bac9af0b1626aa8b9c5910b1e27ca8b8c2831e0128d625a84b7095e28d28b7c0070022026a8b6c36502c20712890cfa9224145ae13c8c76a193097c864516983123f1a8b3c57b04d942a60ed90a892a30c3c4a8512983961b3404291288e1b1c34065512d8dae0764896411381720874150410b8216044c00f5165a1d20332805c4e1024a402c27d5153a2a6059c16d51638a8e18728a3c5c3228d458614d81bb0619454e7f5915305b9457e16e8517203d160e2c1826ea2bb0fac84880bd0b8640e41ea515b81f607240ba5159839e3fb28abc64d0cdd455615b85d0947b12d42608a3ca2a717e42495151879a1e563ca87bca29f0b3c7f8514d81ca0b6a336c4f7206219b28a5c415088941463679050a2930de41bb8490a28f02f415051458026045a8a0c6ab0d5a45023fbc1530c9e1fdc0bb51438dde144289ec213053a0a6c35d913ca283084c89fc2a1227b06ec1855091817a424286dc0050e8903de07b90daa27740c427b51398a2a149431051378a96080a89ac2010406002428a826ca26715247e151318f4e1eea84ad095079944be05280caa1d743ac1bf512d8b5644ae0528710a253162c886512782ba057c00f512584160962891c5ef2085448617e82dea22b1eb43c950158b5a028c3db87bd0e9e168c3ef9015222a032a88fce4f1c8e0ea4725511d8f220f3288dc3ad1e6d18d631a86c6a2330e4488bc5b1079917d62fa86c6851f16c4147511584fa1742889c03b1f8544463778730a21f443c1db83b11e5d443e79983ad1e81443605185ad0e21425684a80caa217168c3de84f4a2131bcc3db84f4a20f00ec0a551058d9e13da881c57b04d544060ed86db09f504c62768130a1ff1f2c3b250fd83ae0afc04390aca1f7043c084801ea1f3084c18581bb1f990d0612f8340a1ef1fd487ac7bf09e543ce14d82a10b7a09ba878c15321df05dc876c71d0f7213d2875c7370ef143a638684faa1cf1d3c38450e583c2435c871c1bb02954386328839108f5437e05583cea1bb198c24b50db829e05d286cc40509b9435e0f080d4a09f0b2c82750d5825e0c22851c5ab2145434e00582dea1a3145c16f50cf8566028c85650cd806e0252856c35f215a032a865c5ad056a42dc3f285d0a177162c36684c102aa19341c8866f217611ea3fbc66f0e471c8c3fb50c982b619441a050c782ee1c7c06550c5825e0c2a861c6cf096a164482850c18a92080a85fc163092942f62d583cca1771d843fa50b983ba04440cc5099a13217422eac16b0cc612522e7c5d50d32173a85bc1cd215d42d685490b38ed642c63df84faa15f1b641af50ad8e1e1daa855c0b11f611d2e1af82890e961da2854c6db06bd429e30c8694a14b02c484950a3814a0f32850c15302ed427e038809aa13b05dc7ff84f6a137195c24a47e58eda1f9284cc4fb212f1efc3f150958f221c22849c5b91f6142462e18fb0a11f16c4148471f8b461c7a83bc6f10ee941c6808866ea0d31e9c2245059824a1122828c4f7207719bc818c7cb0f71409e3bb8728a01f1f143db500b8de61eda7decfbd21191c4606585d10e221f927fcc64d0f693fb636784b909ed3f8e20f8e929e4339447a9827d1e413f662dc829c8ebf0d043af87c2867f1d6419f4fcf81e217ec1704fab800e004c08f49c383e64142400c5411fc51ffe1b490768fb313843ec46f7893a1bda14fc1f3053d05ce0e781728ffb1b3480747fb83ee3eaa3fcc2b920e11fce27590688fe30ecc81347eb805240c23f4c6551fd91f9e1b1903a8fc341644e147c18ae6402a3dac4e31ff11ebe0d78fce8efb0dc43be476f8a723f62147c363051d098e0f6826284c307b4130439986e60e6237cc1d70df10e1e1b88386871b0dc41c6421183d60842107c1eb041d0a461b1829085270d8c14943ff86ea0ffa1c4c37107110e2e1b8838a87f70dd41fd440386ea100a1fec37507f911ee271847a879b139c1e647258ede1c923b6c76f0ed91d7e3b7875e8e231dbc38841a78f82069a390c7c10e411e5e3e087968ec31f043d7470f8f821c3a39bc7610e6d1c0e3b08702800b1ed400247078f6a1c1a3d1c7b50f451f7e3f087de8f2b1f843ca47538fc21d4a3a5c7e10e95037e3f480de8f4b1fa43d247a78fd21e9a3e5c7f30fe11eb63f987ac8f1b1fcc3c6475b8fe61d6a3a4c7f30e911f163fd87c48de71fec37947ab8ff61eaa3c8c7fb0f211d663fd87588f671f9c3d947878fce1e1a396c7eb0e591ba63f586e88f371fac3cd46a78ffe1a9a3e4c7fd0d4d1f1e40086a68f8b1fe435345118f8e1442396c7c50a211cae3e585108e531f2428841a78e56069a392c72d034d1c4e39481a68de71c940d340df8e26037a002c6f300091bb637680048dd31ba4002433d86c20cf219fc361067d0d061b0834088931394224444b89ca112a1e5c4e707950f3e27383ce88030dd420044f789c213da279c4e109e513d627084f4a0f313ac83c412189d60482826c379209940860f89020a11b076427c50258ae64092800c3772001401e2fd90069fef0ddc7fb4fd383ee) (ReplayFast.packedGroup 6 0x2cba658c5791ff5321e2a3868d0c352e4623e840c83df2e440f74bd588821a3c30f4bc986ce3c8a5e1c04300ad2efe3218bda9757149430e4b918f8e2e445d58c7c977317bc073843b20812eae1b282e9232e32a25c8c2f305ca2e425d1cbe1186e30ec062805f01192e463e38d230bc70d948cb41ef83de1f1c2f18b91193a2e5e1768d1897231f1c5c882e918f92e463e3836706d20bb401a8d0d1a3a2e44110822b172e3eb41408cda8bc732041aec2ed1a0d07be0f785e306b91f5e021814300ad178e1b2836706d2178c39587c718fa347401a87d70a3a2e44110822b172e3eb413d91b8972f08ac2a887310dde15942e58cda97231f5c28e803506ca0da40088271176232fc12485c904f63eb23ebc03506ca0d9c1b48223045208ac0088bb10b923eb413d91ba8f8f0d941b3836905ba0b6c28f8733802608a2395c36506ce351c8d48d068bc70d941b38d0d235235a21aec36506ce36c48d48d1883df07bc69d835d179d161e037827086bb35740218c9d006a36ac1b3836919ee09041408fad0e5e1cd4375870100aa030406283b5075630746cc8d7700e20d741148007032e02521aec51d0a9e3fec1e2838a83df0d742f18bb317aa0eac5df8b9703de15c45d541ef87562efc0f785dd0bd20d9c1b485870456088411180110a3a2f0c1d2847d076a2f222c3cb97006a0d9c1b48bab178609ec7d687350eee0dfc1da83b9082e2f243e38b9883df0eac01a836f0bce07bc1b285110e561d0c39b873304563eb413d858720722eaa399c36706d20884111803d002214745dc8bbf07460f143be45e78aa22ee22c3c6b906ca1b0c1b383690bce14742c38229002209a22f3c36506d20a0413d826b1975178e5d1835d83de0d941b3836906ba08ac1248221044632046438ca9194600f4008851d0a3e153c1b7827118ea15c41d58c8d07460f143be8743172214421aec5e706ba34946438d630bc60eac6a645e3806a2e5c663827b1f5a1cd439987310e021ddc3eb86ef06fe0ed46ab85e30b96338a2f1c417172e331c2b881bd06ce1afc1b485650ad6164c2a786410cca08a401e8057027e13f423984d508fa11521aec35d1902328c1d58c8d0aa20dc40f78b9718ea15c42f187290bba2e462f48c9106ce0da41da83b9192e2f9c21b87c788fa01c420983a50026147411445e3972e31d42b880290aa2010c1b881ef0f061c043bb877d071a015c1bf83c5088e04fc20b83b5236e325c23e84fd192211cc2f486410e5a1f348cc45c980520ee41d585c886bb1544021837103de1ae436181c106ba06dc01387c71722350465885e30e5e1cd43988cc10dd61c043778b97071a01542b283d51a56111c06085c70ade1cb41f585dd0bd2119427e8d31092a1032658c3651f5a0bac6238353050a06445ff47c7804e154402183710f8e1fac3b887790ee61bac38187370dde1df402b80551f5a15942b381d1014a021c369858f0b56302e16187108f8f009c1b287c718160ee41d585c91f5a0bac13d8c3717da2fba2e4c55100861cbc39a87310dd61c04377877d00ae01542b281d1014a172c2e490949817105c01385510086334460586eb071a111c65887350e621c0437780570ace04fc320847309fa367c213841918d2448c6c74cb186ca07f41758c2317da31a2605c0270aa2010c37d87cd00ae0cb42b347c78f8e2e5c6bd83ad196a308a5cbc36506d2161403d82708f8f0ee41d587c700de01ec60547c786ca0da413447a98b9615922f3c36506ba0da46a38d69172e32a46db836f006a178c66a83b9075630a46c080711961178e2a8804303de15c413d8fad0e5e1cd439886eb0e5a1c04377877d071a17a42f385e300ae15942b385ab23061b4c3d487c6a287450c2b35111a22215928dec5710e591bde0ad86510ded1fb63f68faca37709a465f51b984d632fa8dbc36706d246d61cf83a1236714740088228a36315e47fb43878aa20e1a8d7c47d1fed46ae0218004a34b0d9c1b48afb064226c28cec36506ce32de07885fb05c532d61b28369233932be1b38c7395a20c6455d4c3586ca0da48814bed83220d4a5d4d1a5235630d463991ad17521ae41b286b1203e0d4c2a581970d292ea665791ab196e1b0c0e086b1035e2fb41418ba901aa32d42ed80c50b9624f28d6c36506a946ae1b28355186a467c63951a98be20b728cfd1a706ca06bc0db8693233d469e2a4901ea34b46941b28352a34b46941b28c3518e600ec35c86b11f8615240ca869506a9469661a8c73234700ec1044cb18b0a09c261acc3505ca32c28d0c1931c39467e0cc8352a33b01bc134519b8aa2010c1c651998aa240d265cc0e7023930d61b2836705ba45342f88c3505ee32e28cbc68f06a941362f7904ca2ab16b48aa47c586c2193c3e250ad8db2075c16590aca32b07d40f9829ca3270de446088c71196230c7c5c3ef0722128c7c545f98dc6176a2fac5f90be94646327866e8def0adc37b518f810a072c0bb51178156445a8c6c6ab0d76176a23dc7bf0ec213dc0cd847aa2a30764052915109f5462e0b58663092519b6367866ca31302b4057801e810302040a88176a30f1b3c24f84f69f4f1ab47d382a0a25f07648975185897205da8c1c1250c5211228c0cf531c3209047814ee3848a3b8a8bec54506fd40c681886729fe701bc0fa8ff2a01301bc04d4feda2fa))) (q (q (ReplayFast.packedGroup 6 0x401a691cd23045643045f5824317ed34960ca84d89a4714dc6c08d7b0ee6348c3778c1b1a4a363c5f286410c8630b480e85f105ce2ff26cac7730dde1de438187710dd615441c580430aca01542d582c303a244aa6c7c43f1ab936262a491129b0335ec6918c1b1aba105c21f837f00662f926bdc4eb09de358e2bc839e9abb13a4275869309a934968cc8c089a470ea41db8c0e9a3b1b3c3394d13a21e447a4c5c1f303e2094a4c1c983131626122f3c0ef0bcd335612787a8995f32bc17682ef1b9d32be6e982f71bc132a62bc8d5c9947195c2474c978af61682648c57b0b3932362bc83a298fb16141d24c7589aa31be26e8c5d82c6125a620c34305c10e2e2a88043071530be2b8827d205930a62a8856697f318f48bd4bef805a009c6e24bed823e2f8600a809a97330b945fc435786ca06541ab47758eea07ac5f0877518de07ac5cc85e317d92e665cc8bed985230ba5cccb9917de2fb46208c5c98df1dd40f58d0705d6311a634c015012d2f865fc82eb17c131061da8c68985f310417b8d2298530bb41758c6e97df31a41758d1c97db0bac1da8d1297330d940cb83578d220d5a59bc5470c452c3e86d90248eeb07ac63e8c8117ce0d941aa83530322065c6178b0f19461a3c3ba4b0f876a325a3bac2ef19511b16348861e8a8711dc200427186ca2fb20f5c54303d609c45f345878eea0dfa138d19d06ca0d9c1b482db229a0b7400a85250be209c463a83551922320461784210d720d9436286b106d20d4c0cb8fb7192e111434a91b1191a11dc59b8b0f04be2b7a0f5c36506ce34ec16e851703d6407c61441eb86ca0d9c16e851719c607ac80f8be083d70d941b382db05ba145c2928369002a09c42ee8caf0b0e07ac80f8bfe83d710ac80f836f03de07ac5f78571173230743f58553204d32be6578c2306ca0d9c8af4caf99c61caa62bc739041d1cae1b2919f06a9161e2a185870a8214ec6408bff234e35022c3c5431a4a14f469d8ca91852469c6db4543859a161c2a285430e55161e66a8ce3195e161c62b8d3b1851315e6578ce319aa161c17b8be08b0f161c17b8d3b1b6130de0088096973f002c00a80948b0f0d941b382dd233a315c69d8c6f083e30ec2928587186e00d40f7822d04e62e7a6aec6930b4134ee1b2836723513496166872a99c70d941b3914c8b0f0d941b4858699ab0d941b3914d195e46741b2836719aa315c671841f235231ba671c03506ca0d9c1b482db05ba00542928271186e0dfc3bc87370ede30ea66accaf006a07bc2a9919d06ca0d9c1b482f705b60b7406b80150bba14942f88271185233546ca842119c61dbc6804ce386de07bc0f5872f0f361cb420085710ae611d46db91b11b0132be166836506ce453439582f7188d31361428fac980b0aa415f8b0897b715442b24bcf8bde41025e4c31912612ec60c8809a975340141bf4ba3806a2e7e8758fac8f8f00a41bf900500a9153e0ca811e83df2ea42a781ee8bcf10cc820454f9792363c84a87c70456153c6928bb30086179c3e88701173e008401d80570286311a5cfccc119ba1b0c35886bf0412351c32486431f8615246a085db0b9609dc57a45e79a4a15441158d8f0ace190c6a3854b1af5153e5e787c70bce153c014822b06ce0da45d18bb1173e015c02c803d018a08a46028513203d2e7e35883670d7e2e7a5d8c6b10d7e010c5e18055176208243244bb1827e0d9c5d88caf177f0c841998ab097630da415f82a9234a2c2a5d1c0290d620d9c35f8ce317862e7e09f82090c923c8a2a7c0290f8e08ac84a836706d2001c01d803903fe08a42a78d630c8240d43e88707173e2ec40428087018a2e8c3eb8ce297632f843eb8c04973f015402c8043028631323e3c36706d208840038d3a8bcf179c2a58fc300762e7c3e382e71761179e0de86b1035e0d9c35f864917b62efc6ae8da50bce34ec11590350fa21ddc1bf842b1b11369601080331b132e7c7e1851705c60ba45d84d3b86ce0da48358222979f1c0c3e98bcf004200a42f38209177e40d41268bac979f1c0c3e9877906fe2f3c38187d31a75358e0de81af06ce358a69dc1bd035e0d9c69d86411ac73f0c6aed1071e4534ee891822b06ce0da481a854f19e308a40038fc2979f105c0de86b1035e0d9c35f83690a26152c2a48223045208ac0ff80130c923c8c0a5811f179e34ec1dc8db719e2358a69dcc05185233c63219198979f06f40d783671e46052c0c98d3b076a2f3c6784d3b9b6e10946cf4bcf876a172c6d286430ad52f266c7836706d234ec5e78029232e36ac5e4870323661de4289854b06fe088c6d884250856107c1dc81ff1b32318c6c48c1d032e3efa5e4cd5d179e010c01486b106ce1afc1b491b90a26152c111822b00ae192409f8bc8a37335745e780430052448c11580570286444c6315197a12a33342a49196a36f14742d051b3a12a33348cbcfc319ee2f3c0de81c1035e00ec01c8c630296307406a814304ea0314481512386ce0da41108007013942561b2836706d209ac8d982689b1f363c69d853d1b5615042f18db09b1f14c429b85351af73f0c395803b05ce311a0f7c1ef1af614e429b8c809af734ec2a28c9c83df07bc5d44d6994860acc5244d578a3a16626a6c4fd07d534362a3861b19a314942cc42e386ca0d9c07282e2998f171c2b24cbf862e) (ReplayFast.packedGroup 6 0x15b41cf49839c2e1c9c016872f0e4a2f624bac015022d0ce61ba87410e5a40b42f485df067234840318dba80b7016c1dc8ce092e315c43a0872d185e17a42ef83391a16018c6a547a983fa385c02d8cbc8e4f0a1413c8cd28e0f35ec0fe405b83fa35ec02287270e621bbc121853903fa016c1e487a918d9016e02d870711cf0ee41dd8d388e0f368c1db8d4480b71b0435785db008a10fc39387350e0e09fc01684e909d613bc1d084d700b605b404688e581820faa46ec43f21b51c9e016853904fe090c7d643ff89da13ac39341fd91ba0ffc86d81fc91bb07f421f83fe8f33154c020823d041d1c9e4b4897507de25c2392c5391fbd1c6629c8fac8de7065427484eb088633e22f2c57b04dd137e21c8d8e88f3154464543ff98aa0eb462543c98aa231420fec1fd076e0f221fbc5370492159a1e4c3b11a5d0e9e2a88d28872f13a427787c70aca0e1606085c707d507f60fe8d74870315446ad41fd875a34e20acc57b0b35050684b85d080cf090c61f40638be2018607282e080bb151c3478c96808b276c022843d2365011669f89db1b4a363427484eb008a378420c8c671b3a1a44692404593b601740228033006a43fc633405d93b614c429e8daf0d1e374c31140478d1e188a022c9db1b4a36344c1813f06fe1de439b804501ae036c06e8c671a3617c4170811d006e00ec6108bd3194246dc0fe89e4808b0dfc3b883971ac2276c2768da51b1a0dd427584ef008a2d7c4728b6b014e0e0c374804709d613b45b58983024a13bc5af81d5172a137c392879920161a641ca83cc808f13ac277805d00ce465c610404586fe1dc46b089db1b4a3634022804708f241aa023c983072e07544ed84e909da04fc2398da51b1a2e5426f804708ee0f2427a87b717a605043794047930607543cd86eb13b636946c68375172a137c6bc8e17199e07b4053806107fe142c2ee85e9071a346c03185e5008e1c9a031c9db09da126424f84a116de28b4309835105c20394875406186ea0fd41c0404593060114633814317a501164ed8da51b1a13bc2768b5d07ea260c09288dd06fe1dc41cb8d6103aa0dd45ca84df09d603d4030804500860e140a2872d0e3215b437984792009018607a898309de13b45ae812511ba0dfc3b8839703aa276c6d28d8d06ea2e5426f86e902b20e9c0a287190de6018c03089a71af10e9e27784ed16ba260c0ea89db172a46dc3e3809f20161b6c59c439793b613a42768da51b1a0dd427584ef16e22db45b088e707ee0fd46b0838189d613bc1c183810dd21cb402d83970ada0e9c6bc49db89d213ac6da8d3f200e276c6bc8daf07520eb46ce8c21237e135c0c99106a37f34fc8038d79075a30844ed8daf1b6a46fc883d10718cd46fe69f90071af20ea421f8d9c934f385c6674983934e35e44c183ab1a7d46ee2f880e5188146e621a8d8ea36f08ac1228207194144ae28991b6a20f0bdc8834983930636bc8958d5d1b3946ce8958d9c9b6f13a42758db6a257269c6bc83a91a7d260e2358982a21f1a3421e910ea23f13b427584ef07420e7c00a85250829269e27584ef134e4004610510f89d213ac26a4e1789d613bc03d8585074d33e634884d893d317c417049a7934e35ec6d749a7877234fa4c1c4eb130613a44d3866509b605b426a8417087e10c421e8c671a7e36346da80330a82036c70b810693cb0d0c66749a7934e36bc69f89dba00e0eac6bc40a98d3213da053c0a701521ba24d3c4eb09de35ec6bc89a713d20e444ed49a78d26260e27484eb1b3a447c8958d9d134e27946ce84e909d6447c4c1910f19f236bc8d9819118ce45ec650827b05d6333c1a18d1aa36706c40dc8c2103320a1487fd1a3194133e66ce84e909d6447c4c189e5221e46cc65091b919f119ae87f866aa37309fc1398c21199e06441a18c6705d6346a8d9c1b10372467e6c491a70331443e67c919f1b5e443c667827504e6441c610519f85020a0c6508c2122f7152c80f510f8a8e15ec137800900de3f0c610827f194127966ce84e909d6447c4c18db513ca319c0c88c2122f6199c6d78d891942443c8cf51a586860d528cfcd9d22f6269e27484eb134e127c4d4517b9b3a13a4275911f225727a424e89ee93cb06c46ce84e909d6447c4c181b901ea06646da842905ee0bbc6508d1b234e45ec6d78667088a279288fcd9d0d6e070c35781b10372447c633912b1942467c34a91a71842066467c80d517a605bc06288fea33f44ac6508d9d0d1e152c6d7901f077630828cbd0011af144ae6ce91970d1e44ac6d75197a23e319c17b8db4a2f713b42758d80a2570ed469f511fa23e3f4488f912b194236d48bd8c21006e045c07282ed1a3545ee88f912b19423674274917b232e128488789a8a32f13ac88789a6a2f7443c4be515f86860d4a895c6b70d5e3624891d1a30d29447e0c88c211b3a0edc69f510f84fe33e24c1c983221e279c25c89e8a21f128425689eea20f469c65050eb836206e46338199203e43aa147c0ab051d43ae1788ca0a1b713ac274819509ad41ae6bc900789d613bc8008d7b18420ee46d75005873e35e26f0c42b084236d46d28d8c8ba7425c2e94d958ef21c0c6ca4dd38a4a16826cacd951785373e146820e9a47348c6104db78d1a13526c7c4ed09d6363a6d5c0e5205536962f790489b1f039c2074d8186f2)) (q (ReplayFast.packedGroup 6 0x52a287c15508f114360e7817488f3073c0bb43ff839a42821cbcd851c2e33621bac0db0a85041e1ba83971a8a0fd41ba810705e232121cbc375020e321401f8bb70a1e3382083c1fd037e152c1cb8375011a036469a80db176e00940a187d70dfe1c54083901f180605bc69c843d0f050e5e1ba8bb7049e33821bac3750a1a0e5c1ff80d90a6e00a423c805b00ce0fd45f58c270b923eb4172827b17fa46ec5f844798052036429b81bf17521f5a1ffcb9d174e0bc402d43978a1a0e5c1ba80d90a6e00fc0fe81bf0066036c1bf87790ee61c5c38186ef0fae159c5ce864120361ea40b7832d020d0e5e1ba808d1826016c01580d90a6e06fc1bf87790e060e5c1288bc6872f00ac3eb8bc686eb03641ff8375006606fc0468479178e14dc1bf87730dde00fc021824f072d11e60468cee86eb07f403391b906ea32521ffc4790de60ffc03383f50882329c172856f1a410ffe3798479111a0ffc3ea8ca687ff1bcc1ff88e7221e326a473c4eb23620ea464743ff88f21bcc1ff888d806614dc0df837f0ee61bbc03f803f0ace159432085c70fb2036401f8537006606fc1bf87730dde159c2b286d30ef21cdc6538fad1b2a2f623ecc547203a1a3c66847d5848633fa379c47901b214dc0fe81bf00660dfc3bc87030072152c04e91a704561f5c5ec447988f21436128824d175d11e606c8537007e11e40fe81bf00660dfc3bc87730e061bbc2b285cb0fae2eba23cc0d90a6e00fc23c850d00ce00cc1bf87730dde15942e582f118f5143637983b50a191bce2208537007e00d41bf87790ee61c0c39b86ef1f5a159c1408641209604fc5e18bae88f3105c0df841900ce00dc28686f305ca11e468b450d8de6326a0dfc1bf082e03d428641bf8faa105c06c8da51a6a14dc01980f5037e2f1a3eac41701b2108420e84231a9634e43c1c7830a6636dc6a24783976e009407a81bf837e412c12881430c8240fa39ac7830e691ea65e686bd804a1f5a286c6af09d213b435e81bf0c9211ca06cc50d191607f406c82f51ad90366694836f0f52105c5de87eb0ef21c5c2868c8b03fa00942a5843d1ab6050c06c810702de407c60447a98a1a322c0fe87a90faa34a23d4cd2906de2ef43f587730dde00fc27484ed0f5211cc3209035049e33923d4c50d191607f407a81be8a1b14341798d6c8a1f009c29c8cd505021f4c39b87248a1b0bc402d806718121104446447983220e9e072811e81b3036c06c83a71aaa17ec68743a789da13ac06b80db082a35521c0c1912199029e3b8837e807f15445de85510f5235b401f8067088211e201fc5510f5235b41d380290a06142c07a8143037e00fc20b843d08660dfc1c08d550ee21de406d879b0e2e10042558106807f050c2a887a91ada09441d380291726140c286850f09d213ac2778da520963554320842101b60dfc4ef89d513ba1dc43bc8773014e1c5c38186ef020e015c2b58155094200fc36b87d888f3154402d81fd00ce302423c888d85ca15bc68747a985e60bd43d447d5885610846b68da51aa91ea60fe84788e4f1ce437d4707806e064408b46b78a4a145c2d045e180de09b21bac37508820b94688856f81ca137e0c88e1c87ff090c1248bae87eb019c02d857107ea11c40c88fd087eb2f5403343c98e061e121bac43b1b1d019e0fe805b008a2f94619837518da0f2429c8c4b006a0fd43b986ef0ef21cdc2a3806718721dbc61f43f589d646c462a837f0752105c6db8c60879331c41fa84eb00b62f941ba8c6d236231541b9804503fa30cc29c81e90792312c01a84df0a2a145c2b7837f0ee20ffc396456f882e107c8248c5a89bf30cc01a8c7107ea13ac8d88c550a72137c1bf83a9082e357463044df89d646c462a83730a7207a41e487710ee61cb437785731872019e29c83c90af6019c663859c87ff15cc61c806f04de0bb41a18c4486eb016c5f284eb09de0dd41d58c4a86eb400462a41fd83fa0dd41ff91a718d90ffe0fe8c4b03fa13bc1ba84eb20020eac62a43f589da13ac2ef85e118b6360462243f1887e135a0fec1fd06ea064c27484eb09ae10fc0fe437583fa016c1ba8be4871b03942a7438583b23ef21bacc090ae2309c02286c10d5e176c5fb85cb0aa214cc26f8c1306ea070c27681b109d62e7406a804319aa1f34375838d07e20e1421f8bf116960ffc70b82bf181e15bc446872c87e3137c60984eb0bbe30b41fa83f108862dca2b8cd2318050e160f68533237907f635b86af03fa0e14891838503fa016c2b891a30e4e1c1c61647278e4e199c3838c268e4f306c383c19106b51c1607290d12225164e16f834e8ae30e140fe86c10d5e176c01d804509d21af427582090c9215c42c98d050c862e3424e8b888b27164c2e58dbb0c862be41608b5a8b2715c427484eb170e12745c545719b4633d46d485cb0c862e3a1c2c1fd00b613ac2778be518da318480083af18a907f602d8d89234e2f92046c4331b49016e0fe8d7b00b602341dc8c4a86730ee4642408d808a016c0fe88e709be14cc70b84e909d613bc1dc8cc5074e34d40f6805f04fa15c421f837512e21c143ea84d509ae2edc332816d0046164c1c2808c80b707f4636805b194e13ac277839f0a2a444a02dc1fd008a1c1c3d4805b18da1c9c19c911f1b251c9e2a88d668673260c70b87270a7207a427584ef0672) (ReplayFast.packedGroup 6 0xc4c4c84e359c560ae419a89ce9c57265c1998a769bdf01341134cd1932e29dc18c8a6898f731ec15c82bd16ad30166028cd09bd316445f84d939df63a1c1778eea9aeb01b46f74c4580e2025a54dc979057e2d5a546c997153631145498a8d125307545f847f992521fe416082c3124128b651682c105560af452d4cd982d60d3a52eccd91dfe3bdc1d48f00945b28b453b82a714b9348674485cb1d15334676d82751c69331e05a8d74980b0a0c13b8e2a961332bc6f4495d836a331c14d4345868a0b824a3cc0512ba0a9c4a34a2d85720a94584492999a21fe449444a781f6129a4edceaf13b63b3a03ec07d1b26096c52a824d1a422bd2126c6ad0d7628b41264ecd8daa075427d4ea5a2da02446bc4d9380fa364a751cd8f15760c3c5684e3386520c945244d9384b6092c6c94e1b86260c945584d938592358405886c10d5a1aec5248327064a0c3c6918da51b26192430981e1025e0d548b6835a8e771b0c35a86c10d5a260c39d82269c2f064404c4def8306024a39dc0071b75083e39d820e9bc3429c5264dbb80da060c04d4db793420ad44ce4daf82a611e269fcd3f15a1355618d899e9a7f0ad4556424b84960932663c34900ee43ca473c34904dd01f66aa807d0a9634fc6d78db7065a239c19382991341239e28a85130d861aec1938d8f198e2684862812f21aa0d4c0f08213068a239c2e24db7a042358405880d503c20cb46d24daf8a961aec35686491a462b440ff82b5155a02c46db89ad1b5e435a6dbc6bb0d5a19246dac32515a136be28b8d0f04b136964c682c71341367619983351491364e55882c7148934fe2a586bb0d5a192469f8d93065a363c8628d669b27345c35d86ad0c9234fc16482131b1f0c541938ab09b1b065408d4d7983763ee46bac06f053535b62378acc998f065c3798cc69acf268416589029ac3358415a82c71485358652482b115450a660f08ce480fb152c35686bb0532192403e8d5d95ea0c9c5674d2186622b3a03ec54b0d763e8c28c85170a2a144c6ae81ff1a420ba417a8f611d9a0394030918905be3f541a28d61169644f400f85c507a201f26b0c6b50d5a06441ad8e1d087e1a52690c54b1f461aec35686491a7e0c9c6904d5d840200ec17a8ecc85330a646aacacf0a961aec3568649064e2bd2672cce51a9b06ec06a4d1ba07a015214cc6bb0a961ab432482990a2a144c68d8d4d18b60964356854b0d761924058821321ae3c8a6a6cd230ac234961938a489a37152c14c85170a2a144c01c902104b2316c687c6b50d5a084c14b8d0f0d2a065c1a98d1b0135348e56882c714ad133e2e183ea8533152c35d86ad0c92345c2e18d230592145c2678213052e0a646a68d249a7f2b44165893e9a4b1b0c35a86c10de60d541ad8161069e0b7c8b480e9208a3c8a691c54b204200e428b82590d6a1ab468b8213052e343c34a819701260d4c68dc01500da164a687c2970d6a1b0435686bb06aa0d6c0b0818b1a361ffa3cccae70c0a2b92267c6b50d5a345c14585c30f323484165893f0c0a181c68784cf126d348668b85c30d6a1ab456886050c0e343c56384cf8d2a133c1f54d1b989a0d3a68bcd17056e0ad449a4d1795460b2c4974d11832e0262687cad305962502682c4a907223e4267fc60b158d33e61278dee8f333e1478c8e811c3608dc062879899df084c8624a1181fe2842672c5150a261b0c62a80d511ce02c42e24cd999b23bcc1d78ef099b30eac1da8efc99ab036c3744cd382d6125a668c2bf057629da164c2c9126a0b1c48d42c985920b2c5244ccf959e331e2c58ad2997b02c414d4ca18f7a1f7c2e64c9585662aaa645c2c105562c2a63dca99058229e2636c06f012d319e50682b5141d2be6305860715f1316e1ed85c498ab06a40da80d498a33e147cb83ad1d01313607482de8f3300a4393c0410f321c9c02a4c4b94aa31162c88a9a987f0f447fd48018a2a144c4004c398582281a617c03b040130b60ef80d498430b145674c13856e1592400c297044a004413645e786de2002046c08d0bcd302615b910c97fb0b0c80a4b9983d62e625fbc53319a9172629e85c897e3127c8bc4bef809a44825f2ce3322fd2f660e7918497ab1b648654bd383ae433a446c1cf11191c360ec870c8a1f12842874bc7805a31321bac41d06e92ef629b9086975f02e47d34ba7815644620adc15b21c12e760ec904e8ffb0aac3fe4b4b826e2d2a392c0270e492e5601a8bee8fd70dbc3f547c183da1f025c9c43b20992e3e2758fb697170d545c4c35b02c20d3a126c23f049a37922a7c03b0a9d2e1e7e3811e96df132c5b74b7380de01ac7d843cf89ee1e541e74b6f880a2d7a5b6c6d70b1640c48ac4b6b802a002c069818d01292d7e0b1849296bb06cc0d58198969708641854a2d8c92152c4f2c24b04a23b8a1e5c0a5079527760ef80af0389276e212842b1d8d27564ea82ed05d63ada4eacea305ee3d6a4d3c9a71ec60bdc75249a785da0bac7674983a08e089c096908292e317d417048e789de02cc0e247a983661ea2446c4a109ed1f5e3eb810501f627223ebc97f01fe287a253c3ef094e3b023eac5bb0a5d1c3615b80a30e1a42323d4c1df033204e40478fb88f07163436685d08e2f0b0485b471580f212141d246ff80de09ba379c6ad0d6a1a522b7c1dd21ca024404785439f72)))) (q (q (q (ReplayFast.packedGroup 6 0x4040634d698daa164430284b50ce5348e36a84fa82f71eec3d2842c8203010c0bd80f702021ba437d8bc29a2f1bf4672c54b04b5331e30986fc992b074407d8eea98430b1448e8a5b94b60ae4152894294b724d4156892e923b0b1448d891d054e2482162ca5b05760b141578aa294b735a415f82a914b52cee34a849909e92c2609d830c955703ec04590ed02f52946043890e949744ec68e4a47998e43ca519c0fb01fe28ca508c0fb142127d683284f6934f1b5454c4561934e32542b08f0492172754021919b07930f2402a421d843a2c2242ac08b10a9158617782f71dd90ffe3038f7e849b242c15f89ce81d7251c68b40319b260b241f28d930062151c35686bb13ea291c2b089f50572364c1ff803115560b24058859f1526151c28d8a4b03c2339403f817701d6281a0bbc6db03b61b0c36084b709ee1ee438e8177029a3f141264a4b85721ab435d8e2b148f192463d49f58062151c35686bb0c920ffc6c98a550ac20cc457a45619b260b241f280310ac2151c37ec6bb0d5a19222b0c3ff16a2364c5678c7b0daa2aac16480310a2a167c37e81e119ca30fc03f85c31676146c35a856101d628922b0c589039e12dc27b87b90e3a1e346d783c1166a0e442b08b4e8dfb0ffc6c98acf1c6a31ea376c05508f31bf437643ff8062151c35686bb0c92364c16483e51556170c018851b0a2a1ad423c82c1058e1b646918a4b14a6167c6ce8da503c2339403f8c3f07fe03ac4fa43ff83b6162425b84f70f721c743c683ff0782291c1c88a510ac305ac61044799b260b2455580310ac20af463d85c307ca29d4369859f14da162428b85150d6a11e44c881e108c211ac6728a6f00fe30fc25784f30f721e341e0839114e61a4c5b6c495091e059c82044798b8629b4058851b0a321ad419081d514c633543dc871d0f1a11e44fd81df19ca0576048808f02b911e62c4808b096e0f041c7839114e630840a684788ac3364c16483e5155600c42c48a491a462b342b0859f0a3616945b681c7039e33940758a0e9b2700c46b0c54904b5346e4a782bf1649335636b84fa995f1b5c2794c95934e3a224eac9d51b25308634984949557308449ec9471a2e24f464a8ace83f707ec5168d61159e0ab45554c5b81f605e262bc9a1133a0ad44d549b7936e0aac16089b0936f273c15389b6984314542898c5a97cb010c5eccd1b17b52db636b8ca109f500c628d803095cf12d45734a8d99aa1cba2a1c51b0a32150a527cacd12530ad4554480195460ccc4ce47a9804e1c940218fe48e4f04ec1854345887e363214ccc570e5d01f623783ea806300c403e81f904b508fe7c98e7f075a3e02116c0ed068900c601882c900fa08fc1408e4304fe200471e8a2d051607e45f2822d018207e47e580270e4d08fe03e823f059200c414c838394920c944c641fb945a358452a403185920f94018807d03f601f40188a2d0f5224a403f8a771526281c0ed86db096e0e0c27b49298b8601fc0fc85150d6a0b0415e8a7513f61b5c0e78ffb096e13dc3dc871d0a1e05dc539814d092a15342fe869116da29ea3d4c2c9006228b405885c300fa0a0428c85150d861ad436081df1ff603ac0c181970322071424a87a9125208fc546492985820af453a899114f624a45394855839e12dc0a9909c843b07e46578ddb05d63802018c07d047e00c20a7c5cd21ea1f8a018c2c900fa29541f28a490db201fc52981db0062053c4fa8de1043a0e0e3dc871d05e205e20a7cd6101d702c428c85130d861b040ef808f012205740c18351038a37bc87940319ac2170c5258a531492076c36c885500fe07e40f485310d6a169452c80eb13ea12e48ac8c210f6e1ee401887910e3a3eb42878bd90e5e29440d1814d029e05441e783cd0dd20e3c1c18497092a436452740eb9ac2170c5258a4903b602c436c807f0a32145c28a86c30d6a1b040ef808f01223fec2c584b509ee1ee43c683c1072229442a68163092e071424a80eb086e04d4820417982f2066c0bd4de18d6a1ab424c84b31bc1087627b821d09661864526421d89ee456424c86f314b1057636186c11f7645b40e290f302ba087400f4eeb810a3082771c10520cd308625c91591ffe05ea164c7f905922954610893c9d170b04161895699a30b04161895e8f5f33441608e86849b29dc18d8a6880fb01f412687af04b21ab435d825b0a9619247458ce503c2257476dc2131e453a2e4a382131af335e474582bf061e253a745cb57062a2c926bcc2c11a430b0c687c94b062a257a3d7c7f919ca07845168d0f180a20043d78e8a9a1f1fe467281e10d5a1aec2a5864918f638d416082bd065a2642599cb33065a0c544e04b3396660c4c4f8424d80fa093412c85170a2a144c12d854b0072343c2e283db128f251c16082c30556250a4aecd2105820aac4ae4d2199160a9c1938b1a9917273c1968b5692bb322c39dc32d1361093603e8a2d0ff2144c35a86c10d5a1aec81080d3049a257439d812f02961ffc4cbc0371b7525762e185151ff60f9405885190a2e1b0c35a86c112ba04c40e28d7901221534235808d092e135c52e424d8ff2034c51680b10b86348471a8c7b049a265c1928a769a4314547fd86c30d820b0415e89910b1e379c0a18d2103223f1c01b8a5d0a9a10f408c4e8b9d161f841268cd09d170b0415e8e8794c6) (ReplayFast.packedGroup 6 0x5e64a18e33149e075436b84fb0f721f2c775860b0962162c68e40f781ee05462348b1c81ef250c6338a4f03aa1b5c6f085a50d7638cc07e84b320b61eec3db87b90e361d3c3c8871d064a0c4c7cb8745154621f44408f610a1a05e407b81a30342054403f8145004603540dd80b306162b1410590df222e0a4c0218b0e8e8b06ac36b905b0f721c743db87910e9e1eec38d84b301fa07544a180310d861ad436086ad0b4a1aec1928313154621fc441887d11023d84184830b0416411c7cb8e4305ae14bc2dd8ac50156437c88b82930a1a05e407b8069204a06843a28145004646aa7cbc153202d3d8654f82b515613c6601b81169e0b15d42cd4ef383e607dc18347c98f5a1f22778d18903893bae56982b5155d390e55e82b515412c764a18b1d1a7d283615a8a0c9c672a9415a8ac69c3715d42ce47d58b8e07ea2dfc5bf0fa937864a180eb8b8e03aa6d2c325159d35b62038b5e9a2f0c944d44cc786362ada55dcabb15e131be058821304aa407c7e180d5001206ac87982d706192aee1998acc9287250c6378abb198e11c45df8cd3861e267a663c47113412aee6378cc7061e331c4a18cd3064e2aea669c6bb19de38ac4d64cc78d76250c4d08ad119de0c545584c6f98de386a64ac313156131ce43f88830a5d31be4a18bbf8426096259dcbbf18e52c7609f8e2a962b407c12a4b0189a6111257fc1f706f217ec2974a5f905a20bc2974a119122224c2974943928600c42dc82c90162078406a9003049634942388a56928716e41c1894313560cbc56749439c66369248ec1f503e632f244cca11134a04144be480f901e203429742c58c1a1922063c60d0df902067798b0c806300c41f380310b72031c16282bf167602042378de0858b00c41f38081167600c42dc846f02010a9649f82b315590406080893a818f00c41f380310b7202040638c95021737841548b06818f2cec6b68081806216e458088991602020459d80310b721b0c35a86ad0d76250c15380c703c20a942eb8d1702162c74187825b058a2bfa085c1e103b61b6c28d85190b2212d45f884f7162a1ee43e586731de20c3c12c8aff043204bc0a587f302150a9601885b91602250c153808114be247466382a4923b076c36d86ad0d76164425a84f70f721f2c7758672818f2c044a182a7057e020401885b9018e24724a1c03107ce2c0404080310b6e16e435685a50d76247463782a912be255405586490bfa152c309861704a625844ab820b0d9e12c44a14c6f9a2e2c2a580c03107ce2c040408b3b006216e463782b308e224fa637c47115592c060408b3b08e22b4252dc6cf1e09226615d8898858b152c19f8694810300c42dc808104560b1444cc3e714b5020601883e701010cfe09790d50296039421f854e8103020401885b9123a226419f494389e61edc3dc874f0f960a4c13b8d1c91330aa401885b7054e255405586d516761ad42d2889912c2165c23589570c0e12bc27987b70e9e1e4488b8ba7071e25646ce825b04b202642a5820b18a209dc149489d839e244244cc6d5096a390a19fc0310b72247436a8641167616dc35a86ad0b4a1aec19f8597064e3a8c12d8ac5126a43542a5869522a20e3c1c88acb1b3a132423083530822334a19fc0311676020436a864109e216dc28b86b50d760c9c7518ac5126a2b4c86a84b503b213dc3db8791222e2e9c230846b071e2b2c2088c6f16d9020601883e7006216e448e833f0daa2cec09f85b70d6a1ab42d288990b2e096c2a58695064e0c544a18afb010204bc0ca9044913316e444c83271285226636a81d9057e2c3425a913b1ad1020615f889d160222640408a18867f00c42dc83271545066e3f7819b067d3c1625a84f29dff181c3028a8694c3073c27a87b901161c742874a5980e609b2156d041092d0a961568a59054e0a9453d4a59961a0ae453042ad955e29641568ad29dfb056c77dd115174d06ce24b81b308a91c8e39181749de72c2c3018b029de318143058b129ddb12ec30586729dd717f432447f58722193423dd15708f61fd2721d0f71ad1316e0458c5a9c7b295c56882ad155938ae193832d134137ce3028df296772cec1f380309be71b2c25a81d5149533fe1398df2980b390c6024b3b967632561f18030967732540188cff0b723784482832503aa16dc2dc86b50d5a25544a18e3d1c5625847758d2312be184c59d4eeb8f6e1ee43c8871d222e2e9c1c789591b3a2444744c08b01f612dc0bc4e2b8d9e16447154e3d83aa16242cb89610d9e38ae25a84f70f721f2c6b48d1d12be182c23489569bc3256c6d7c2a71289241648282a7120d33fe49a83251205325601885b70b721ab435d8daf19fe0afc15489b116162c1c5808c951bc22c3264ac0a503a21ad42d286cf192a164425a8a1917e213dc58287b70f72058c3c887cb079a19cc1c7860b092a132c5814cff9b5e00c42db85b90d6a1ab435d8101133a10b46c98cff05662b446f0c6130c9133fe1928aa2885b07643678c95096a13dc3dd87b70f4a1e441928aa3158a283c5d3911715960e3c0b18495092e132c1f68ac719fe03fc2164daf806216e46d782bf05521cea6d7c0310b720cb44ce4d9d899a42fa6c9caaf05662b4a4cec99d05662682080cacd05662aa2063cd17129102060ec80a5010e12dc1e784f70f721ef438e85a30102)) (q (ReplayFast.packedGroup 6 0x1b5c2e94cd1967635544d644498dae33420bbc44902ed33462c7909898f73b0420f8eac8a1b0554250850c98e712dc7274c6f9ca2190c72a4c678db2174261fcfe31d2d2cce65790970b9d2c3e36b909895ff050427a4ac383b62a6e36d90b494d31f948574985892a1052391c44903a607344c2466f8c9e054c391866e949f1e4488b49b18afa0f441cf497989921a523f8ce5d1eda1fc41dd83b71ee125565d389538f2a13d2024c049042125462c59190929f131c85f4949862a2ca24a1c1d91a4524463e5866881e303c420942a592220a944af4911864a0c9c48649059a1e0c9c4a8482390460ad440c47ed8fda015a45ac5ef204506ce35a86bb0365217e1d483b71cdd216e2a385989087188434a4811875a3ac23eac0fb1445157e2f882de8abb15445fb444983b6073c0ea897e857b06ac6a6419b9086235c196883682ef27340e48a2282a303940a8918882bb186437941518a560b7a0a7c6c30d6a1b043568810824715f41d1407d80da01ac0e24059824616e42e1819b00b201f2091c1511842016607b805905820ae40cd81e102a2048c2dc80b1123a31ec21680d500fe11bc549831b02ee29a40ae8a06824705441f381fa80b3066c237819b02a203dc45a85c7057a1f5453a8c7b03c202c406a807f0b7a30fc01885c70b3a2474230820307b603dc15e80c10d8216942168a6d14e240cc314858f0bba016414b86ff02463a944fd41238d861ad436081cf096e33543dd87b90f4e1e341e0839114e605ac0e2849702460fb422440598b1e0af442f885b0da604fc2358a6f095e053c657855f0aba1ee43c683c307820df41c9872d0df6016467f8de68fab05443ea48b5806205441f38203049629da449c57f04d9224606a80b103f505e603b81c4829f163c257814e82a303dc0a8819b02f2251c35d8cef11220afc16089790636253a448c0f702a2066c0bc89470d7633bc69080f702a2066c0bc89470d7633bc5ab83151a3520468238228867b407c12d4179833600c40bc42938ab209620a8c5b9033603dc01886c30d6a1b0435d889307ce224486290d5052620444e182d702a207741a942938b6616d435d90d515fe0b3410585b70d861ad436085a505520a9c4aa881b0156270c16b895304be0a4c3a8875b1fe20cf44ac8153171e2442449c5b30b6a16e40cd80f700621aec1f3898b1122435445a8811112522d62d985b501ee00c415482a71036224e527852e912316d42dc803104b233c412d4811913e0afc408480f820a26120cdc80f01ee066c4ae487781ce045a43ad16f045121be01b809b002a0462430c1f503ee232466c88b6901f0f9c40748258982316a407c19b01ee203c40ac90505520afc4d8480f81ee066c3a2c32d0cdb19b44a482bf161519b615482a712bd066e2dc8745033627c419389ce83371d142dc819b064a2d5a0cdc7450cda066c018880f0b722ccc35d8c6e901f1d142dc8e3501ed1d163a280f70cda066c2dc80310d7631ec6378f228e8b1d1479147fb899635b23a2c0f705820af4336819b00621aec1968c6f132119b62dc80f70cda2a6c33685b901ee0cb4126466d81ee334407b82c305820a961968906833716e407b8031054a066c48e90330e8a19b43fd82c1063622d23fdc837064222c2336c0310336247481985b90cda03da3a2c031033624748198213001e00c47e182548cdb235c16088fa833716e407b8031033619b481987450ff60b0c45a832110811fee40a8321100d1d1647d82c3104d19b63368823057e2342336c2c1058620620cdc5b90d76066c819866d11a60afc412466d85820b0c40d42a58b7203dc01882a5123a40cc216c42d11a60ae4437442d857a0b0443042a58b720b220cdc1f503e607dc8b040f781ee11c40cd40f781ee0f9c1528943033611b408042a581ee0f9c4a1819b01ee16dc35a86ad0d760a9433686490c1a2c3c192842d126919b607b85b50b6600c44078c728c0f1b3c2588a4a81ef066c23880f7135603dc6d2419b8e8a11ac0cd42d98d1a16820cdc19b08de1d120cdc87503362bc457289430e8a00c42d985b51422068471e8607142e224c44882d91d45181e35d8ad10db6076c259905b0f721c747518f9721aa0b5c561419b90ea250c0cd83e702010b660ee86c30d821aec0978309208a2d2c16c810f0ff63bc20cdcc670e8a21d443b85b50b6e16cc4a180310d760c9c6c78ef321aa2a8c4418ac5059a2bfc29782d7157a066c5c78acb09363bf20cdcabd0c0e2b4c258864f206e066c336417982f2096a692c1d909f534765d38aca98cf1d1443a8877128600c463385b50b661aec1938d8f21aa3bcc5a58883141e43142978fa91dc6054c55e4c678656349243bc94307ce2c7243ac0f71ab91f2628f85250b891946273815b0ca21f22407c5b50b66250c018880f10ee0acc43a48778b6a16cc4a18031101e417c1598876963b2b1c55282b3126d2c3e6c989408e8b1d1407b88819c56220257ac5d70de5293e16b8354826f0c241838137044926767eb847291030f9c57a4745928638ac0d042a5933a240a0d0c2a515a105e680f911321c903de4a180f71b6e11c44a18d3f1b1e250c07b8db71bc207842e381fb0062054609781398296444c12d40f7963a11b40a889430b8e07ec07b8de1163a00c435686bb02f2192412d901f1f86444c62a86910271) (ReplayFast.packedGroup 6 0x2c9628a8baa938327041898b249adb35b46c78ef70a663bd27abc60d0c2614ba592c30f139d27064e08325164909ae2bd826a9df302cc05683a29b532dcc04d426b8bca09ac03982a09b4702c415047958f2a3e6a6adc57b0dfd351e36f90809a8303dc2ed4b098c7a2c2269ccf2b05d63a7a5d8cbb11df134c67aa8e5504fa3c9267ac4151ead10de21b8cf48533008c14c44838b02120c1d24d2b98fa42441d0448580ea0f4c1d04181890a060426b4d078dd60e2a67ac5ef08fa104a66ec2130541334631990c49997145429286228f5309243d44b9388fa2e4a31ac4ed0c69330620b811b1bd932de25e8f969937151c2ce40cf9f8e047408f814721110326064819d019d1e861d587a09903358464b4c618dfa17e2623c2a90146032a5f3c2ef1dcd2546366895084d309a4135801517cd306e0588cbd1f6207142e08dee97ff144c28f862282f309a4039817897fb1b5c5fe8f9a97cf147429282e1026d2f360788bf8976715e41d24b9997322f9a59dccd116752ec60fc8e851fbd2a9629e85370a823e8a54fc5270a321662525c1f51ee1178e31983088a0b417c2ed435d89fa1fc2167c36706d20b3c54f4277863226aa02fc05f1a820d9413b9039196a34ac1d98bfe84ef017c6a08cdd06ca0d9c1b48cc10a0a09dc5508a9f06ba45342f1435d86ce0da454f83651542311c1ae85e3859e341a1aec6b906ca1ac41b38369196e34ec6988d4706aa0d4c211869509a62a9202fccdd186a330402f82730a12320202fccdd03de2ecc11a8041186a141466085e31a8e1424640802706ba017c3ba450986ca06bc0db8d8906aa0d4c8d38bb886bb0d941b3914d06b914160f7828d198110060e981d71211017602e8c9b03fa3b8c17a8da8853303145ec405d9a7210042e38bcd0a8a01740228299007e44443924401979a10042a2803500ba13a427783eb018233d41208fe68803010c6ad405d8802142402e85050a13332c1398cf48a0b36a417b8c6119ea09fc60d806f006e2ec2200cda3050233d214cc045048633d2130c6cf1495083e06d84230bbe100202fc05f05321414281820f04c10a667d682990e5e14243a0826085330a647d6460f8c2e183c297509d86d217043634169839e42720b3c16902cd40663419018a19703ec51850b59b2210846a1457386ee151c2b9416782ce007a22ac1bb08a9429e0da8496a13305ac86e5097880a1324651465b8cb6197c297508f8052413e2a0904ea11b01e41d25083801a006c08c507797ee337a835c039012515ce2bc852e8733139c27180690ae60e62833c51d0b394196072811ca0ab0bdc61e504f883e0dfc83b904d89c613942ef83fa870f139c2728386a09741dc824c4e309ca036c1fe426380860e220abc7370e4901963a0806504c6055c374444b99aa44c4225429181560a4281bc60d0c2616fa818c3670c661b1a63ec07b18f93e96318864898d3002c6344ee9801a005c04b4ea19f4a08a2742ce8505ee0bb47504e579c620bb472b45838696160a742ce8505de3ba27f2c5b91f9a3f9414e502d8bea0b7280bcec91d620ea475e5015802202d41138fcca0173f247ff83a28be717dc2f986c6a00f1f3c5ed5005991a3f247ffc0b51f6139ce7398e7d0752399a7f2c0b504dd3f8e2bb85a09fbf3acc1758f588bdb17b42f586c69fab152c3114fcb8cb20d3a7e2c1d7057e0d7a7dec0ab211d3ede2d8820d0fcd3e9e317862d0a5d0b16371907b0c5a0b127cec5ab0ba13e6e36b8d24873b0e741ea4f778dba1a5268dc1df17731a4c0cc46558a2a149432a4843971e195c5dc869482bf043c084836920ea07140af90fa8cab195442149db9a363ddc4ed4f7183e60a8a775c1d70fc912960eb835e852316c488b8eeb05210fbe25283ef1f353a2e097814a92d325a474582cb057e2b8a4b4c95712d20b0449b4e8b958e3a2c5a24d1b9a363e0a6f6cded1e663d442158e989edb109c7984d578a26355a7b0cf331e92108474c4f0f8b020e7a783c5770b353c0e35a86a90bb53bc614791171dd71e5c3aa4ee3820e01125ecc0430b9614cc1278bd89db30cbc18b89be9daf1b5c3678b589d833cd472883ad1e852fbe0748bee9d4b0adc8944e5d980a39726c7c5451b1d3a562d890de978f14fc5e347fb8cb61fea6cec6571b391c9e31e87269cbf0ddc8c945d38ba6335271ec5c306ee38f40914e5d9db236dc78382791ca5390e2be839e9c7b005c8194e35895612dc5b84e1583aa1122706c4231cbd346e7ce84211d9d30fe68d8c3f20a938162a4809c9bdb37b474f84251d2537b621484271e71379619889ec9bc30c6c5324ddf96da323400a904120f1050636b8141195d377605880d49baf2c8c18e89cc95ff1b5c57f4ca18dae328427b4dd5949226341998a569b6f3b6413d8f0698cf37f41248ee48fcb42bc3f28c669b4b41e4646422f9b2608bc6f2823b1bb908be123822f1bd9364e1288239048a3b5a6c7c53d0a6e3c0a6b6c5390a7e15147c04d558ab208926a6cf5508563a7269fcd3f1baa375c20f8dda9a7f34fc21584211c2934fe70684231c09348e6fd82471bbd346e68d90549a433a5474c83a91d25346e211842b1e612f860058be09a1f073c877406d80da026a449c297112517ee02180411e1d03c62fd80f099ff073c224472398aa125a0bbc72302ed2cee59d89a08ba7))) (q (q (ReplayFast.packedGroup 6 0x131c46584a906ee3e441c883d711810d761bb83790c9e43d2054c36d0cca02a454f835d07d2206a1aec37906ee0db433280a9153e0f74460835d213222e42c484c1039602143fb86cb220d0db633280a9153e0f641e040a981520ef41e0836d07c2234a1e0c8cf039e1b3c260801d113e0ddc1bc88c109ee1edc3dc87910e3a1f2c5d391171196426445c90a1076646421dec0a9119e073c36784c102da199400c800f06ee0de440d80950fe213dc26d87b921321c741e088b886db007444f8ea507b6206a1aec8cb0982007444f83911df63fe2054c0a911a605b400c800f06ee0fa404a835c8153007444f8ea5103602a41ef88c08153007444f85ad0d9a13041bb837909ce42ec4659099117225443f7836d0f890076877801d077a230442588db09ce02a446985ab0d9a11ec45c864f0982162c4a887ef09721f14467836d86da441a23dc3bd003a236c05488d321de2304425837706f2426485d88ca8153007405483bd10960fa446781cf214a097446d837706f21d7c45c9099119637a444143bd877a02a428c852707ce1672216c4c506f50ef600e884b21de230405480b10032003c1bb83791106026c04583e711a6163c738839111960ef4391401da1de02a446080190a4e0ddc1bc888308f6236c00e90a507d209bc46790990b2212d436787f511950076054801d016200642168213197a368c87986bb06860c1a216c88308f6236c469858d21de230428c85270b360ddc1bc842d091e426446583911e89123e441842d11b6234c36685ab11721e0c80987dd11961f2c8758499091d11ee28c852708f6167405480190a4e158a23dc0a90032149c23d8563a14a0d44137447ba1de02a446083771b3a232c1c8801d110602c400c88d30b1e3d141a8842d042643ca00ec0a9110643bc46080190a4e0ddc1bc801d04de42641a888cb11b619342b183e9119e164425483910d9e11ea2b1c0a911b6220c87788c103be02c428c852711a6166c2c685af06ee341200ec0a9016214ac00e90ab0d6a17fc2b181610b2517fe0ef85af832e03522b1c0a911720ddc1bc90ab0d6a317446586ad214a22c487788c106aa453c3ae8761062a235c2b186151186128c0ad45638a32149c2ce86948a1f1c7c28745558dae055407d89f4891f16348c843cd82a6456a1e5c3cb11ee1b5c47d43cb8da61b5447943c79cae39f21dec0190a4e1ad432c826f1f610dee1bb837919450dae2d58b0e815302a42dc877a825342f488a87b4815302a446783e30ef502a640d90ef118214ac28c837706f20764247849906d6232c84c88b9015204a446d86cf0c9e13dc3dc871d0f960ef41e3837b11ae0f0442584cb1186186c301866907563daa1e0c08521410dee3bd848f0932206c0ec812911b61b3c27b87b90f960de41bb836b119642641bd88b8877b123c24c881b21de23040ec812911b61b3c27b87b90f961edc1bc837706d6232c84c88b90ef6139c3e2836d11ae0dee371837b23210db61bc862b0c5222c45fc88c682530de41bb836b1196426445c836109d6123c24c881b03b243bc460877b014a139c1b486df171e195c42586c702a604a446b86d510aa220a094d0310c6222c44638129221102a624784991036076487788c1014a02a434c8953079902a640d90ef1182123c24c80a503b202a41b683c10b120dac465877b09ee1ee438e837906ee426445c84992142212c62e86a921010db687788c1103602940ec848f093202a41b588cb0ef6200c1bb8379010a212c6ce84cb18ba236c461864b0d521b3c27b87b70f721e443e583cb079a15542d7836d06f71624840436d8b8e0db41bb8379077a19a41bd841f0c0617fc39687cd0ac63e321b5c48f0932206c0ec90ef118202941c8836b0b1202a472f83c081531e2c3c787910f7a02a41e6436ba1de23041c8848f0932206c0ec877b014a3e7427b87b70f721e443d5878d079a056c441836b0d3e22e446d87b521ff0d444254f9d8d924202247c81b0ef60064007809721de23041bb848f119612741c88e6d1cbf021c441448f86ee0de484c90eb2292123c45c884b036a195c84988db04ba1d7a3bdc8d310361dec1618882906f131c268846508ba397a3bdd0ff21de230446985ab10360ddc886877b106e3e743f185d10b16236c797910f09a21e82887c81b0032003c4258095010a391a7cec0a50e1e1e5c06590bd010a0e447ce884a8ef70294887877b019620de0e8846f106d3e7646584c7898e43aa3bdc0a5075a0ee485e877b1f39443e2d587090e1e1e443f190bd07561742886c6d3220f11b446b50ffa1de0faa87bc1d9019a168c3de8f9a870b02141c250ef8b8643ba87ac8b90c9a426446550ef86ee02f41ea50eb82c64522870c81b11060aa444f50df86ee1fc286ed12f21ce0a3a3edc0bd0fb5436e00c800f012d4366289851f0a0917de2fb840ca1a3162c57f4fa39f46249a867c1dd22d91a1e3638487211119ee343867b0d8d42262f98412a0a3397442949f5839e12844fa4a2f893a12dc2578a2e897312e40e790509fcf12d42578a869d0b2194257886a97633a145d84a63864a0c4c5314fdf8aea15dc3634f719ee207ea7d1c2bf14e92e8e2a28ba29ee30b2402c8da28c0f182c3034ef7a06614bc2bd8fb0930f257c49582b9127d04165198105130d363e2ba857b21552eae15c82c11525) (ReplayFast.packedGroup 6 0x151c023469985821f922c2c83b033101ee03d858504d90e4605282bf03ae021c87e839101961a6488e8708817702ec00f4855a2de0352428c08f01221fd2425cffb213115ae21c90428ad312d486845038ad6140c2b4400f801e3bda420c00f1ead20fe00790d88c1f003c307465b801e196a282c00f0a09059e00781669077003c89342c5801e0b1241cc00f1f4d057e007815e906f003c81b45bf801e16fa2b7c00f0add20d600791889067003c87d4831801e3fca417c00f206520ae007907a904f003c82f4823801e270a40dc00f2019201e0078fe89007003c7fe47f7801e3eea3fac00f1f7104d60078134803f003c00f452f801e14ba13fc27f1c6d0a067e48d2b1c863ffa13fc27f05023a023f7c2ed1e250fa65f38edc836f06dc1f4401d839e00723e7c6d123211f1632b8978855f0abc7db471f82ca1c7a1aec03506b910060ed84008f6b1b6c76b458380de160a3d6c00f051605a483a47ab893a29822f3c0350bcd05460fb8150811b17bc0464753897a38d2353c1690d4e0acc15b88d08d4f208c0b44479810e163c38842fb8dae11e20d3c7550ea6069c17d86a68f2705a415382a910311e3e325864d0c9e21823c5c163099642e23bdc1f703e60f823b0c1f703e64172339c6cf09f505a633981f303ea32f40b4461b83a2014436b861a853707c40f9822e82d319cc14d816907d607cc0fa8fd8894f3f2c1a9429b817a170c52541698a3619cc0f9914703ea3f648ca86b5053606d42968e3d03ee0d3c0b484fd094d04a61c88128894f14b400d81f103e61254232846f08ba104c841822f04aa21a443288671052129c42241698d6a07c40f9894f08ca1174236822f04aa21a4432886710e2218c42c886d094618a40b4475f8a52146c2ce81f103ea3ba472e475d83e207d472e472385d605c2339c89b03e60c94193830f106222a466888968a4312dc831416b82d61482338c6730d2e19c238fc2d5069d1bde32286470d8d1b2e03890cc8a57175c2ec85ec8a4f073c0e681cb12b514860fb81f50cc60d3a28cc4970922195c26e448f9c963cbc1dc8f4488f715041bf447983b230221e5c60b06c1056e1148258803b12cc7cb400f88f21bdc00e800f0d960f9c420815b056a20cc5df830f1069056e365847902b6003c2368ac3107d00760ad847108f20f2c41f880703b2123c420847b105e164c4198a9b0039123e23c815b08d220ec1e5883f03b214ac28c85270a420f6441c84af014a13d43de85a3091e1c7c065448f88f220bc15f82a9091d1c7e0438a5e8def003c23c86cb064620aa365c47102b5194637186488c3702948b245af8106097c71f4479864a003a1e5c46d02b50dee319830a86f33d3c3d08f4082b716bc0ad43779ef6398c1d88f6e86c3314482b8f730766399a0b4c3610da605a20cdc47900ad05a62d5865082b7066c1bb88e906f623dc25786cb02d20f2c47d8caf0f6e1ee43d587cb06f222f44a8815a86f30f2c1bd819b06ee0de484c86f709aa186a37bc35102d1056e47e8d9d11de056c1ed88e087970f9c36541698d960f9c42883cb11de055437b837b11ee066c47484af02d10f2e1bb837921321c7a0b4c3cb02d11c7e45e86f706f623dc42881cf033623a425790f08def214429585190a4e14840458a108dab398473a841f1cf91b2e41385270a3214ac2908a1106f623dc0cd88e9095e076427a87bd0b46021c62388ad21de007447082bf225d18c63e78c2886f70f8c1bd461b833614ac28c861a86f7066c474852b0a320f5c47084fd08ba23ac36588ef06f6186e30d86308d970ddc1bc8f8a8c6323ec0cd88e906f223f454f84bb0b163e647be841f1f4118ae07d850c8bff14dc5de8551204d16be193800e8b2707645fe419b88d6066a2b1c0b119b9131e3678fc51fea349225cc9110f71123e00e883288f70b2c00744778b563282216c5ad15fd100e042870c87d306e436343e18c660c1a1e0c4e509c6100a1dec2b320c50db63a0902486bb15147d640498aae0122054c28300fe00662c48db6801f003c1ed8019119e02a446d837706f20d744659099171e0dec26488b91096126446181cf09ea1ee438e8cb686bb006446088cf0152236c00e889f093a0e445d38efd0f261e4445c87ad0f6e43fc3da8697111900661f2800f86ba233c1b680a911b60064007809507ae20da1aec0a911b60ef41bd88cb06da01fc00e835d11a6227c40d849d0e190ef61b6807f06ba234c40d801d113e12641f0870d119d0db640d80a911b60ef446783e906da13441e043e98152236c1de88cf085a232c00e835d114a0ddc1bc83e91c9611dc72643e9877a233c1f0801d06ba229472743e18152236c21688cb003a0d74452889f1036028c24c84d11096072c0aa90c6877b0d74469881b003a227c1de84990e1a206c05488db06f20f844658b8f07810f8640d83e108ea007444f835d11a6206c27880a911b6135c37b835111710f8605488db09a60f06042884a877b206c0ec801d113e0d7446985ad114a437c2c48b0e86bb0d7440d83e3119e07641de8499003a227c1e0895511950f0605488db03b212641bb837921322e3c45c884b010a43c21ded0db06db00741bb90e11a250d761ec88c0815302a42c8888281530d740548a5b119d0d7605488cf096a1b3c1ae903a815313f433283e311a62a7c2c580a91096)) (q (ReplayFast.packedGroup 6 0x167402a85250df61ba406b80db082a34d2024cd7b009100fe022802109d213bc08b8d2f1afe14dc1f580c1178233a4127803f199215ec2ce854701b2361402184250f8d00fe022824f0a6e06c406c8107191e010c6c281fd08521f1a010c6c10d5e176c02d84ef09d600841cf8d2f00b613bc2758021073e0edc60780450a6e13bc275839f19d200fc2e391a7191e090c01a85650fa21f4c3bb873706fe1dbc213842507ea0e5a0d8c2730f52036202dc1b107ce016a0d8c3a9075e351202dc3b10ae2469c022803f07520dcc2e384ed09d633845db8c851a520904021802703d214e42b287cd0fa61bbc37587370716466c3b783950726331437485111ab631a416885dd07f20d0c67a4021841a15ec2bc851d0a4a14a44158021199233a402d81b11aa206440dc41c3800e30da0dcc20d00ce14742948525105615e4010857b199233a402d80450ada13b427583e718d210546b8841d1a5e0dc40f68033177a17fc3bc85df0e6e36143b7917b191d06c628e85290a4a08344158579004215ec6648ce900b605be1f3809880b7126427481b1037213ac607805b04ea03d40b781991476284a010c20d076215c41d48373041a01142bd852509da13ac6628ce103da01a41f381c318d2008401b8039082a019c5db8c851a6a34a40218a8d0edd070e1d4820d0af633140f68ce10386424c29285c709da13ac1f38c69012e10540088d3504be3b8c6a5425f86e6011401f851d0ada14d42ef872d0e521f343d1856506ea08ac121823703fa089476a420d8092045c6bf83a91a89045e1da83af1a5d012627584ef200201246a283bb180501261da83b7184d006e8cd82510c6100661dd8f36801b0064006801b131607c40f9822f10e1006e4c5801b065a012200dc1f703e64174006801a809307c40f9822f1051006e4c58fb4801b262c12f86a7009207dc006907302d2045c106801b115d045e00d885c809307dc0f881f30091006e191830f10ad0036353825f053607dc00d81f103ea003413c8ee71dba0bbc7418117032206547168ee107763b94159c51b0a52167213cc2b31e4a34e408b811d0322105c72a827917463ce2159c2ed05ee3c6c7488117023a064420b8e4504f22e8c794425f82d20acc12f401987b2006212fc01907b205a40f881f51316097c347829b10da202c42e86d917a601fc82843418536214a12fc98b053605a4436880b10e616b4429858d1dd621720b5c1d90195012678587ef1da500660b48049003205ac15b8795158605ac02488bf214600640b486d701521f8c8aa83af07661c320d3c4b7080505ae40c881d003205a402485ad056a418c85481db0fca1dac3cb83af222d02a63df8f9a8033012400c816b0152221444a876510fd02a62e3875e803305a40b580a300920adc2d681f103ea006445f8eeb215a02a4442401982d205ac0518049056e00642d681a704be21220d3c66502d2028c02482b70b5a069c12fc6d91dd642b4252876b0f2e0ecc851416b903207dc0f98325061e201482e88128033012400c816b103a205c40681690556097c147874f0ec642dc40c416b8092006400b816d001a024c0e5816901460adc04280cb0e161c742e3851b0a5216743ae887b111632dc232888682a73a7c74882ed1d0500660b480490032028c0a9887f010a42b20a9c04902a600640e58169056e05ac0418c470e121c2c3c8871d0682238c5d388f08683005c0b6800d012607dc0f881f51f960534391401982da171c0b481f1002e07d40068093101a1a9c40c801917a9054e024816b02d23a943668169103e203432684ad0b1a41c43fe404982d20d04051815300921f3c1c88363108e212436d90fc86c707640b483630a1e0aa40418c470b461ef43b491592152236445b865910c10d8e0b484a106c60ef443f439191be222c45d88cd02d60e44476450f90f605ac444436383b205a4041850f188d0d060a980490f9e2024410881702d6207c250880d0f26418c40c415390b20d8c02487cf02d2202440e8821101a073c0a9825f051e1d543a887bf0eb60d0434b84fa86c701243e7816906c6237c445884f04be072c041828f21ce311a1b1c01700920034049836302d207d442685af11090d8e006816900360d8c42386290eaa3ef44c58853041a21e43b08117105a03ec0288dd08c531c3c042912e86c705a412f808721b9012642c87cf009220845618818809305a402481a7158623e446f83511176222c12f8ef1051e0e3c3a88d9d0eb6432447641a782d222fc46c8351116e21fc12f8ef1051e0e3c3a88d9d0eb64324464404982d2069c02484e10d9e0cec45f878f115e16c4314433b896a418a024c16903e207cc46688df0da22f4c252876b0ec61c3c3cb874f0df23a547de80231b2622cc024877b0e7a23d438082af865a2f0a0d3c169034e233446f86d1094a1d8c3a782af131621aa0d3cac303b205a445f81a7116e05ac43f88c9230e2fc43db87bd0e9e168c147827d225d069e0b485b10f1e1b3c0ec84e101460d8c0fb81f303ea262c42e820d055e3c24785833b034d21660b482b38f262164159887e8c5305a41b181f703e62c243bd88c511aa18a4807894290b31e4c40647239c5a1c8c72247cf8f9e0f8c3af47cf87c6223a3b2c16905661b445e984a50ed61d943cb87cb174e445c44483b3076205ac3e7887a808f) (ReplayFast.packedGroup 6 0x1112012c25b004a09343f7828b02d244f412c8217042a35e440d8fb10d6a00c437e882f10c617c45c5481b90f21be440d4879816a0a2c0b488331035202601c80968fdf02c485588091859093612d80250fde0da41a9835b0cb244f412c821710c642ac7d881b5016a0d3c7f5906b10e235e436e872301ca1be4126888908d225a2438d02921a60822431c28b02d201642de866190821bf2204c64300350a1e330852e81e739946e68e7f03fa39aa012c25901e6009410984711af1099e01c8c6c81e7009412c82131035009612d80b1004a099c1a980f321ae078401c887884cf0d4461681ff90e2407a079c02504b60a2c0b4836906a6099c07981ff04b2085c10982970f7e3c8a12ec58f102221ea079c35304ca009412d87ef051605a47e1854b0062368c1098215003e09741a98349057a0d0c43180f3112a10242188286912b0d4c1a1886307b63f244e082c10b1e1f5c408888490c7039c1a9834920fe0484143cc7d0fe109760188da8804b0a2c0b4835b04ea02c41ad81df06aa0ef4132826704b60974145816906d230b401c880910c61fdc6d18215003e03bc12d835b016230b48bd81970322111480f853100fe1fbc0fc822b07ca11cc32082870c62276c69f80250286270481f858f05ea3e22446c421085639da445c0ef2081222669f8143110e0a0c7588ec3083e3b42443ce211c52107c71248859d0239641778e269107220c1418811028610ac705481190223af2441c87b028610ac6e2487b9c42389c1d58e2289ff063c27f81e68e9b0d240c18358850f21ec1608b491686272436b858d03aa0a1c858874c90f72d144f0831916591fbe12d887b1b121524145816906d21fbc12c82131f86002c4418fb1036a06b444281990d26166c1aa8f070a4a0b7c5c4488586a60d6c34487231f95220e2a48c908c7718ec31b852e90f7469c12d4879851605a41b4826506921fd40e241fd80861fac3e38773058607f22c0c581053521ce34887f090e3145437f413d851605a41b48267069214bc0e28635027921b6135829c90d315ec2974867802a04f2432c3510b3d218e145816906d209bc09a885890c30d241a9485d869201dc2f248598692071242bc67d0d120a6a427c3690fea197a426c2ab15f5212603980be908f1ac436185da907700a429b8be490631684329852e905b20e43244829828e05240e245718bda15c42d04823a1a63f0a410c079191901b60368c548fdf17043f7481f903617e4791481d9b2a1faa063c6df0bb600c402c80c7104d206e4e0824d05820b0c189894a849b206c160824c9037241c16189ce90330aa457d4817841607bc1fa82ff0bda14ba409cb51144a1eac5a7480d8a32135a3c7c32d064a1e3a405c20b03de07143fb84ea900b00e4058820b03de400c289851500622dcc855809b04de201402683bc901300c480f47958a921e52402c22710761fdc0e247ff8d661aa432447fd88e218fa3f7c6bb0d5a00c402c85751e0a210432447e9a1220faa16cc54705b11f3e2a385a10edf165c36f80210cea1dba3dfc83906711e8e1ea83ea8f2b363c2ce479389da14ba3c7cb0b05562d5a3b7c3630a5d1d962a385a08e53039400f43e98e520fa23b0c1df02c206623afc8030d291d7617882f51dcd1d6e7738fb31ea916c62d891508ea324d4498831b127d1cf671891711dc11ca617b8d3884f73b8478f827b1e9d1c8e1fa82de8917122c0db470f8cb61252386cfcf0baa360237dc40322dd09d60ef80b104ea035237cc1ad21c51bde1b3812f03891b6e37190808d8f077c1de465f83c202c40e2439b8736197c85383d48c07180c25f867085471eb415146c1809a012c0e246af84a21af2353c5351f811a1e2a090868cf7005408e466582fa0712221c443234118c631886651d8a109475546658832106c759463198f63b2a314c67d0b4117fe03b81c48a570e8c1d0858109250086010852a8beb008437b45f3804240b22f6c0211fbd177e01086868bbb008484445af8042433a2b8c0210cf5033e01080ce82f300840bc45658042306a288c0212139143e010897082bf00840af407d804201f2277c0210be513b601085ec89d7008475044e9804240c226cc021170d12b60108982880700844ee43f5804217d21dec02122d90e5e010883081df0084077439380421ffa1c8c0210fd10dd6010882286c7008482343398042206a176c0211fdd0b460108fc68537008436341c58042071213cc9e50496348a13ac0210122023c3fa81dd06d202c40e290cf10760854523420d8be231020fec6ef17b505560aa89f4837f147c31040d98a8e0832033c01504dd01760039144808b001c1124021804201140fe82f51dc606fc6a58bbd0ef21c0c06c8bde804309d4010805d04f21a4427484eb087a1364033819705e20b9c5f58c7f0be22cdc19c8ca684f309e465682f5186509e617882f318e109d601088dd00b9036612886bd01b1097e1898b22841b15ec347859a83d30cc465f41b9814a16ac2c68c0a83631ef42d1816a822f25942588976820f0ad43f240dba256089a02dc1db0d31012629285170b3900fe347859e8043012401084e909de00fc1d883a9041a15c41f580c1176e3384694804300b633142bd8d5b0b3a151c2a48d4b190a0d0c1768d0a80b70114127837309da13ac0f68069036232140fe8549004a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b486b429f86d20a747d8804b112d01b614f8565000e060c036424b807a009412587f91fb2424c02582270a2614741e386e3115e18a484042838cfa0dd2125c03d004a0a2c0b48369016242ac65e829f0d761ab40188059000e0134417824b06a6100c0c18c2c8497092c0b0806c849740a432441e5865a2a7201ec1e5007a420436f86ab0692092c097835b06aa0d0c45885ae84970d240f2803d21021aac2dc913f004a0a540f2803d21021b7c15684470b220d2412586e50dc60da41ec8fc90fe213fc1ac8283032a0bf409d8473087a0d8444282f510210d661ac84dd09b610c484c434983ca00f484086df0dc616e4012828b02d21f841a483bc888f21e415c82bb12c10d26012829503ca00f484086df0dc6092c3f083490dca1aa41b483d908c23f24235844686930d241aa444790520d6c0ee8199208a13540958def18ba147c82043bd854206b40dd80b906970d6c0af9044855b0f9c0f2424b80de00f40f290810dbe0f9c1c0802520421b9468883d91f92092c43c8fa30b2212d452e82f11d91079601282c90162079486b8025059207940f080b100de0d2c15688610ded0d2e14581690306024442742ad804a07942388fb485070ef40e29039030a1fc20f2c02505060b240588c2d03c90a0e037802505920794048828b02d2077c1b480b1030607143fb8283004a0b2405882a10062080c11787ae850701bc01282c903ca0244145816903be0da40588183038a1fdc402824b0f5d07f62c78c4a83cb07f41ad802505920af414181e50dba0da4319835306860d2c1868297053507960fe802505920f6c7e4835b050602c406a81e518aa00f41b4805d05421b743f8867f08be11a414d889709ae18b400982ac8507009401e81fd0fc201647b882c9016203540f2835b06d20f6c7e487f10cfe1a443458361053618f417f8473087e0ba417a821d9d4e0a0c43d41fd86b6160c8b7844703fa017409e41fd86b645bc037809b007200dc223803d1ada160c01282c901620da402c8f7101a60d4c1a1834904963f5c0e2830305361b843428bb1043a158423989d5082e07f2223c583004a0b240588369078e1b7444b805d05410f1e01287e0827b1b74274405d8b82218a01ec025095a1a2433e885d007a01742cb828b02d215ec1b485b9053618ec4578fb480bb0da464882c90a2600c405881e10cbe0a8437b8dee807b12b433e86890af6009401e805d0bca004409e405d804a12b433e803d0b2e080c2bd824b0d1e1a4c1a18351115e009410183e700ba0f8c7d1405d8132227c1e389fa807b009416480b1007a0d4c6ad8c2c807b009416480b1192200c415084ad0cfa1a241b4829b0182152428980490d1e1a4c42e834306a2111c3208633112e092c01e916f00ba15845d88dbd043a275402a903d2331111e1258025059202c41508369053603042238303038a079445480d3078e30e44fd43c7811612dc1e3460797c23c62223c8970c7e45bc02e84470ac236f4485821c895b21742bd802506d20d541ad83430696167c2d0912b0a9222cc30382b9057622940ee88ad0dc641cc256822e915b0cac4af48a58652241a303c59f0bb2009442e835b06aa0d2c2cf912b1166181c2388355069621741ad81dd0af6168428b8343114a1bdc14a905c914b167c2dc8369053644ac230863e8c0f009443c859f07c616240128fa30c0e1b8c4524607804a3e8c2dc85890c0e13a4452c8a5057e0a92452ca791be62642303c589004a181c15f88a51201181e456892103b2181c2348a6e916716e41b480b103be41b40e286c1044e0c0c2ec829a91630a5418648af8b720a2c0b483690dc620e414d48ad9d0e0afc48089870642247a09ec28b02d20da42dc8597027a3f92454cbab14e9229618c891e913f0afc4c383331201225e1b1822690f329ec15f892c87eb073c0e58926827b0a6c1b1863b044d009601283f5027a420436f8354827b0fd4012813d21260d541a986930c72096a3f7c4270c611936318842b1efd18e60d681b5233d0fd6012813d1fb2085c84981b50b720a2c0b483690c721b7c7e5908107ea20aa31cc025027a424c31c8fd9009602d4145816906b61934012813d1fb2084c2dc90a5103d097e12f89cc8c9b20cc37c463984b6009409e8fd90426085c84981b5051605a42a48605069e3f0c0058dd305bd18162bb84958cba14ba207c6350c7214ba1e5c52504dd09d64b0895912b619343f7426583aa181a09ec02504b6099409e86df210215242bd828b02d216e41b4867d053620e431d868f0d2621746c483e307ce0f641339005092a3f0c004800b0bca0d44230846b04ea103c69f8631120a031417a8e7284eb09d415f8a1f16821eac5a14275922625943d58966827b1b7c84085490af60a2c0b485b906d219f414d863b1f86001c004800b04b2179410b829506a204f428083e703cd09961ad802504b6225c43c828b02d20d541328c8121020d240ee8baf106609d43558cef07b2099c7e48199203611ac48282bf07962d1c5a4860506c10f2e44f83cb16b5227e1e589489137255c4b5831b1299225e2dc828b02d20da42fc86e30a9215ec41c829b112b0d2c1aa487984b600942dc889510f217e244acedb04b121e62a48c968937252c4af8321120d045e08b849b093e25b23f7c7ef1037075448347ef92b6430c4b0424d89de) (q (ReplayFast.packedGroup 6 0x26620f2c1e513350d2610d8348867b30d419e43498b2a165c40182b8867f19f47f1433d804a32ec8b58bf285db3c74723827d1e6d0b0629b85331e6d0afe0128d30857701f41c042878c760c2213ac07711cd0936276824c835f06bc0de814a84970d3c32e82868433051c0184151932e0ab208fc6f30671045e1768494821721640bc40db8a8e17b42cd40c7a0fa192431982288103198c66c403d8dbe176a010c5470042188a018c07d01350096012811f007a092c00680c6804b00f408f824b001a009415d80810dc6176c01888270b661ad41018fc304b2001c004814f04da036a040c025049600f408f80590bb61b94085866d18421aa435582bb001a020408b825902a208641ad835517122fbc13a881503ba41142d7833f055320cc03a87f084eb0ccc76687b90f9609d41548d69161909d66b4896082a30094125803d023e016461082590102176c35482bb108e0b041ad81dd06aa05445c48bef2089045e012803d023e016412585db0dca042c33686a9057600e404c8d11012e062c0c88071217e0afc08b8e8b102a0ccc13a4117804a00f408f80590496176c372810b01321aa468882bb0072025c03890bf057e30846348847031609640c88d7522f619b427582c10a3e11842358415022d0afe15f82a903b22c346f48b04822f226c08b83fe858319b440a83330642206424d4081804a00f408f80590496176c355808106aa0d0c86a874510290206012824b023e016415d826700f61fc440f8905203611ac15f82a901020d8215dc0250496096c610425d8022219a08fc0250496308401e825d0b2a19f436f825b0a923624395824b001a00942eb829b0c76047a153c4ef208109761aa802504b615247e1800922ce001c125800d007a096489585a10c0a08a42ba8b890bb2205a085c10b057e36ba0d6c1ad0e45092e1f3803c843b06bc0e080d4820b28cc08289e082a3444c0bf851309d5047e12c836304b609642a48cf0817f005405f405d8d820882026c1df033100f60128947145a00f402683db02a2017412d81f104960a0c12c8219043a435c872846b015a00ec419811f0e3e0d4a10ec025145a251c01e804d02a2017412d824b07b631544db82a7185a077c10e81990d22134c266848506c20bd4441832504ba2d12153c025136e05445168259043601344a383db00ba00f412d824b050631541a98fcb05fe0a9c36e813d0c92081443942a7804a1e3a141c67f0cae3c3c3f8424b86ce315433e86890a92362470d8d1b05360d4c7e581ad85fe096202ec025128e01341ed8c55007a167c1ad8c05185a07c410e856f136e00944a3804d07ca05441b382bd06aa28b401e8c550b3e30141418259069e0bfc0d680db07b60d6c616821d08d2117c7ea841111120c9402e8b44835b0164373829a82a300944a38a2d009a0f6c62a803d02a230b40ef81c1035a092c153821d033219fc345825905570d8c27542a78d2618e2125c025145a00f4026894718aa05440ef8c2d038206b41ed859f043a43944db89c106260c94426421d83e202b401d8195106a039c13941ad804a095460284eb0b3e19f4344836282a300944a38a2d009a315401e835b06a60d9432c8fcb043a06b486b815121c906b60128a2d007a01344a3835b06a60d9432c8c551f96087412588711fd60f944db8dab111206b409089c109920172139c52b0fe1054601d8150849715240248822843b009412a8c050d1201241b1873305bd06b610e8813054e0c6457e404d804a251c516827303e200e412c820b03de36ec80f8513035a077c047804d09d506b61398025007236ec5168259041607bc0d6803d128e0d4c7e58bef0559087616082ab043a2c1c3d58b04843b0b041558a18835b09cc01c81f1007a00944a38a2d235a0d541ad901f02c2077c047851304b21b04275801f0fee0a0c38f404d8fee0ab201ec025128e01ec01e804d049631541f282730fe21a441b081ad06a60d0c17a82e9043a00ec7df843f101906b615e8c2d03be0d440e0817880db42540d6806c849700941258a2c855b034c06881c4809b00944a38a2d009a092c15e803d00f60d541ad83430fe2178c0ca906112b909ce012825b1459092e2f08515067903ce5b6840c809b00945168259004a251c02683e5007a01ec07983590fe103ce84a8c55185a077c036ca590a3a13aa026c025145a178428a8b15004a178428e874d196a251c114804d0df5017616082ab160500f60128a2d1ac23242012c06d007a0a2c0b4836900ba3f6401286330dc642042f687cf0c91009601e805d212606ec0d6806d0b72044c1458169055a420436f834b004a01742dc83e3007a429412582ad21021b7c22384b50b221aa4036909106b6036c1398c050406408c298851520160d84152860b0576021c0794273a042065c79382731e010ab602e806d055a16e4145816906d20b5e2ca86df0b2e19f415cc63b05350ab602e803d212606ec0d681b500da3f641aa828317120bfc2ec839285071acc1a3830884973e8c15c82bb12b50176036803d004a0a2c0b482c921561ad4018882f00ba036e1aa82d7171101b6012824b007a01b43fc90931fb2012c11385130406156c28f8369055a30141418025007a092c03687f91fb2424c02580da855b092c01e802500da1fe484980b5037606b41c0814a80db0da40588cbd03c2) (ReplayFast.packedGroup 6 0x422a443c88d110d0c5658f8315168d22364468e0d1ccd07a60f487f892172a8c74a8ac492130d6c1c183e7001a212c2cb85950c76230e12c8fb490970964425838290b324ec0428a12909746348628fb4908f01ac42388288a57071415380750a55208e5668cc715e11fd60f18e8a8c7718ec862478f8f1e292230bcab515ca0c6c56345ff8fea4112039c0730bfd042e52c810a8bc3039428745df93c60c9c4e4438387c60e0a24fc8591185125e22685de87c3031470343838706096401288fb07ce19340dd837b062d0e0e47d890907c21b8c31986490be20dec0dd8fcd03561c9c12c83e7001a0e0c1f48547104e14bc24b912a87071b8c31986490be20d9c04683e7001a176c28285b30b6e23fc45e91370c2e09e41c1848f0bc2212c26a8823093e09ea484c25911b5200e5618802920f0f4c0e249018cf217d247fc3e7001a16cc2da866091fb23f4481435f8da20d7a18cc9a9159a0c6455b48fd979224d213ec02504f923ee12c834a84fb3a74747827d1c3d055e0ab8bda91f3282419089f891ef24d449f8333120523d6115908b045d131e03a81c4893f0dd424f8925098e29ca475c8f511d6273247ac32d064a2d4a479c65906a523c65628d1d154523be5078085126923b621f84dc91d70c9c4f648e9949a2a1c5378a81098e248a473ca491586294a472c1cb1211238e0ec81cf11fd186630886190a5d055e0ab87d291c301f404a48df87c2236a42cc8df065e216246fc9070662243246ec815138d236e44d887a91b32a541938a7491af45dc52a48d18116021c48946e58dca234246ac3a91e89234e1b186c688a7114c44548d18dc2167a467c3e30b3d232e532830f14dd232636b81548807100c0e248c78c760c2a462c08b14a1230e480892b06662482457c3c511c9014e01480529047208c53a487b90f622ba460c5ad161d22fe1748edc917b08e4170489f913e0e0a45dc43d09b90c760e280ef063919be292866e8ea71d4c51848b9950e29bc19d8a80892f1a0433a82b882cf059c24b42b1804a0ac245bc3e703f603dc6d148b38cb6124a458c18b03060712429c51321091fbe5e68472856305a442982b1111d08e607482388c9b0b247e68c2085a30b4408e46318c9a18c421487ee915f263c1878990915b1afc358864890f70ca4531481190f620441d983b91d5122a62a385ed0cea166a2eec02504862e8a2afc57d073d122e74984191d2d100e24585dc85bb157c2f880ed81da03a420182dc914b15f41d24019914a391c00c8f32914b22941da83b71ca522967a783b91c9d227e19483231341123e1a18e5c89031204247489b86520c8c18889bc91131b7432447c98be2188a2c0c7c909d915f62be85809107220c6f6488581ee42ac0fd488388fa30fa015c02b006600bc70f475d8eba3a0c1798e9e888f332c42d434b888e0d2c416c325065a29e219cc61306710fa61b386330bd9054e1f481528c5b1b7441642b986ce0ae2240c4812236394a240c3ab0766391a18ec48108250c5e316831715620c744d040db8c8a191c06d466f8a2e166a015ce4700563a4a25fc1c901fa12fc337487986c614ba439c51320cd1e5679c8f47075a39523adc3e70f2909fe13f875a84f7009413d400f88f2003a0afc1dd02bd1126012844890e30094790406d852a01b2433c0251585218e0128cfe8f0700946a045bb804a1e0a144c02505110e6e2dd839a90c300d48be4479923a00321b1c20b06c50b0e161847880cb07b40324843899a210a07bc02501ed1f3e3e784bb147d217651a87cf1461216619a895e909f3b7c79b82851c8d18e60128e831d3a0a1470f431f8c7237520f4c1e9163e0c7c5a3484d9e723b7c17b8e92907f208c4e6832914e920ae191832913a5208e192832313290e061848ef30fed0c161c08812850f0a1c0f983048fdf10743f78f78903f0ccc4fd48198022089240ac331065e27621c0c381065e0cd45a9481394ea2a5419989948ad7125c2b5870e901b0cb45a34805864e0c944f1425f84be200e192830f137d1fe65428de114dd08e607681c4846707bc11c823317591f8602f87e1076a0edc61147e19b3e0ee460b416582ca0ab23e7c4bd09822de2367c4b50d9d1ebe3d78dc7075637323d7c3b9075a3842326cf7f0c9a3dd431845dd81de17723d5c4b5096e28a2367c6cf2076296a25cc6cf097213da3c7c32714ad1d867158db5135918d62cb86df1056200c31a474d93161d843a682588ec3262c36f8847231a20fc630839110811d3610581ef0dbe165c2ca876f10591d1655d89a886931b7c10581ef03e60d22207c40f05351cce371883e8e57367457643e981ea0fa237dc32b06462b421d0c07907411b1e36082248cdb023c048801e8cd717045704663896a2b4a32fc35b0d8e0d5223fc47f09a90c5e1978317133d197625a89ae86bf19ac1af44a7894e0d6a31cc63915a20cbc4d6463986620cd44d0462d9492263418c8a4486c707bc1b146298ec20d522e0c4af15cd159624e84b71405125625a84948ac3005464644ff85be2e2a26dc99514ea0c6453344ad896e12bc4ff449b951612ac502449589822812223c32906460cac4e8440386ca07121ffcc2f20c1011610182010a2601121e3c335065e289a1dec197213d0e066f289cc86eb2a5c5618a7a86b300945f98cfb050a31da1a5c991064e))) (q (q (ReplayFast.packedGroup 6 0x27aa13bcacf00620f9c13b8ab8856b2bac15a8aa68fdb009c3f647afa02a17923c7ce2d1b860924728453b8b2214ea0fec1fd11ad1ca605788548ddb33e4483458380aa40f4614456f9caa0ee479c456b804a2b344948aee8a8721fc15a865a8a77163c5ac4077961204ec03b81c48a572aa456c8aed11223bf4560452980620f9c8b94519910e11140a8436d86da1f321a0c6b50b0642aa19fcaaf15a60ad457b42b1896e2242076c02501da283a12ac44f111507d6012803107ce315a0f0c4450016386c2cf80490b3a0cfc42b8579089a26120dec37100861bb20a8c02511e504b6440803180620544096819104390546096803102a201fc04881f5025a06f40e0803103c214ea0fac2090ee9078603f91a70ee9054610e812d806204b40c88151025b0f940f0812d006211ac1f3814b21ca02440478851032e150c0fa852903e20d0413c859d1d0a09ea0a8c3db025a00c4084810f03c20f9c3f782b1032a06da096c0311316096c2b7803b0212054412a812d0cd905460188109021e054412ac8f504a90ffe3d789468797381c7b48e611ef60a647be43778a56217c1bb41b781aa00643a98d1280f30f4403c83cb036d0c461918311163d04e61f38884806311c42358139006207845f08e1d1d163ed210cc037043103b65068a14806304e412d803903c2096410581ef0062051c0688039013601bc0f0901f0a2e03b209cc47108de118409c82bd03c203541ff8279029602c462a846b0a321e3c0fa8a5900f6147428a85250ad61ca228cc2bd03c2052c06a80b3015a315423583e700923234821881b0a32135c689478f9cba1e3a394c4d70fe104e60f080d501621ca452c851503c20af409c48f39c662b8a394c1e101aa02bc05682bd18aa052c12d803b0e52129a335c0790745197e10581ef1d162c9c27545c191e61a52246c5c10cd50f2e24683a4837f144c0df40ed9d162c9c07684a6869b195c5b6431b86362b1203bc077069a0f2c45e453b832e22c432f86b10d721a52299caa50a663e0c29d8f808a6714cc29a8f84920f3d4c70c82351e2d014e0298029175123d60f887ee87df0fbc1d98f6e915323d43f5425584aa07cc3f743bb8776398c73f83b51cf10eee1dd8f81076e3e7a1ddc3bb07723dea354c6b30d5222a2448c90715d9206e1f388908edf13c425b876e8803100440d81d112b523960e488e4929b1b7c7818694929740840a9481b8802206c4e64949876a0eac75c49479c16380c1d98dc4834300940d049438ac21cea3e3c0f7127a0da414d45fb8bf61f1a498c8730092386c31f8856838f071c0cc81768cbb19744d4481b83b2206a46ccc6902391c8e46c87228b83170425d8af2925b009458e4925884a10647a549218d1e151c35b861c923f370c11e8e38923b0094689436f86de0dc47b349118bda1712486c4e109ca139c5b248f98cf60e8a420c5b91aa9144642088390a21047601b811c84530d8c114485d88e2187a18ac31508e5125624a88f914151f3e42e8a350f9d242651e8a41096e2e3247cc4b7152d223e7a4841f1ea1212614a8848909f3b646eb476f9446127451040db81b63432399c025109d1a9e2ca876e86b3009470a41b98d9a06e211dc23b0d4d0cf619e835880db06d403645238a461cca394c1f70e5121a60fa88688cb700341f3888e835b1aac0d6456b8cb615aa141c67d05051dbe0f9876e901707cc405481783ee205a3a5c0250e9513ee59c8b4506d62d0a263c4c709f50f8647c897a85470f84730411584260a8a086c00912e9007e08a810d003d241e2558a1291c7021449b44c783aa238a201c403098e2eca312c0610c4a04bc2d746a78c861a9a47acd070ee10e1625b8384913b076444e44d98076136211cc23905b51c460e580850e212376116819891b30d9416d416586ca0592279c457229506c60d884f2918737c40628e4091733f3c222488789fa18c2425cd3f018a221a20dcf311e72106c79948479ec210747b646d59c26031436a463b81ce125a2c0c5810c41128e51784a30c7520d66e88df505de37fa40ac7ad1f611fe67708f4d049237e23f7c83521ad1d4e03a8c8c8b8b171414d40bb816e02ea24dc56509351cee6d28d628ac31034820856116d91c5638a89068df73d741d68e5a8cf7002433d45c586c617122fbc6570bed193625e84bb141518f67e98b5e8c7728bc3a9452b9ef639e41d68f8e8947128c25e8a388923058c24844038af24232076c0ed05bd0fbe1d683b91f250cc6198898887071bec3c74335827618f422c840317f10c567eb84590fdd095e419904483d31cec58541af902a2cf419a88dc82570e0c2388383121207741f3800d0256212c2cb85950c763ed412b91a71b122c9c5dc4131862a0c9c1878b2e825714ac48483830256362412b822f0222187c08481e908de118435b90411f6a1e3c46c905d004a3f9c17088b920c6462c53d8a7114e6182c1f7412b8a560e0c484904503ba07a459381990d6e23d409581af0df204c4745846b208240748d3863104ae1fe2295c90907061934088810903d2077423083d9108e05fc1aa83651186431409786ab0d7614ac3f848478c9a24241c1810f07ce05f442380968c9b0e0c48481dd1d16230a0f4c909032a212c1c18909035e077459386f902623a2c1f3846b0d6e321c44582590c9a30fc0f4488d84b2) (ReplayFast.packedGroup 6 0xf940868077004a03dc018875b04b60364089831681b3167c086875b04b621cc058807701ee0a8401280d90062089c312831e80ef043403b875b04b501de2bd859f00ee09b4086829707b6402c3498d1284db04346d186bb0b3e0364018823191120d2a03bc59f021a02c41b4823101b200c406991a700921ca44398be1072e09b46d186bb0ebe2224239807705be054a136d1a706d2096c0588297044e356c32c813d01a600c43af84730d120cd20fdcfa90a5e086c16f410d81b215ec1368231006204340fd80092266096a0fdd13503f61d72118c59f04620d4488142318b3e08c41a88d5a8463077c6ee42118dba144431641d983b243a40b54157a35e11f4292848508262dac07740c59d66055c76883b51d9613f46ed8eb71d9e055c7688eb3018a3a7c01485cb17b222bc108415784623a3474f8025018a376c12d815701820b22118c5491d6603148d38e29075a16742bc8ebe82af3b3c3d48eb6818b376c0628ed11d3e055c7148ecf05323ada0abc1571d7e031476883ab1d65055e1188e8d00720f9c62240c59d3e03146ed824f1d9d03167678e9f004a376c2e380c502ae3a32062c0c5234e38a2062cddb0b8e3b3c74f80c51d6620ec75b42319bb63b3c2e38e9f004a055a108c537049e401c1c5415782ae3ada020c23d0aa6010401387190e5e1ce410887310dde14e41fb83210461115617280be836706cc62e83d50d661152126c6df0b2a0f9c006859704b6444c09585d7041607bc349867d049a21e226ccc3b084233aa254c5ef04a90dc61da88d485df207c50442b58d561acc35d854c856310fc08c4277804a1cf472782851e9d08ce1f38276837b0d9c395400586e2010c00287d10aa2093c60981bc83530d940d481b502c2136210ec83707d507867948e9305de3ce20e3c49d09522a5a096c1e1131611a434484650cfa1d7c349803107ce0f6c4398049043a096c12c85491b121d6c4888e1b0b3a01340e386270af2426c22c8931088a0d3c1f6891d07ce04b442f82b11a2614ac27c81f50f761edc3d3879111e2416415a41e188d2119434983db0b120f9c3c987ed046615246c481e11c091fb62c482790f2700c43c98025063d1e4e018867b15860c1233dc03107ce19ec4c8477584e21dd23afd1a704b611a4018834a8df7469c3ae4687895e050233dca7714ea29b40ea836a8ca71a44444425d84ba01ca16cc68d087a0b6435b912b0aea321c2bbc5470bea15dc418463b806205240a388e0877b10ac343435d886a410a05fcf2b0c7602fc72d80c51c0102fe7958f6306ba172c7b2863b05960adc2e380c1004a0ef404c859f017e1fa455143bd9ab6219404c435d877a3bbc7958f63048614e40128f5906ba1cc43778bdb1eb518ee70083bd1dde3cac0128f630f523d6a10cc1490431055e29c824902ad18963198888877b3d643128e5b0072469c7b283b507563d7c1de8f5c8c4b01fc7ac83b9076e1bec7b28f5f0a9232a2302c47d18f917de45b8c208bbf1b7c164434f8c0a21a440b834e8b8b3d4c6fe88a91e79153614d85f52272201a268c3eb07220e8a0f4c1e9064e0c944dc44018bbe201440643a18be21894832416b819605ac20043118622232a118c04104621fb21b3c3e3017d0b8e006800b002631a42c2421f91ba31a41704115837e152c3c940bf87ae13441b386e105c614041f2846508ba02fc1b485f7171e0e843f8800d08da11bc1a88c690b8a18ec33d875f0de61a542878653043e14bc2a68039022a40823afc3e508ca117405f84d106ce0b8c28083690bee2e3c1d087f122f6297417884f28cf711b479145f786ce0b8c28086e109a217dc34a808d179e06d446f463b85c6140426885808b8b147428a91390ebd160637f863a89e7405c4a48ead075e3aa205fc4f3041607bc23786e108ca11b41f2893d017e16042a5825b069502fe10581ef0a0213441a8836705c61b8434a88d70ca63c3c69085c5117a0b8402580be8b8b37b441a81430bbd146610581ef0cf244e42e244f388de11b447d436787c6012417184d10cf6469c2a48fc300161a3c1b38d9d09e6104c28c8d128cf70f8c347867d07ae0b8c268846508ba01242b0875d0a3303dc1f1868f06a20b8c28084d1160218c428c89691b1e42ac6ad863b84ea06621b3c2e30a0213442bc8faf03320f5c7fd42e391b2119431d857905c600c41ef88f885c7236431d857908ca1404171875319620e8c0048d890d1e033c1b388ad067a3a8a171c63b07ba012446c83d307ba18ec42a867b06d20b8c49e8cdb05d2340233dc8d90c7615e47d784650a0220a40e28255171e19ec1d247e184aa071231dc4d10322006407b87e108ca2364370888f171e18ec421488f88ca236437084d1111e29ac480913907ae0e7a447c29b1e1e14041e988a50012033a20dc41b124a223a46cc46f08da13441f2846511b224743b040e181c20ab2479c7ff0d2900b601680271b850e8680083a10331237e634819891af13340b186571b3a1b84280869503320f5c6584891897a12dc5704887959a022c5114885898212dc57948819fd6462c8a94339841607bc0f9833890bf217c50b8327141d217e42f8325141d217e238897c90ab15e464d485190a21b5c4d3485195261b4c54a42db886a32e2033ce5d091e019c16d43079de60c1c2f8852e9037237c1a547ef864a)) (q (ReplayFast.packedGroup 6 0x99e1c4858700ee0dcc1338c79006e41522c3c077234e0094330825b05910e265ee8d6b1b66161c65583870f0a1cdc1c487248b0f340c01285870cc3139c27083e307b22b622c3cd03004a139c270858707b60f9456c45878b0e36e42a48c9119ae340c2ce85791b0600941cc87890e8e1f04145893c8c771a94271819f034a1a6c2708aed12e60b0c5c1458797ba18ec6558661185600e46a4853d0756360c1da8da70b0e427a330c3b91a9118ee31d8d0284c7139c27282628c7735245ee853f048235aa1c4c0251a050906012803509ce139412080431f5a1cd41c445878052064c06283ff1b2e108482486f10b0d088e855825b04450dee46d85e306950af611582bd204209e215ec03104560d2c31d82bd185a0dec058804504f118ee018889a85c70774018810905c513ee32f812a865f0cbc4d9832516050cbe2388b13064e2c0a168d0cb13bd074e16884fb065e0f9454080311326074c1f38a830db218ec85990ae865f00c427d866107ca0cbc43389de8cc313ec1688a4d00620cbc4d2463b804a2b8c1638a4c85a30b4427d825904260f940188325100600944d245298cc214a2168c3e702a20b4431d846d162118ee56184fa85a300c44d984fb06662c4a06ac03105a200dc06a44fb89f600c420044fb89f611b45a144fb958e0f9c5a2858f006227240ea84f1004a0f6c27d4635804a163457f43c98716010c1e441cd90be07340e5893482af03143218e9a808301040ab4511808214421ffc04107fd0ad602082b485a30104168425d80820972039c04100e5045602081148a9b01042a642d980820b62268c04109a109560208254823f010408f4239808208e2313c0410d8d0b5e02082d688070104201431f80820c7a311c0410e29178602085e08c3b0104480431780820c5a308c04111a50a9e02082a68bef010445e45f5808222922f9c0410d5117b6020888a8b070104458457d808215f22afc0410abd15de02086348ae3010442b402180820082207c041081d06b602081ac855b01041564557808220a2155c0410555154e020889680bb010402e453980821a9a294c0410f7d143e02086c08a1301042b844ef808217d2276c0410be513ae02085ec819f01040674179808205e226cc0410a1d01f6020807c899f010427744ab808213b21c8c04109d50236020808c81df0104077436980821fca1b2c04107210d5e020902e8537010414d41c58082071219ec2cb15850bae02087e0859f45ec12d428d905e42aa08bc6b3022d09c602085770ca108f600582d5070108ee1b18258846f01042bf8900846b08bc11d823d046a08ac86083b90dd908d611d8237049e08d478a42378476382411b8dea847b08f411d822f045609c411b90211b8109c6117822b2042372a11ec23b045e08ac8108e3a847708bc115823d04764084728423b847a08ec115822f1e1a43041dc8f52847b08ec115822f047a09c48108e3884e308ec115822f1e1a08f41dc90c11e2108ee138823b1bf909c6117822b218108ee6fd822f047600e448f83b91bed08ee1158201045d07be2f8861d03d7209c2fc410b8082042a0e0c8d111c6217a094c4ab0251036e2dc84ce80bf010434680da808307ac0208bf30a5209c461d82f522f63402020c04103d6017c68091a303d6017c6808d3b19b60b9c61d405f80be00bc0f581c10a6e07bc174823b19b61f448ce8ce30eee13641bf404180fe07ac63b833d03d6017c0e081ef00822eb20f5c1ef04160da412c85f68383017c0f5828d03820d5c1db8d98838307ac03f8cf7059e070464e42cf9b620a346718b96851b0a3464e8c63059e36c469d82eb1a310b3e1468c9d05ee318a146c1eb00fe33dc0e0c6b906ca1b0c0e086b10d7e14241a98c2d0bb61f1a0f5ccf7004a07bc1b2836903d6307468c8cb5199a0a341678aa08a573c8c01889048a531dd45cc45118a8e209c2fa44a980724022221c0430aae08d46e743ff8862055a1f7c0430b05050e1ff814310210c7623484d6823313f40cb82b081c717c4348862280a7014c1d583b31cc6038607180530756038401b83ee81c3014c1d5805f063a038c08c8f8301c20fbe1788eae81c3064c07084428233014c1d580e302320bdc757411980a60eac02f831d0326038421f819300be18ec08c406f80de3f8218ec05307560ebc7bd40e380a60eac1d78f7b00a60eac77a805307560ecc0718e6281e3134c26680f081c700e40cb8d1101362f8401880d100de3cd470480f71f6240ac757814303e9014e0298e6f0b120fba029c05301c60262158c6911175038e7b783b5032e3e3a029cf6f076a3e3c0718ebb01a60344158819700a50ac66bb8417085610847ca8f8d0bde12a418e40539ede0ed47c780e31d7614f47a1802500a603ec42f40539c1e030402980431f0d038e6bb80370326144415880e181c603845cf4511832600dc6bb863a89f314a401883e722e9125e2c88b3e843309c410c439d8a6e2f6a18bc1ab062d089e2588226816f02dc1ce4453839e23921cbc04b10910dce03b8c6c86df0dcc1b7407787ce01da049c0370126061c1388664866b076c2788177006222720d6c6bb03590c7e24b82a6857709c415d43178376114a150c98d0062246a136c6151eed089e0ea910482273c0c1f3800d0dbe1a543088504821b065426e40d9918a217c042891a80ef) (ReplayFast.packedGroup 6 0x2d9c08683b902c611f426584cd16c2083c85a8c6a841f006c17b801682c7139c27084e316ce058c010801b009a083a086c4e309c2139c5b3816d0036005c1d683b906d235f4265849100bd00860b6801b002e00841228299075a0ee41b48d7d0d1a04321b9c3d90b3d0da60b6801b075a0edc6b9424580420f8c071c16d0036005c1d683b9076e35f41228d728043038c01082da808f139c270846108be275c1908b688043005c2208017008e005c071802107b221520bec5470d0217642cc40218af2151c39d80210b31038e00d817d002e2e4c071816d00360ee46b28d911a3e03743ce874304c62f5a17bc5790922216a071c01b002e138c27284e10e7e0a6417b8b93071a002424180e307a20f5c1ed8bf916fa25bc0428a37099a13bc30f40e38746145407142f7803605f416dc16d00360ee41db8da08533110400b426787420e9a023c43b0bde011a122c68d0b3d083e24883ea840f021c42f41bd8f0a0f2439b80870e4905b600d8d271a7a0e1c3bf878702da34b437587cd0aa22ed40be90771a8505f600b85470af212442ce416d802e0e641d983b11986350c69b85470d1a325a04dc38704c62f4200dcc0101362f8c00b8c07173600a413187850e06006c09f8bc3045609141038be88037307c00b817d184a0ed460c8c071736098c3c086f109fa14f404d8be3088205b4608801b08e62fe439f8bfb01bb17a406e83c080371394320801a82fb005c04d8be3088205f4010844682fb1a3c00b409b9802026c60c83b5184a005c0be8c0d0af2151c1ee8bf48137026c21e801682fb026c00b817d087a30620bec3a91801026e60f809b1832301c600842702cd026e600809b084230440b6c4fd002e17bc0b68c250756303421b847d1722005426a844d0d0617d20b6c4fd0bde1a342238c8708fe175c277409b81362e6a0b3c2671779026e6038c0104c61bac3b88bbd183d005e14c8389002e05f404d8167180234dc2148e171891059e04d817d002e0a641c484250cca385c60c409b82fa005c04d81671c2e005c04d82f707120da40de820f18bd026e0be8017053206f41c484e309c230046a18d370cce0ebc696807105b61ec4261816d0d96025404d8c4885b71bac17b82631a4d083e1da8c6a82fb005c10783730062005c14c81bd02fa30046a18d37189200dc1de83df05b634ca1efc3890cce138c270904d0f3e1ecc261816d0c0d0b6e01882da877b005c1b9817d0532300462480d101a6105c06a417d80620a641c4817d077a109420f86651832361c01b819110ed0ef60148389076a35641318fdd08f505f60de8c6b037a0a646128cfd004a0e246d08425006e0344069803109c613941de8d9110ee10d40be82eb15be102c56e43bda11e0e221b9c2f507110da61b48373076a35621b9c1bd1ac90da61318fdd07790bde00b820f837a00cc5da4167853206f461283b5183100ce5e583b517ad005e1ef819700660f7c0c98c49002e0e2404dc0390135005e01983df032631241c484e3002e10c4699820f0f3e1e1c0378cc30732427c696409b85ee320a00bc4fd09ae137432b803307be0dcc04d8011002e059c04c84e509c2034c1b48cdf089e0094574409b81360f7a1b9c03307be064c62484fd0712139c27080710082025469983db08462d82019c3df0066064e01b8193087e2fb2019c3df071200cc827840d071200cc82784fd06e610241ff8c58881310ac1de840908ae1dc21b9c389006606f421c842b06e5115e3758263178910e663583ab18a50dce0de838906e603846d6440d89fa06f41c48c4f1aa6359421584090756353a019c02900662e821efc29918020f7c5f1829900660e242158c0706e6307a204c4e309c210c423e8b7087bf0a641ef840917d10f7e14c8389081a10e41ef440985e60e221efc0e70a9d0a660de83df1a86349c69e8bb50532337a1efc3df071215040de84e5077235942048bd687bf06f41dc8dac837b0e240de845707be103401783ad0922413c6b785790b3a362c2a48c931aa62f142a8838704921bac2f3440d9822413c0148b9a87bf0e240de845707be15042728c1f180e10245cd434d869a10321efc38908ae150427384e309c20f7c2bc849100920edc29a83e507b63be45b3890d1042101456c847d01162d841758a2b0312199229ac04909ca14d41eb863b08fa366c6ac8409179514d61f5875308ca117428085ec8923139c27083e70cc20f641f1808712c50f7e22b83ad09220f7c330449188ae0eb42cf83b70d2635ca22bc38909ca34f46938bb50a6a1022207c5d71c350f7e0128ce687bb03dc01284e709ca13842ce85a10b8e176432d83df0cae103c56a83dd15d10f7e27384e309c22b5c1ee8aec86e711ec133cfdd070d091e1238ba504a2327a123c247048a2f420dec1bd19620f6c13341bd84ce0dcc2cf80310922337c01281bd07be21bc44c8c4887bf139c27286a707be115c56a46a789c613942708ae9212e2bb2248c26707120dcc2cf803109ce138c27083e507b61d7c56c8b6716c200946ce842b10de30f2133c37304ce12442cf86a71962424449e46a7804a02640dec4e309c206f2332c4250856317a248c3730b3e02641b3863b1b3a311401b80390eb90dce1f1837307120f9c04c84e709c61384688819119e630f421483d9196224345b38b61080a12421b9c0250cc1)))) (q (q (q (ReplayFast.packedGroup 6 0x26e047804480cf019c022408f804a1d72033c02500bf40843ae404d808a009402690c10eb9013602680450de6065c266802500be00940a98e5d0afe019a026c045004a0d44276804d011e19fc4a58095804a0062047c351008a0094276804d0d2a065c266815300bf080410180090a2a01561d28480809b13b401290c102a501161a88037001a01141648c2101ee177c3c1867d05ae15c4436829f0ab61eba022c351006e0d9c1c1804d02a643041008203001214541378055159a24d45248235008a351c8488471159e2b1430d89a080ab0c8c473404d86a23f3c61f8383009a11a4563404d86ce0d447e780550ec61d64580804c80ab42a41918a52809b0d4455f82cd1f9e3fc45c78ade808f227c23883828083211c2458f60806f00dc02080470c2a00c4167834a808f0154023803701a2023c04881df0de60d440c1804d03fe407c81090ab0a26202c12c404d806e034402a80470b0629ac04780910062013428f85170a5a047c3fb8f22809b01540238351006e29ac068808f0122077c01885f70702013202ac0410ebe00da020c03701a2077c1f380d506a201048d380490bee1a3c03b815304b604e2020c04703be0d4401b80d101aa023c04880550de6060c2c180410fee08e402f85130a2a1bfc855880b04b2408409c815280bf015401b808f012203442c181df01aa01043fb8031203e0af412d887a808307c40fb804102a5015601880550a3614b4310898b0ef6236a02ac03701a2023c04880550fee160a02ac03722f600c4026c25b11b5011e0cb8037806e06541ed8047008200dc0bf8351004a0f9c1b38c2d016202bc056856b03ea007c0ea8151095e0c9427a8abd15462b143db8efd0f222b2c88b838f2135011e61681df016606da01bc03718aa0132020c169004a150a01bc3e7099a134c6168c550162121468d848103ea054407f8810806703c461f4017806200941f389ab01ee26840fa82c70ac60a82001c3e7001a000c00b860d003719d428840178006151c371864509d61682001c3e703861b8c32487ff0c66469c12d8553025500060008d27008e0004644801b000635640c98016800700040238c890006005e1788c4e8007005c001843301ce137c00d40038002357c02a80471912006c6a98003008210646278033006e00c462240578062051c0a482ba8007092401484e309ca017c20c87eb0ee21de43b9879b0e061bbc1fe83fb0006142c02b832d2069017e1d48d6e80ab00045dd40418842412c3f540338a6e00a41bf87710f36006c27184e50bba33b41fe80d70e0d000600080331a6633b40208c930a8a09045e24041800200cc67680411ade01546c88bc504c61bac3e6855d1b15015600b854b0af20f72020c1f1000200cc69980170756364416c83a91b0d00ce0198bb504c61e1437a877f0f0e01046a186eb0f9a337c2ae8d3c8083005c2f7801b19be161c6618443073232cc69681f3236215e42b9848702fa0d8a019c0410066005c219801b01362f443c280290e0601545e186bd027e319401b8cb880ab006c1159003048d01060198017086617bc29b8551070e1bac3e68621008219041238566808f005c8bd801a8083006c00b86212006190411585668067005c2198033002e151c00d8dad01c20ed40208d9a8067005c2a585470a2a10cc2f7801b070e1bac3b88047194a218402a8d7d00e23fdc7fd803309120f4c21382eb18d6034c0c390cc80ab006c00b83a902323682023c01700360eac1da8033023235ca019c3870dd61f343c287030aa2005c2a585470866006c0208c99006a00cc1fb8249055d008600682d88003000400b804718921104010404780aa41243ce87430002011a02ac0010036005c20b80211892107408c8d36804300041f6801b0326008406e879d0e86011e1318bb4804303d400b84e309ca1384684873f01ca018c5fc8021231611bc5be402180360474624400180021064210841707da011c01080dc808f006c352819f034a1a6c071802904c6010c3c286eb0e061cdc3e6810d02c6310c62f81f7008e00e461882490e4a0e741618054808f13f400d84e709c2017c5fc813502ce02540238b2a82cf138c2708b3108c2117c4f38321170904d627e82630dd615443e6801711761a346358bf7187902561cd818d0366188c038813480bf13f400d801709c61394270890d16fa0f641ed805f16fe31ac21c858b00e22e045c7809482c7006c00b84e709c6139401b81931a2a07dc39f80e500c6099c5fc918b01762d8a086c01b18ca064c6cd40e380362e840c98bca800300043b886eb0135000627184e500420ff41fd80010a0e0dfa010c79d0e86026a00dc0e309fa006c0b683b70042317c086816d1b36059c6ac410d82da04342138d591b360e1c3c287030d5e2f2a086c02102da006c1db8c5e81c7043407182b1002d0436071801b021a0f9c1ec84e709c228ac0428962821b005c1b4885505b5038e07182db002e1a3c1b9810c81c7043400b80e30d1a0dca071c10d004205b400d801709c6139427083d902c62df41dc80e318d60f4410784d30cee1a0c5b8829b089a42d2107c4e109c613945be845909a9058e08683d901c61334265810d07b21264270847d1fda00840b680170bfa1a94350869b09c231ac6b290b502ce2dd45bc85cd202219a2086c02102da006c27384e309c2) (ReplayFast.packedGroup 6 0x3184022807d04b6152c7e1808f04b101f62918c6107ce003437185db0b664634022803301b60c1c0f7825b1f860024449807c81b701146728c60808b0f9c006803306961b8c06d918d1e06148c63090810bb6000c46d85b3026e183c2f88fd50256011400982e1091e011a06dc34b0dc600cc46d863307d21d9432840d7909e136a06ac24d007a0574089401b858a16542cb851f003618b2069cf370f423cba068c4110e4e3faa063c077215502e6042897e812700c408d81df01a9023e003814e811b12d45454003800602348c6808e811b0f9c0e1812b10820232047c2cf0ca1023600185f880fb0f9c0068355022e2e2a026c025125a084c30b404b828e052403e800d0432024c0258832806f013404785f1045a1a443478037017245ec15680d301a204ec17e80e906020964117808d041a01cc09080f707ca239c24d827a81730134018808f0d0a19e405a8025017102d6348868f0031013634780550066023c34886850cf201341a980b5091e006405cc0f709d21d8205ac08f0d1e00cc1a982d522be1a142f881f70a9644dc89e8505016a16fc0d68072816b1a141f581ad04b211b42328518809b1a3c02a808f08e202d42a58691009a1a3c02a869100e600f417f82530592006205ac5f108d61882047c5f105be46a4626808f02ca0152047c5f105be002c8d4820906861a3c72e808f0c2a3a8a047c5f105be002c8d48209002a0d443488881189a1cfc11686850d1e19e40fb80b5055a123c0188899011e13ca05ac5f105be00543488feb045a1a3c02a8273016a0154348803301720b74280846b03cd02e61e987f0816b17c416f80150d22220402a81f70d221a1433c87f1011f0e944d885150a99019e4c4832712fd01560198098808b0d8c1124041851605a4417403386ce011405a8041006600dc02a800d0696087430e4055807a23fc1a5404188d602d4022803700820b242ef878280830154019803700820d4463489e880830104022847100cd010602a8197006617ac04780b903ba010418b814a811f02e40ee80451d160c4202ac0330d2202e404781dd018e16bc05a805501ae39742c082372271035e0228046818f06d434881988173043c0c88351008a051c08481dd016a01540bf81c50f5a05e472e8046816b1a3c0194055808a44dc019404580661a3c022400180021c4a022c055008a096c019917b003101ce34286790535015601980730c2a0154012876080e701cc0198037001a096c2a586850cf2153204dc1911cb9023e3488b5c80e700cc167825b008a00cc2a591a30d6a1ab435d8055006e00341a88b5d041208ec12c8007001627a418483570b7a0844791405580aa0b3c0194055808a00cc12d91a301b9013607b8018808b1a44019c04d032a01540268045030a063c01986530c4a18bc04d403380aa00dc039893d009a134c0c781850cfe1a2c02a804506ce096411d865f011e0aac019899c811f04c4745840080e701143a686df009a134c266805506ce01cc2ed8185031e16d404783910255023e745831480e71a4c026c04504b6013402a804500e6023c0578f2301ba407c0c581830a26026e1c88258811f015403980450d1219f489980070476056a039c055006e00340398351011e24f407b82d6811f01346f680730a92015401b800d234e44cc06e8b5d000e002c344808f1602026c1708525118e031c200409b9bda178c200408f9f9e3f5c18482870c6e15e404d4073809a015401b8a6b0de602bc1a8803d127a37b4039901f0a2e00e40478fd721aa0c241c08401026601c4222809b9b3a1052047cfcf05c22c040999045080101ce6f680dd16ba100445c8308809b023c0c8803700aa01cc026408f9b12026a039c0450dbe2bd405985da80ab0d4402a808f008a00dc00680b90de601cc05a829c80e7023c1a8805503ba40e46ce80d70b021494039846b05c6104a039c055011e0d4405c80af01ae01cc58086310261035e0bf8109021e1eb42ab40b98172035c02280b3011e015406d80dd83ba2c9c0cc40db81ee1bea06bc055008a00dc006886d016b3ec410a81bb016a095a05cc05503ba023c022857b1ab609d40cc80b39b12096a039c05503ba023c022812f227a33bc0398a6b06a2179202ac055006e0d9c06d4055811e01544a6805506a201143a68037001a0d9c126886d042e15dc23940af8dba23ca056c549001d026e12d8044811f1a4c6a38054806700cc6f6405586a200dc1b3915c809b24f400c4045808e0134022805506a206240bf86890cfa15c42f0808f038a11442ab809b0bca09ac181825c81373ec4308881a811f0d4402a8045009a1a242f081bb06f604240dd835100aa011402686890bc219f40bf8195031200941bd810f02221eb4308905d06223ed423182a70835015635d8045031205fc02a81c5011e04bc118408f8aae236a02ac04502fe062435a86ad0d7606ec02a830b11123ed202ac3930c2101360238045032a29ac0bf818906a206446178037001a3974444834b1f6a04bc37b82690172057a022c351008a01343448055011d019e1a590d51f69015681082010406002428a826f04fa0bd415f404d808a0094033809b2182080410180090a2a01342668054809b026c100800b06a2080c28b82e1001214541378513000e4304033804d006e0d9c5ae86f314d6176c18687e906ad)) (q (ReplayFast.packedGroup 6 0x3cc28a83db0c4a0f9443980770b1205e40688d890c620544689816b11190346018825b04f200d433d8ac301ad029e1f3859f00660f9c2cf80c90dba3e9434987ff00920f6c4a18b6d0ac20f9425183e710e6167c15985290a9214c431286fd0d2601dc07080a681930f9c2cf86930062057c3b0802519821002053c0c104461fe47998df9083617ea050c75f18aa04b2046c5ad020d021e6ae8471159e0c944d5404f809e00cc04380f108de023425d899308da20b2046c08701e211bc23681e4810f126402780a1014e12d4232808d14ea1b44043869d0c962d7c5b783ed01922a2453a8927006a11c425289950ece0494834408788ca029c050808681930c9c0414087896a249c01a80870b22294a043ca750da2075c1af8a53010e0bcc3a540bb8c0218248a140a788d6266c1928a7a81430f94050803506e902861f280f1096a00c44ca8a7508d20ccc041404f8142013c32689ff09822a1a050c04f08ca1252027c499009e029c25e80bb09362a04084899514ea0324493808507ea028454990ad059642dc0d1876b0e420342050c0990142046440940a18cae21ac0504109814e013c05d84bd08d62a02050c5950b2e1a3c36f8035081e0a6c41c8c6f0105027e04f80a103350326018899503920f9c5498a75006a294c85b808b0ed61c84064814d01a303ec0b840c987ce2a4c01a90b70ece1e9c018899502420324041812d023103261f6840523062a2205dc0a7097a0f9423780bb08ca264a05dc46501760f5c53e40bb88ca11b40418923039202941f18a830da616ac1618a4c814f013c502846d009e2814237882d12f5013e24c84b70aca12bc2568657017625ec027826d1059013e32b8845009e165436f8597081e11a415c83e0809f25ec0278a070b1207541ed89fd006a0daa027ca070dae16244bd81d509e2243c01a80d910be44b417d89fd13ee170c05e8459140204941ac84c70d461ee43de844b0f1a168c3ef80c90b9e0f54027838b01d20e3c3758531014e0efa05dc46b095902ce52980350932418c524409b86c20bd4408409798ce093c1218de68097012c0848111021e11bc018800d185e051c04b8033016611c42d7861f0176011c04d8397045e020c4748167032209fa059c03306a9025e0258109021e051c0ee817f038a1eb401980972256189a04bc111009604240a381dd006611c40c88195006a30bc04b80d10c7a100c68940978c3e039a025c0b304b2012c088810f03ba00c4006819502fe033c28782a880d71abc81e8bda80c30f9c04c803907ce05bc0198fc30402469c28b8f0318d231b404b881500d6065c0c58b8b0b0601845f7825882df0f9c0b7818b1c2e16e42da84fb0089024e1f3805481230244049404b8062012a0bcc4790519046630a811882db005411e4165837605920b5c15f10e905a60f981fa825b1a3c096411583e20452080c0250201059e20b8efe80f315f403c416583560952086c72305fe0432094c11f127e022c48c408394ae020c54a83e3153204a454e83e51256021c237899903a206e40b2412981062a541f283e31532295c1b3846514122a1404584bd0b1e02640948657098a39ec1eb845d0092377a094c083152a0f8c54c83e512560d9c52b858f141200d4547812902cb0f5c53f41298b56029409486970e21020e52b8165141212dc278808310a22a640b28a09039e059c3e184f682cf1db438b8a7881070f9c4958a5702ca282425b8083006a073c0b3910b0195059e0b28a090346343a0b2ca79006a00cc19d8a9c80c3018410f416386aa00cc1a9415f87ce038a0aecc8b064a0c9c4f8415b93120c94513415387163cd2073c0e7117e3b9a0a7c025067d052e01a803b04b5050e1928ad2805f00bc5ca8de3004638ba077c5b90b6a16dc40c8122818f17cc3ec868f1e0a13ba037c3e700de15aa058c47900122dcc2c24093804a359c4d5401781ee00d42b180170062009459d401781ee42ac01a8da3042e11e403780c70ac60f942348093006602bc01a825b004a00c46c68319002e12a41ed8fc90285024e30982b5067101be018802500de00d407b8563167501be037809187ca00c40128017135101be23480b101260a2c0e9803501ee158c063806f07ca0094246885f01fa13747648ec70b9608ca037c03501ee077c0588da3042a11e4616866d01de024414581d3215601bc318834109dd04e655882cb157104d657c879882670a048da411f810a081a08ec3350a4e288a00bc03107ce03044d589a122021f0c3b6811d0066217c00b90b6823b00c44d080c10cba418c00bc30f002e267a08cc6dd0f89045e4008aac82270d2c31288da811b071c0468a90821b0a6c1a384d881e33f9c54b84bb150103a62ce83eb0af21f6a073c2f308a9038e019859e81c300d46b0859c814701542cf408f88c21ff201ac025008d00be0178029006a36fa03ecadb13460ccc562404580660d54022825900fa096c022407d841601f404780e10ec200941f382a5008a463487c81e9014600cc0fc808707c60f64475816b0e121c2c2d1874f0e921da47de82892152125a070c161011e011401985d90bae0f9c12c821b001a1adc6b0834e81b70cb459e408f9e4601f6019807d0d6e023c03e80332255023e03e83e7001a175c022803304e21acc319825b0a9244cc434800b09fd01f637185db2102) (ReplayFast.packedGroup 6 0x202202dc2591aea00941ad818b032e143c02d85ff127a02441098313027223f202dc0f7004a021c05880ea80ab001402a404d987e04c201fc001000a028a015c001007900a601282ec804303241e382ee803f10f480c91390229007600080e2803700042cf4013820603e404f400187b20f9c2e385890bae176400f822b04b63584030801d004a0f8c009803f00620ddc42f801b192e1684442856d039a000449d894100420984238846b0269008647b83e911f900061b780250546047c4618537182a39a46e48e6d03da01a40218551073a030c01487cd0fa21d04375872d0dd20194380902523360b4c1fc812700021af406f401b804a096c030803110be0f8c2ec85d702560f9c006801b049a0d2429c8891004a013459d875108c21b54267834c80271a4c6b08509004a1adc2d08579002611a42358760803b04ac00f85d70bb2358402d85090ab6096c030822b07ce171c1f180210d261adc2d085791d821e5432185030fa21ddc009841708b210fc23482e9005618fc23d88171e51004e35983e7001a31d426e801d02ca005400982570089016e00f825b00c235842ec85d71a2600fe2bc88211ac632342d08121002a093418f403181ba011200fd0c1006a17642eb812b003e17642eb812b095614e459b846922c5007e3ae80e701ca043200ec6ab089a0a9a00bc8db0d7604dc2ac881a800b007c00e8017000a00fc1f280310066016c36e85c10932418c312825e80cf01e4335401f80620f94002805b006605dc00e801700ce097c68b801f0c66163c03985a50fc9019e002805b0066185400e801700620c948318521095e260202dc01d002e00141f28031006623ac29080668047057c168401d87ca00c400e89cd011a1f541f38b51159a005c01f858f1d3a0f9400e8acd07ce2d442c7808d110e00c400b803f0c0e394a00ec031003a26841f389cf011a25fc43185ab07b6271a00ec0050066016c00286dd007e028424c85c1004618cc03985a500de0d6400e40a180de008c02d801d03aa00140508657027a169422440a180b60f9418e80050dba190401f80310182170430a8fd10fae3b1c7568ec91bb214f4014832907de3ad2037c1d507ce01bc5a7808d144a18ac25090ec811b00cc002406f800a00cc1f3803f00b6001408c8107003a075451284b31555016e01883e702ba075466a87b90e3a0074002803100663a24033402380623c8c011801d03aa001401883e700660c4c0ad89c1163e335425980a08047001401f811900620f9c019831302b627042aa8b20803b32541f3808703aa005c002803100b618cc66a87bb0f6e1ee43d2874f0f221c740378aa30b5a174c551864110fe00cc194888910be17f430a86130c1a03ec56384b3085e007455e8659004616fc562890b051e445c1b6919880df2efc023405b80621d8200bc00507ca00c41f3802501ee021c00b8091006615ac0ea80ed0dae12dc27b87b90e3a0f341928abd0cb2008e3b08313027a2ac200fc3e500620f9c3f74005807e0f9401883e7003e00940a7806f010e005c04887b5096a07542c583250ce60f6c43e8aa30f761edc3dc8ac50b5a02ac38d87a50f221e341e78477217a0e543b0846908be0544564860b01fe10bc0b58023024a051429b83f30009007e0a183e500620f9c00f882b016e0c9418784f9133627bc4f989c520c6016c0c4808c816f00c441583e507ce14ec5aa8a7b16b2274c0ea831316522c3c1f38b590b4a16b42b18b0c803f0f9401883e7003e0c9405b883f04be2d440a085a50b5a158c5834141803e0c941f383e5016e2d44366803111d6097c319883f169623340a18591202617445a687e30fba1c843e58eed1686116c0a08825144505063fd84cb06aa05b48c5866d06ba18a205bc01f064a050c2c8803f00620f9c25a81d504ca0d6c861867317e205fc34f864f0f7218d43e5815d169e2cd433887fb0996116c8c582f506ba3b2200fc1430b220f9401883e7003e27344e780b70d3e1b3a05bc9cd096a16440a0401f828616441f2803107ce1b4419d883f04be23ac41e8633169627ac0bc85bb20261a643f187dd13ce06740bb87970f963bb44ef84cb06aa17540b6838f0cda42f431489d7003e0f4405b4179806216942d685631369050e1f2803107ce021c0a181790bfa06340c789a113521974831418f864a2b3433181d509721a7c2b4418d95a60c944d7414387ce021c27c858b028505e6023822b006238ac01f80c10a6605e20c4c5a50ac5061e74e82f11dc9061601a8480830729a42e7417f87ce041c21681d2811b00c40ed808d096a26ea011c37d1c16008c1e141799ea637f479e81791e6d05f65928853073e19ac459417b9e9a37e479d87a91dc1025e04b918082f300a41f7405380a608fa070c0e120c9053e1f38017029d05c619389d882df0bd41748e9082d712c4305817b044d037602580dc82b70c941898a1c80cf019c196815a82cf06bc536415f81fe203a096c07120d5029605281d8822320dc039410f96860c9423889de820f2d14083832508e22782084c4b70361041e5bd8327168903c6025904481c3012c1d340d7a0f20e8a069c0a71ff60062068c54b0f9103264bf833112f5029e1bc837101a502863dc871d18b501de559831b15b500fe1f3803f07ce167c05083e701921ffc024859f0d261b747d280a70af2))) (q (q (ReplayFast.packedGroup 6 0x39c0e2813b08e61b7c00080a30f8900ae12c80310dbe020c03883e307b204f4008822905f2019c2af874d0066096c00f8049045600042e3813f21aa1184235841100f604841608499009a01bc015404d8e9a00cc024822b0b8e140c3e98757066e022c441906316ed00c61ad80590dc60f6412c801f00a604cc02280310f16012c23e861f009901661ec82590106023c091801104520d6c029c079008900ae0ab86431bfe01ac79f401f80e60f8c02c802b011e1b2412d807d003e02441ec838f00ee11ac26e84d5009601e423e805280ef07a407688eb0b6201da048c0590056096c1f1807d003e012400080310136024448487cf065a0c9c23587ab1399026e321813481230f2c73e83b91f41007e00f88b50a960f640a8407d87c6096c02c80010fe2007c00087f100b200ac04d88ed0096011203bc09102e2271a029c131109614aa024c3d9000204ac105804901560eec029809d07c612641c78fc9007a01e4078847100fa01dc41181bb0522424c8318aa2813b0114024c3d9000201a41dd805307c63f2403e8049023e053c05680dd013a0cb409440ad807a2b0c097404980d2012401e8e50809301a41ec800100a63f2403e838f077612641f1812b013a012203ec00110e1012642f804900f90276234809d09b901f603e8745167613d410987b7149e045a055c06104b502961a18162803b014487b401380260072051c365024d022e0378441014501be052806f087a0352037c2b1227200dc36f808b012600043f8866b00dd029636f8093025600041a5846b164e44e415887f107460e7c07780150cae0c7c24940a3a34604ac12d8fab0c3e06fc0508224813b00343a68112811b041c19e810e80e703dc0464029805209f421582be8083003405740399d060b94748400d801a096c30686130cf213bc01b804108e2005a006c613007245ec347809d001a1a44306864500e602940208293040a1fc201cc6450d2200e434780a5001201cc09187f0801b183430980010019019e2be8066814300046a3409fa282022a047c0010bb5022e00090808113000436d408380023c0a040c46d001d00f62388025007a00d412c82131d4500f604080f7004a03ec00085f9007a00be025802e807b03ec00080f70079020607b81e303ba003c07d803d807a0d6a024c1cf0396037a01fc0ff066a056c08e402f8ec23a2c7514023804600bc007800108da13f4467845d08de19f41b38049128603cc08d8631080100be232800e8047151c00080c6801f003c12d8022801f00bc00087d90036000434985490046003c344867d1b12111422c823b1f86002c01f8049082900fe00d800f0002101c06085750af2426c0da8140805f11a4007402380361a3c860800f08d200d400d803304f2020c3ae814301b231ba007c01b007e00cc00780690d26008c01780810966022c727408180d2003c0a28c72805f008c349803300d200044398049007e003c2c48081020e051405586d70b260cbc04c80e9017a02b47238e511b863924298802f04f22072040c0010b1212bc727811f011202843438b330b5637e479d82510791008e349803300d2003c00080231462027c08f8e4f1c8e344c21288551ca9008e349803300d20004024803f001e022c72784a30cae008c238846116da2154637815c80471a4c0198069001e1a3c660811b0046051470f403f8066003c0008589010e217c01f80df01c6073c25988c1016e03a42a48d6104f202cc0bd403f80660004007803f10be3f6c448811f1c9d00760b981a30361003e0008025006a03dc04380f9001e0074165801b0066217c09b8acd1f3612cc04087b90e3a226404740818002009404382cb159600040198025010e1b5c42f889902a9007601280df001e03740ea8001010e1b5c07c80f7006a358400e885f01fa12cc82d87b90e3a0204047850d0145023e32b8d610d121a4c0ba823b029a04342498579099e0302040c0f90002009404380df0dae003c06e801d10be416c3dc87cb0b12166c0ac80e10af212fc061808f0146020484c84110c06117c064408f81f20004012808701be003c06e80fd1191003e01a800101f6023c007821704b1003e01980010092000407d80351ac221a400781b50df2052c1d384a6811f358423880011aae19bc2cd81590dce13ac89e808e81f3000407c415da0a62dda0adc1d7013d044679c83b51ea1003600681ea814b00340884005800a02920a8c00d02f904b6002812c82530014094411d800a0472074c00501d1053e0028858828b00140e040d9800a03620a1c0051c2d050600287a2827b00142684139800a23f2080c005020104de0028452826b00140d0412f800a23ba093c00d0c310496006824a822b001424f410d801a1c3a081c005219903fe002852681f7001449e40f9800a25a2076c005054903ae0028d1081cf00140f340e5800a246a071c005126d0386002894081bf001449d40dd800a240a06dc00512690326002893e8187001449940c1801a14ba05bc005125d02c600289448157001448940a7800a25b2051c005127102860028916813f001448a4099800a0faa006c0050019024619280da811b00042fc407b8076038203cc12f01e101c6000918c80df01ec2534069800a026202dc005013207c4002803900c2385c8d3902100aa016c0cb806580ca01c40534065800a) (ReplayFast.packedGroup 6 0xb2004c213001100160008009000a003c005803310be003407281a714a50036238846b000a0004007803310be00240168011001a036c83780e2802300040058acd064e2bc2007c00106b60774238802e801b02a400a4009803600240f4846f00120c9c58b8011001d00262368013001a19040044013800a0cf400c4009800a002458c81010162228c450858b03ae060c3f2869f0b4e16a405d835e801b002c006401183d204fc00c8009004e229c4558135003a0cbc0198a1b09661b5c04283850026004200ec46b03d1003e0078001155d003e00780011559006e0008aa2801f006c00284f1001e013200dc03d004a2002004c22b001100360008aa880130024191800c8033000405b400d8002290a004c00101b6007c00d8009006600fc01080350032003400e849d09ea1ef42d180cd019611c4011401d801a11d4004801b003e00cc01f80210032068c3b784f50f721c748c7832908e225fa006c01f00360024019803f004200d40078019005211c4006802b003a272a006c00d0cae3ddc24c84f50f7a168c0668023019500a6004801b003e00cc01f8021001e006423881a3001a00a432b8f77093213d43dc871d231e0ca44bf40298652272a011c0510171008600f800115990026004832b0031007e005801b803600d40008023000500660008a48800f002c0078001008a001c020800d0c4a126409c825f173a005e64a89a0802b0adc2d68755224a1f9a008c0850211002e27e800b010211bc003400b86ce1194370806907ae11b422e865500161fc41cf83a3003e00545e7400b85061a52004c00115a1001e0008760800b0114000c005000e006c004800104b50026002800104f20094001800700610016235800b000a00040088009002e010c13f401788e2187c00480010016001431c80110d2209dc21387328023009400480208017002c0128009000611ac008400b800a009420b806901d600cc42e8dec800b050c004802500020014716804b04b609e406c40018002444c61782590a2a00ec0b18017028e0524025835b0cb2002c21f854f0052033c027871e801700040a1800b0129005e000800b028600e2005cd8900010026237800e80030004007846f006d000602d800b00020022005c27d014a0094000816f0189002601280f505ea002a000c0250002406c00c4001800200340048e5d08e222548d284ef04b6206c14b801680130004323800d04120d54004913706b6058412c84690a9603445ff8fd5024a224c2554001800211c4003402986a61c1461781a90aae129c036825880030094001846d08e211a401480490b1a029c0008b48809f0a540854039804a0d1400c4029804a1624014804f004a00ec01c404f8b1200943998005077238b2014cded187e00a43028480808718e421587328073105c1a28cb9083500de003801a8043000c008c58f0091001e012801101ea00dc0038011006600dc0108043004a163c0014037804a00dc8bd80b4806f004401282e705e200dc76e4011809e0094029803900a600344908053004a45ec0084053804a002c0b78055000e029413e40118022000a027c0331fa2008408d4039806e00e2026c58b00050006000808c8093000408340458002021a021c001020900c600081fc805b000407d402b80022d3a013c0011635008e0008cce8043008c232802700660084007806907e20062013c033004611a4005806905ea055c0948e1e804711a40114021804e003c2338020804f0464010c0210047009401e87608043008c21a8020804713248c581628043001c0108022800f001c3ae4023899200cc222884d03c21014003870d025a0062010c4c9001600841da800280430bd474c40078016003c2a4802302de029489980072181004674983b91c3d002e3ae80210022009c001800f226615248608023000f001c00582592122058c0d681690dca13aa013c56f00d2065c088401180220312010c0c5014a004617380be800b004400181f904f22f1c39786eb00060ee400c80051bed0046008802d000614fc0fc8dc30f1e39447d68e470b923922008c1f900060a14179827f00220b947224005800213f404c8f2d078a054a001cdfd00060012008c48f00c500160008ee5004e025c7a980051ca6006427e80991e7a0f140de838a800b025c002819304b6013c7a74005830e37f4001cf530002000c79b8417000a120400c84fd1e7a026402183c507a61df43c28703002206042ab8d8c80231abc74e4005828645ec6a6400380023cdc2e283c5013213f4032801880030014001801100020612002c0050022011a00fc6c52272035a002c0050006000472e80110406080428a800907b20e8a002c3d91f91000e001801f08d6004401a83e302560f6403f8011008a45bc015808f0d920c140108115000a14840b3402b8022210200fc01f00220d2a00fc0110056015c0958b270062007c049800122de088411287f50a3a13741ec80d28063004403c81dd00ba04aa015c5b916e600ac00f80930c3e004402f402b8096040a00fc0350023096c030802b0022022404f801e805700441ec802b1f923f6410990930376022405083e3000200c407880448063006426e846b1e4500ae0008480803f009401e8b3a8023007c000848104b20f8c038808307b200c401986df0e9a04f41b1855f00ce004403a82290056)) (q (ReplayFast.packedGroup 1 0x8ac12c8471000a002475140038006002c012825900120032001c0010ec202040018007000201142c5818c801b005c1928cd2800b0a2c002400b8516) (ReplayFast.packedGroup 0 0x30002011a001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27509 : (runProg 6 (evenMask 217) (s27509,get4 s27509 0) p27509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5067,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2108,(R Z6063 u98 98),Z2108,Z2108⟩,⟨(R u26 Z2972 26),(R Z6817 u68 68),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4271 u86 86) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1089,Z5294,Z1089,Z1089⟩,⟨Z2328,(R Z6194 u98 98),Z2328,Z2328⟩,⟨Z3214,Z7036,Z3214,Z3214⟩⟩,⟨⟨(R u26 Z476 26),Z4734,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1383,(R Z5456 u96 96),Z1383,Z1383⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6398 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3357,Z7288,Z3357,Z3357⟩⟩,⟨⟨Z704,Z4914,Z704,Z704⟩,⟨Z1782,Z5859,Z1782,Z1782⟩,⟨(R u113 Z2743 113),Z6626,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R Z7766 u98 98) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,⟨Z964,(R Z5143 u96 96),Z964,Z964⟩,⟨Z2145,(R Z6092 u116 116),Z2145,Z2145⟩,⟨(R Z3015 u90 90),(R Z6891 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4353,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R Z5315 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,(R Z6224 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z7097 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4773 u96 96),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u28 Z1404 28),(R Z5603 u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2532 113),Z6444,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z7408 u88 88) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4941 u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z5959 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6695,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3703,Z7851,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z5192,Z982,Z982⟩,⟨(R u108 Z2178 108),Z6118,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,Z6942,Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4524 u96 96),Z353,Z353⟩,⟨Z1197,(R Z5359 u86 86),Z1197,Z1197⟩,⟨(R u38 Z2368 38),(R Z6310 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4798 u86 86),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1471 u30 30),(R Z5733 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6562 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7542 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z4988,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6000 u68 68),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2850 127),(R Z6715 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4212 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1046,Z5221,Z1046,Z1046⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6156,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3165 127),(R Z6997 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z5399 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6364 u88 88) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7211 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4858 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5819,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R (R Z6592 u99 99) u116 116),Z2665,Z2665⟩,⟨Z3613,(R Z7630 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z789 79),Z5039,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2066 104),Z6030,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),(R Z6751 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5071,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2116,(R Z6068 u99 99),Z2116,Z2116⟩,⟨(R u26 Z2983 26),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4294 u86 86),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1102 u30 30),Z5299,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2339,(R Z6199 u99 99),Z2339,Z2339⟩,⟨(R u94 Z3218 94),(R Z7050 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z486,Z4747,Z486,Z486⟩,⟨(R Z1390 u92 92),(R Z5461 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2514 49),(R Z6411 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7293 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z709 94),Z4919,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1787 u36 36),Z5868,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,(R Z6662 u116 116),Z2753,Z2753⟩,⟨Z3670,(R Z7796 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5147 u96 96),Z969,Z969⟩,⟨Z2155,Z6098,Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6900,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4362,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1185,(R Z5323 u86 86),Z1185,Z1185⟩,⟨(R u38 Z2356 38),Z6230,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z7129 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4781,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5607 u96 96),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u113 Z2536 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R (R Z7491 u88 88) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),(R Z4948 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1929 38),(R Z5966 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2811 63),Z6700,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4146 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z5197 u86 86) u96 96),Z986,Z986⟩,⟨(R Z2212 u44 44),(R Z6131 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6950 u88 88) u99 99),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4534 u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1201,(R (R Z5367 u86 86) u96 96),Z1201,Z1201⟩,⟨Z2380,Z6320,Z2380,Z2380⟩,⟨Z3264,Z7168,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z604 108),Z4811,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1481 94),(R Z5737 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2574 113),(R Z6567 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3528,(R Z7553 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z759 15),(R Z5005 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R Z6014 u68 68),Z1990,Z1990⟩,⟨Z2860,(R Z6727 u68 68),Z2860,Z2860⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4234,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),Z5244,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6162,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3198,(R Z7005 u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4668,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z5404 u86 86),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7217 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4886,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5833,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6598 u99 99),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3617,(R (R Z7737 u98 98) u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5050,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2076 104),Z6035,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2932 49),(R Z6763 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5081 u86 86),Z941,Z941⟩,⟨Z2133,Z6079,Z2133,Z2133⟩,⟨Z2997,(R Z6861 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z284,(R Z4306 u86 86),Z284,Z284⟩,⟨Z1154,Z5306,Z1154,Z1154⟩,⟨Z2343,Z6210,Z2343,Z2343⟩,⟨(R u94 Z3222 94),(R Z7082 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z498,(R Z4757 u96 96),Z498,Z498⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5490,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7318 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u94 Z714 94),(R Z4926 u96 96),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1873 38),(R Z5915 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2773 38),Z6667,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3680,Z7813,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5174,Z973,Z973⟩,⟨(R u108 Z2163 108),Z6103,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),Z6913,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4428 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R (R Z5341 u86 86) u96 96),Z1189,Z1189⟩,⟨Z2360,Z6242,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z7135 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4786 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u28 Z1412 28),Z5643,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2541,(R Z6546 u98 98),Z2541,Z2541⟩,⟨Z3489,(R (R Z7525 u88 88) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4955 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1933 38),(R Z5978 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),(R Z6706 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3742⟩⟩,⟨⟨⟨Z158,Z4184,Z158,Z158⟩,⟨(R u28 Z990 28),(R Z5203 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 Z2225 108),(R Z6136 u99 99),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3140 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4542 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1245 26),(R (R Z5371 u86 86) u96 96),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2390,Z6342,Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z7172,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4836,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 Z1536 94),(R Z5747 u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2597 49),(R Z6572 u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,(R Z7563 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z763 15),(R Z5010 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),(R (R Z6019 u68 68) u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2883 u40 40),(R (R Z6734 u68 68) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R Z5262 u96 96),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6168,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3202 u30 30),Z7014,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4706,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5413 u86 86),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2454,(R Z6386 u88 88),Z2454,Z2454⟩,⟨Z3324,(R Z7249 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),Z4891,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6608,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7746 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5054,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2086,Z6044,Z2086,Z2086⟩,⟨(R u113 Z2947 113),(R Z6789 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4006 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,(R Z5091 u96 96),Z951,Z951⟩,⟨Z2141,Z6087,Z2141,Z2141⟩,⟨Z3008,(R (R Z6881 u68 68) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4325 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1174,Z5310,Z1174,Z1174⟩,⟨Z2348,Z6219,Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z7091 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z507,Z4766,Z507,Z507⟩,⟨(R u28 Z1400 28),Z5505,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2528 113),(R Z6438 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,Z7397,Z3432,Z3432⟩⟩,⟨⟨Z719,Z4935,Z719,Z719⟩,⟨Z1897,(R Z5954 u68 68),Z1897,Z1897⟩,⟨(R Z2800 u102 102),(R Z6690 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3688,Z7838,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z5183,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2169,Z6112,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z6918 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4472 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1193,(R Z5349 u86 86),Z1193,Z1193⟩,⟨Z2364,Z6290,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7148,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4794 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z5725 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6556 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R (R Z7530 u88 88) u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),Z4964,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1943 38),(R (R Z5994 u68 68) u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2841 127),Z6711,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3759⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4206,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R Z5207 u86 86),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6147,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),Z6969,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4550 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,(R Z5393 u86 86),Z1277,Z1277⟩,⟨Z2397,Z6348,Z2397,Z2397⟩,⟨(R u63 Z3273 63),(R Z7188 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4854 u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5751 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6587 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7596 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),Z5034,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6024 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2899 104),(R Z6744 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4262 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,(R Z5266 u96 96),Z1082,Z1082⟩,⟨Z2313,(R Z6179 u88 88),Z2313,Z2313⟩,⟨(R u94 Z3210 94),(R Z7031 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z466,Z4718,Z466,Z466⟩,⟨Z1341,(R Z5417 u86 86),Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R (R Z6392 u88 88) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3341,(R Z7256 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R Z696 u30 30),Z4901,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6620 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,(R Z7758 u98 98),Z3641,Z3641⟩⟩,⟨⟨Z864,Z5060,Z864,Z864⟩,⟨Z2099,Z6050,Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R (R Z6802 u68 68) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3930 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z5068,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2109,(R Z6064 u98 98),Z2109,Z2109⟩,⟨Z2977,(R (R Z6840 u68 68) u98 98),Z2977,Z2977⟩⟩,⟨⟨Z261,(R (R Z4272 u86 86) u96 96),Z261,Z261⟩,⟨Z1092,Z5295,Z1092,Z1092⟩,⟨Z2329,(R Z6195 u98 98),Z2329,Z2329⟩,⟨Z3215,(R Z7039 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z477,(R Z4735 u86 86),Z477,Z477⟩,⟨Z1387,(R Z5457 u96 96),Z1387,Z1387⟩,⟨(R u49 Z2509 49),(R Z6399 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z7290 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z705 94),Z4916,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1783,Z5863,Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z6627,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R (R Z7767 u98 98) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4038,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z965,(R Z5144 u96 96),Z965,Z965⟩,⟨Z2146,Z6094,Z2146,Z2146⟩,⟨(R Z3016 u90 90),Z6893,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4355,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z5316 u86 86) u96 96),Z1181,Z1181⟩,⟨(R u38 Z2353 38),Z6226,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3241 63),(R Z7098 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,Z4777,Z512,Z512⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5604 u96 96),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7409 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z4944 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z5962 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6696,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3704,(R Z7852 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,(R Z5193 u86 86),Z983,Z983⟩,⟨Z2181,Z6119,Z2181,Z2181⟩,⟨(R u28 Z3086 28),Z6944,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z359,(R Z4528 u96 96),Z359,Z359⟩,⟨Z1198,(R Z5361 u86 86),Z1198,Z1198⟩,⟨Z2371,(R Z6311 u98 98),Z2371,Z2371⟩,⟨(R u127 Z3261 127),Z7161,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4802 u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 Z1478 94),(R Z5734 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2550 49),(R Z6563 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3519,(R (R Z7543 u88 88) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z755 79),Z4989,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6006 u68 68),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6717 u68 68) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4222,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1048,(R Z5236 u96 96),Z1048,Z1048⟩,⟨(R u108 Z2278 108),(R Z6158 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3166 127),(R (R Z6998 u98 98) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4646,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z5400 u86 86),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6366 u88 88) u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4879,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5823,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6594 u99 99),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3614,(R Z7631 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z791 79),Z5040,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6031,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6754 u68 68) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5072,Z917,Z917⟩,⟨Z2121,Z6070,Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R (R Z6846 u68 68) u98 98),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4298 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z2340,(R Z6200 u99 99),Z2340,Z2340⟩,⟨(R u94 Z3219 94),Z7051,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z489,Z4748,Z489,Z489⟩,⟨(R Z1392 u92 92),(R Z5462 u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2515 49),(R Z6412 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z7307 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u94 Z711 94),Z4920,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1788 u36 36),Z5870,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6663 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5168,Z970,Z970⟩,⟨Z2156,Z6099,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6902,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4363,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1186,(R Z5324 u86 86),Z1186,Z1186⟩,⟨(R u38 Z2357 38),Z6231,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7131 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4782,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5628,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u113 Z2537 113),(R Z6538 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R Z7500 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4949 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),(R Z5970 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),(R Z6702 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4148 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z987 28),(R Z5200 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2214 u44 44),(R Z6132 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R Z6951 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z377 u40 40),(R Z4536 u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1202,(R (R Z5368 u86 86) u96 96),Z1202,Z1202⟩,⟨Z2381,Z6336,Z2381,Z2381⟩,⟨(R u63 Z3265 63),Z7169,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4827 u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u94 Z1482 94),(R Z5740 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2576 113),(R Z6568 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3531,(R Z7556 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z760 15),(R Z5007 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1999 u40 40),(R Z6015 u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2872,(R (R Z6728 u68 68) u116 116),Z2872,Z2872⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z5245,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6163,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3199 u30 30),(R Z7007 u99 99),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),(R Z5405 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7218 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4887,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u30 30),Z5838,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2673 u36 36),(R Z6599 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3618,(R (R Z7740 u98 98) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5051,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6036,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z6769 u68 68) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R Z5084 u86 86),Z948,Z948⟩,⟨Z2134,Z6080,Z2134,Z2134⟩,⟨Z3002,(R Z6870 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R Z294 u86 86),(R Z4308 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1155,Z5307,Z1155,Z1155⟩,⟨Z2344,Z6211,Z2344,Z2344⟩,⟨(R u94 Z3223 94),(R (R Z7085 u88 88) u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z500,Z4761,Z500,Z500⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5492,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3405,(R Z7319 u88 88),Z3405,Z3405⟩⟩,⟨⟨Z715,Z4930,Z715,Z715⟩,⟨(R u38 Z1874 38),(R Z5918 u99 99),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2775,Z6668,Z2775,Z2775⟩,⟨Z3682,(R Z7815 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z975 28),Z5175,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u108 Z2165 108),Z6104,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),(R Z6914 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4454,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1190,(R Z5344 u86 86),Z1190,Z1190⟩,⟨Z2361,(R Z6255 u98 98),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7136 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4787 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u28 Z1413 28),Z5650,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2542 49),(R Z6547 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R (R Z7527 u88 88) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4959,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1934 38),(R (R Z5990 u68 68) u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),(R Z6707 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4190 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z5204 u86 86),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2231,Z6139,Z2231,Z2231⟩,⟨(R u127 Z3151 127),(R Z6957 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4544 u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1254,(R (R Z5372 u86 86) u96 96),Z1254,Z1254⟩,⟨Z2393,Z6344,Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R Z7174 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4838 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R Z5748 u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6579 u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R (R Z7564 u88 88) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z764 15),(R Z5011 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),(R (R Z6020 u68 68) u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2884 u40 40),(R Z6735 u68 68),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4250,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,(R Z5263 u96 96),Z1077,Z1077⟩,⟨(R u108 Z2291 108),Z6170,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3203 u30 30),Z7015,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z455,Z4712,Z455,Z455⟩,⟨(R u28 (R u26 Z1303 26) 28),(R Z5414 u86 86),(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6387 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3325,(R Z7253 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4894,Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5844,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7747 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5055,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2087,(R Z6046 u88 88),Z2087,Z2087⟩,⟨(R u113 Z2952 113),(R Z6791 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4008 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5100,Z952,Z952⟩,⟨Z2142,Z6088,Z2142,Z2142⟩,⟨Z3012,(R Z6883 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4326 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5311,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2349,Z6220,Z2349,Z2349⟩,⟨(R u63 Z3235 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4768 u86 86),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u28 Z1401 28),Z5506,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2529 113),(R Z6440 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7398 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),Z4936,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5955 u68 68),Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6691 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3697,Z7839,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),Z5186,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2172,(R Z6114 u88 88),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R Z6929 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4498,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1194,(R Z5350 u86 86),Z1194,Z1194⟩,⟨(R u38 Z2365 38),(R Z6294 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R Z7149 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4795 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R Z5729 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R (R Z7535 u88 88) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),Z4965,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R (R Z5995 u68 68) u99 99),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2846 127),Z6712,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R Z4209 u96 96),Z194,Z194⟩,⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R Z5211 u96 96),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2271 108),Z6148,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3162 127),Z6970,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4552 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R Z5395 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2398 u102 102),(R Z6350 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z7200,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4855 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R Z5752 u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6588 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7604 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z768 15),Z5035,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6026 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6747 u68 68),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4266 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,(R Z5267 u96 96),Z1083,Z1083⟩,⟨Z2319,(R Z6180 u88 88),Z2319,Z2319⟩,⟨Z3211,Z7032,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z471 26),Z4724,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1357,(R Z5432 u96 96),Z1357,Z1357⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6394 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3351,(R Z7264 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z697 u30 30),Z4904,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1729 38),Z5850,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2733 113),Z6622,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,(R (R Z7763 u98 98) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u26 Z875 26),(R Z5062 u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2104,Z6051,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3974,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u86 86),Z5069,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2110,(R Z6066 u99 99),Z2110,Z2110⟩,⟨(R u26 Z2978 26),(R (R Z6842 u68 68) u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4282 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1095,Z5296,Z1095,Z1095⟩,⟨Z2330,(R Z6196 u98 98),Z2330,Z2330⟩,⟨(R u94 Z3216 94),(R Z7043 u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u26 Z478 26),Z4736,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1388 u92 92),(R Z5459 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2510 49),(R Z6400 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R Z7291 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z707 94),Z4917,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1785,Z5864,Z1785,Z1785⟩,⟨(R u113 Z2745 113),Z6628,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7768 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,(R Z5145 u96 96),Z966,Z966⟩,⟨Z2153,Z6095,Z2153,Z2153⟩,⟨(R Z3017 u90 90),Z6895,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4360,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1183,(R Z5320 u86 86),Z1183,Z1183⟩,⟨Z2354,Z6227,Z2354,Z2354⟩,⟨(R u63 Z3244 63),(R Z7104 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4779,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R Z5605 u96 96),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨(R u113 Z2534 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7410 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),(R Z4945 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),(R Z5963 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6698,Z2806,Z2806⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z984 28),(R Z5195 u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2187 u98 98),Z6120,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3100 108),(R Z6946 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z365,(R Z4530 u96 96),Z365,Z365⟩,⟨Z1199,(R (R Z5365 u86 86) u96 96),Z1199,Z1199⟩,⟨Z2377,(R Z6312 u98 98),Z2377,Z2377⟩,⟨(R u127 Z3262 127),Z7162,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4809,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1479 94),(R Z5735 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2551 49),(R Z6564 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7544 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),Z4990,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R Z6007 u68 68),Z1977,Z1977⟩,⟨Z2855,(R (R Z6721 u68 68) u98 98),Z2855,Z2855⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4226,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1063,Z5240,Z1063,Z1063⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6159 u116 116),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3177,(R Z6999 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4653,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5401 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6368 u88 88) u99 99),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7213 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4884,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6595 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3615,Z7632,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z793 79),Z5041,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6032,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u49 Z2929 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5073 u86 86),Z922,Z922⟩,⟨Z2130,Z6071,Z2130,Z2130⟩,⟨Z2992,(R (R Z6847 u68 68) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z268,(R Z4301 u86 86),Z268,Z268⟩,⟨Z1130,Z5304,Z1130,Z1130⟩,⟨Z2341,Z6202,Z2341,Z2341⟩,⟨Z3220,Z7052,Z3220,Z3220⟩⟩,⟨⟨Z492,Z4749,Z492,Z492⟩,⟨Z1393,(R Z5463 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2516 49),(R Z6414 u99 99),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3395,(R (R Z7310 u88 88) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z4921 u86 86),Z712,Z712⟩,⟨(R Z1789 u36 36),Z5871,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2768,(R Z6664 u116 116),Z2768,Z2768⟩,⟨Z3672,(R Z7805 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5172,Z971,Z971⟩,⟨(R Z2159 u44 44),Z6100,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6903 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4364,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1187,(R Z5325 u86 86),Z1187,Z1187⟩,⟨Z2358,Z6232,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7133 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4783,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5635,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u113 Z2538 113),(R Z6539 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R Z4950 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),(R (R Z5974 u68 68) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2815 63),(R Z6703 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z988 28),(R Z5201 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u108 Z2218 108),(R Z6134 u99 99),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3127 63),(R Z6953 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4538 u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1235,(R (R Z5369 u86 86) u96 96),Z1235,Z1235⟩,⟨Z2384,(R Z6338 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7170 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4831,Z618,Z618⟩,⟨Z1490,(R Z5743 u96 96),Z1490,Z1490⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6570 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3533,(R (R Z7561 u88 88) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z761 15),(R Z5008 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R Z6016 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6729 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4242,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z5260 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6164,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3200 u30 30),Z7012,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4694,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),(R Z5408 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7224 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨Z2700,(R Z6600 u99 99),Z2700,Z2700⟩,⟨Z3619,(R Z7744 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5052,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R Z5085 u86 86),Z949,Z949⟩,⟨Z2135,Z6085,Z2135,Z2135⟩,⟨Z3003,(R Z6873 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R Z295 u102 102),(R Z4310 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3224,(R Z7087 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z503,Z4764,Z503,Z503⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5501,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u113 Z2526 113),Z6435,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R (R Z7359 u98 98) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z716 94),Z4933,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1875 38),(R Z5942 u116 116),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2781,Z6670,Z2781,Z2781⟩,⟨Z3684,(R Z7816 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5177,Z976,Z976⟩,⟨(R u108 Z2166 108),Z6106,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3056 127),Z6915,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1191,(R Z5345 u86 86),Z1191,Z1191⟩,⟨(R u38 Z2362 38),(R Z6282 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R Z7141 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4788 u86 86) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u28 Z1414 28),(R Z5660 u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2543 49),(R Z6548 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4962,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1941 38),(R (R Z5991 u68 68) u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2837 127),(R Z6708 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4191 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5205 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z2241 u99 99),Z6140,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3152 127),(R Z6958 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4546 u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1273,(R Z5391 u86 86),Z1273,Z1273⟩,⟨(R Z2395 u102 102),Z6346,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7178 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4851 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R Z5749 u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨(R u49 Z2606 49),(R Z6580 u99 99),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3542,(R Z7566 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z765 15),Z5029,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2029 u99 99),(R Z6022 u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2885 u40 40),(R (R Z6738 u68 68) u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4254 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1079,(R Z5264 u96 96),Z1079,Z1079⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3208,Z7023,Z3208,Z3208⟩⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z5415 u86 86),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6388 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3328,(R (R Z7254 u98 98) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u30 30),Z4895,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5847,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R Z7755 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5057 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,(R Z6047 u88 88),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R Z5116 u96 96),Z960,Z960⟩,⟨Z2143,(R Z6090 u116 116),Z2143,Z2143⟩,⟨(R Z3013 u90 90),Z6884,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4327 u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2350 38),(R Z6222 u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),(R Z7093 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4769,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 Z1402 28),Z5508,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2530 113),Z6442,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z7401 u88 88) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R Z4937 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R Z5956 u68 68),Z1912,Z1912⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6692 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3699,(R Z7841 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,⟨Z980,Z5188,Z980,Z980⟩,⟨(R u108 Z2174 108),(R Z6115 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),Z6930,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4508,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1195,(R (R Z5352 u86 86) u96 96),Z1195,Z1195⟩,⟨(R u38 Z2366 38),(R Z6296 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3258 127),Z7150,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z562,(R Z4796 u86 86),Z562,Z562⟩,⟨(R Z1468 u30 30),(R Z5730 u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R (R Z7537 u88 88) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),(R Z4980 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z5996 u68 68) u99 99),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2847 127),(R Z6713 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4210 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1023,Z5219,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6154,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6993 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4621,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R Z5397 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2400 u102 102),(R (R Z6362 u88 88) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7202 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4856 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨Z2652,(R (R Z6590 u99 99) u116 116),Z2652,Z2652⟩,⟨Z3595,Z7611,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z785 79),Z5037,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2064 104),(R Z6027 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,(R Z6748 u68 68),Z2912,Z2912⟩,Z3827⟩⟩,⟨⟨⟨Z244,(R (R Z4269 u86 86) u96 96),Z244,Z244⟩,⟨Z1086,Z5285,Z1086,Z1086⟩,⟨Z2326,Z6182,Z2326,Z2326⟩,⟨(R u94 Z3212 94),Z7033,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z472,Z4732,Z472,Z472⟩,⟨Z1381,Z5440,Z1381,Z1381⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6395 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩,⟨⟨Z702,(R Z4905 u86 86),Z702,Z702⟩,⟨(R u38 Z1730 38),Z5853,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2738 113),Z6623,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7764 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z887,Z5065,Z887,Z887⟩,⟨Z2105,Z6052,Z2105,Z2105⟩,⟨Z2965,(R (R Z6804 u68 68) u88 88),Z2965,Z2965⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u90 90),Z5070,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2115,(R Z6067 u99 99),Z2115,Z2115⟩,⟨(R u26 Z2981 26),(R (R Z6844 u68 68) u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4286 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1101 u30 30),Z5297,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2338,(R Z6198 u99 99),Z2338,Z2338⟩,⟨Z3217,(R Z7044 u99 99),Z3217,Z3217⟩⟩,⟨⟨Z481,(R Z4740 u96 96),Z481,Z481⟩,⟨(R Z1389 u92 92),(R Z5460 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2511 49),(R Z6410 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z7292,Z3378,Z3378⟩⟩,⟨⟨Z708,Z4918,Z708,Z708⟩,⟨(R Z1786 u36 36),Z5867,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,Z6659,Z2750,Z2750⟩,⟨Z3665,(R (R Z7773 u99 99) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R Z5146 u96 96),Z967,Z967⟩,⟨Z2154,Z6096,Z2154,Z2154⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4361,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1184,(R Z5321 u86 86),Z1184,Z1184⟩,⟨Z2355,Z6228,Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z7105,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4780,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z5606 u96 96),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R u113 Z2535 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,Z7484,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R Z4947 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5964 u68 68),Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6699,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4126 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z985 28),(R Z5196 u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2189,(R Z6130 u98 98),Z2189,Z2189⟩,⟨(R u108 Z3109 108),(R (R Z6949 u88 88) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4532 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1200,(R (R Z5366 u86 86) u96 96),Z1200,Z1200⟩,⟨Z2378,(R Z6314 u99 99),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z7167 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4810,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1480 94),(R Z5736 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2572 113),(R Z6566 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3525,(R Z7545 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z758,(R Z5004 u96 96),Z758,Z758⟩,⟨Z1989,(R Z6008 u68 68),Z1989,Z1989⟩,⟨Z2859,(R Z6723 u68 68),Z2859,Z2859⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4230,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1064,Z5243,Z1064,Z1064⟩,⟨(R u108 Z2280 108),(R Z6160 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3194,(R Z7000 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),Z4657,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5402 u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7214 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z657 79),Z4885,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5828,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6596 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3616,(R (R Z7733 u98 98) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z810 u96 96),Z5047,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6034,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6762 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5077 u86 86) u96 96),Z940,Z940⟩,⟨Z2131,Z6072,Z2131,Z2131⟩,⟨Z2994,(R (R Z6860 u68 68) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z275,(R Z4302 u86 86),Z275,Z275⟩,⟨Z1153,Z5305,Z1153,Z1153⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨(R u94 Z3221 94),(R Z7068 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z496,Z4751,Z496,Z496⟩,⟨(R u28 (R u26 Z1395 26) 28),Z5489,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u49 Z2517 49),(R Z6416 u99 99),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,(R (R Z7311 u88 88) u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z713 94),Z4924,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨(R u38 Z2769 38),Z6666,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3675,(R Z7812 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4060 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z5173,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2162 u44 44),Z6102,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6907 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4426 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,(R Z5326 u86 86),Z1188,Z1188⟩,⟨(R u38 Z2359 38),(R Z6238 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3251 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4784 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u28 Z1411 28),Z5636,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2540 113),(R Z6540 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R Z7523 u88 88) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4951 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),(R (R Z5976 u68 68) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2820 63),(R Z6704 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3739⟩⟩,⟨⟨⟨Z152,Z4174,Z152,Z152⟩,⟨Z989,(R Z5202 u86 86),Z989,Z989⟩,⟨(R u108 Z2219 108),(R Z6135 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3128 63),(R Z6955 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4540 u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1236 26),(R (R Z5370 u86 86) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2386,(R Z6340 u116 116),Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R Z7171 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4835,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R Z5744 u96 96),Z1499,Z1499⟩,⟨Z2594,(R Z6571 u99 99),Z2594,Z2594⟩,⟨Z3536,(R Z7562 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),(R Z5009 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R (R Z6018 u68 68) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2882 u40 40),(R Z6731 u68 68),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4244,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z5261 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6166,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3201 u30 30),(R Z7013 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R Z5412 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7226,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4890,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6607,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7745 u98 98) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5053,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z6042,Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6777 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R Z5086 u86 86),Z950,Z950⟩,⟨Z2136,Z6086,Z2136,Z2136⟩,⟨Z3005,(R Z6880 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4318,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,Z5309,Z1168,Z1168⟩,⟨Z2347,Z6218,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7089 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4765,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u28 Z1399 28),Z5504,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7395 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z717 94),Z4934,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1886,Z5951,Z1886,Z1886⟩,⟨Z2790,Z6671,Z2790,Z2790⟩,⟨Z3686,Z7817,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4080 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,Z5179,Z977,Z977⟩,⟨Z2168,Z6110,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z6916,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4470 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R Z5348 u86 86),Z1192,Z1192⟩,⟨(R u38 Z2363 38),Z6286,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3255 127),(R Z7144 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4792 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u28 Z1419 28),Z5688,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u49 Z2544 49),(R Z6555 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R (R Z7529 u88 88) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),Z4963,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1942 38),(R (R Z5992 u68 68) u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2840 127),Z6710,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4202,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1020 u68 68) u92 92) u116 116),(R Z5206 u86 86),(R (R (R Z1020 u68 68) u92 92) u116 116),(R (R (R Z1020 u68 68) u92 92) u116 116)⟩,⟨(R u108 Z2269 108),Z6146,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3153 127),Z6967,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4548 u96 96),Z406,Z406⟩,⟨Z1274,(R Z5392 u86 86),Z1274,Z1274⟩,⟨(R Z2396 u102 102),Z6347,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R Z7185 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4852 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R Z5750 u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u49 Z2610 49),(R Z6586 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3587,(R Z7591 u98 98),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z766 15),Z5032,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6023 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 Z2888 104),(R Z6742 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4256 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1080,(R Z5265 u96 96),Z1080,Z1080⟩,⟨Z2300,(R Z6178 u88 88),Z2300,Z2300⟩,⟨Z3209,Z7026,Z3209,Z3209⟩⟩,⟨⟨(R u26 Z465 26),Z4716,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z5416 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2477 u44 44),(R (R Z6390 u88 88) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3335,(R Z7255 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z695 u30 30),Z4897,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5848,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6618 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R (R Z7756 u98 98) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5058,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,(R Z6048 u88 88),Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R Z5141 u96 96),Z961,Z961⟩,⟨Z2144,(R Z6091 u116 116),Z2144,Z2144⟩,⟨(R Z3014 u90 90),(R Z6887 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4328 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R Z5314 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,(R Z6223 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z7094 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4771,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u28 Z1403 28),(R Z5601 u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2531 113),Z6443,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z7407 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z4939 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R Z5958 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6694,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3701,(R Z7849 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4108,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 Z981 28),Z5189,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u108 Z2175 108),(R Z6116 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,(R Z6932 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4522 u96 96),Z349,Z349⟩,⟨Z1196,(R Z5356 u86 86),Z1196,Z1196⟩,⟨Z2367,Z6298,Z2367,Z2367⟩,⟨(R u127 Z3259 127),Z7151,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z565,(R Z4797 u86 86),Z565,Z565⟩,⟨(R Z1470 u30 30),(R Z5731 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R (R Z7538 u88 88) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z753 79),Z4987,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5998 u68 68),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u127 Z2849 127),(R Z6714 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4211 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,Z5220,Z1025,Z1025⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6155,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6995 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4634,Z429,Z429⟩,⟨(R Z1285 u90 90),(R Z5398 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,(R (R Z6363 u88 88) u98 98),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4857 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5818,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R Z6591 u99 99) u116 116),Z2658,Z2658⟩,⟨Z3596,Z7629,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z786 79),Z5038,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2065 104),(R Z6028 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2920 49),(R (R Z6750 u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩,⟨⟨⟨Z247,(R (R Z4270 u86 86) u96 96),Z247,Z247⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨Z2327,Z6184,Z2327,Z2327⟩,⟨(R u94 Z3213 94),(R Z7034 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u26 Z475 26),Z4733,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1382,Z5441,Z1382,Z1382⟩,⟨(R u108 Z2493 108),(R Z6396 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3355,Z7270,Z3355,Z3355⟩⟩,⟨⟨(R u94 Z703 94),(R Z4910 u96 96),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1736 u36 36),Z5857,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),Z6624,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7765 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z906,Z5066,Z906,Z906⟩,⟨Z2107,(R Z6062 u98 98),Z2107,Z2107⟩,⟨Z2971,(R (R Z6805 u68 68) u88 88),Z2971,Z2971⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27509 ok27509)
