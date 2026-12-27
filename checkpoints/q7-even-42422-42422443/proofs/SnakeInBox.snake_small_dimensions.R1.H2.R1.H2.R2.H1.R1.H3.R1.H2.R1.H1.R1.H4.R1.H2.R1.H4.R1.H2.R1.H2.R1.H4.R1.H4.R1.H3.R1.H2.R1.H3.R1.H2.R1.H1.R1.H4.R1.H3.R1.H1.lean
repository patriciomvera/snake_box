import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s35227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8560280157574954451026) (lf 90117)) (node (lf 6912663591) (lf 9298167898639304491024) (lf 6912663591) (lf 6912663591)) (node (lf 13490495625) (lf 9298167918430513791028) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 16174669997) (lf 123157516910646) (lf 16174669997) (lf 16174669997)) (node (lf 1080987069697294480) (lf 1135020364117213262) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177961) (lf 129751768203276) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 3825655861) (lf 6641611578635998052380) (lf 3825655861) (lf 3825655861)) (node (lf 136904298930377) (lf 1062972118746890278) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599003) (lf 120957419880486) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 900814489111822380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304993) (lf 15570821224) (lf 15101304993) (lf 15101304993)) (node (lf 17249018049) (lf 115461069619256) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 162734700691464) (lf 131951865233436) (lf 162734700691464) (lf 162734700691464)) (node (lf 15772278987) (lf 8265042167208377647162) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605194) (lf 3449251) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 63225878454323) (lf 117660629778496) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972369477) (lf 9298140915524447191126) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147507) (lf 972858889278554132) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931262867980292) (lf 1008913530458210348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 8264979100320919928860) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139035) (lf 105015306321970) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020088513050138345532) (lf 8560172049193664806954) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270351) (lf 117657408552976) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 9298122878036193493036) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 6567707497755597504520) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 1062958370958917692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 98967723868206) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1941645) (lf 8855337980866691924032) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 7969759128750899150860) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 117660831105059) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 123159127523406) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215151174) (lf 1062972116733624328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150697582724241866934) (lf 8707836061681529323540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 107214598209590) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 927827290783072284) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 108864469516348) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 8560172053591711318066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 9150359758868735950864) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 9150512897748741242926) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 8707755023276515573828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (node (lf 1695889) (lf 9150666030031676768320) (lf 1695889) (lf 1695889)) (node (lf 16040911055) (lf 7969876222341210996748) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 11543273516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 138553095848026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 14966423564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 101166210285606) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 1080973874818842696) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 9297942734051098345516) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 13288333382) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 1044936275599523896) (lf 8658067577) (lf 8658067577))) (node (node (lf 15101075617) (lf 7896071233846752313360) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 900818887158333492) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 7305739390291907379208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 8117540278809540624454) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 120960775323736) (lf 155655)) (node (lf 100067236438150) (lf 94568469331996) (lf 100067236438150) (lf 100067236438150)) (node (lf 14564270217) (lf 900819986669961270) (lf 14564270217) (lf 14564270217)) (node (lf 8255266891) (lf 8560181037701221892104) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 12953428113) (lf 105565599039546) (lf 12953428113) (lf 12953428113)) (node (lf 47834460741651) (lf 9150593980134220103758) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974505) (lf 765693304540315668) (lf 1974505) (lf 1974505))) (node (node (lf 10403094675) (lf 878296495806578716) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 7379508363183486566428) (lf 8120639543) (lf 8120639543)) (node (lf 136354006221000) (lf 860285396771553322) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 97867943788586) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526433) (lf 9150485875051465343020) (lf 12953526433) (lf 12953526433)) (node (lf 876645) (lf 15839518828) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 8560280143281303289912) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 98967589650476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772246155) (lf 1008908577555513402) (lf 15772246155) (lf 15772246155)) (node (lf 62129722662957) (lf 6789068428839538032652) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 102816619602099) (lf 136352327729216) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 9298276025712291807322) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 7305793440084505690132) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980840616371454885892) (lf 878301994572759086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67624059232307) (lf 7379562406379015110684) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 1044940128856637490) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606910172) (lf 115460130095146) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778263) (lf 136349106503696) (lf 778263) (lf 778263)) (node (lf 97926681115941660810297348) (lf 8855446056262632734764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 7305577260705321746440) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 990910671452045372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 109962840309806) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 828739301277106188) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 14362001492) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 860280996711710732) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 127553281785876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 1008892084881096732) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 516156) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 111062620389426) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 6862999522521609830416) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 7379535397975390371892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 7231889363602151653384) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 119858847760436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079631) (lf 8265069196502723313736) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 108861046964236) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 81368088805396) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 990883183661121574) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899516968988) (lf 8043591158634331406380) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843423) (lf 14966931530) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7748515317645549535288) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 9150449830861283524624) (lf 417827) (lf 417827)) (node (lf 12101532535098123534344) (lf 9298059832039456702516) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820872) (lf 8707691939896383438856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506479) (lf 8560280150977884684358) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 127558113624156) (lf 1138821)) (node (lf 1035927981531652230) (lf 102265050841116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8560235080896750436360) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 105564794618000) (lf 117660227125306) (lf 105564794618000) (lf 105564794618000)) (node (lf 102158438002440724053245970) (lf 1008926169741606996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 828743699323617300) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 8264952078723155656732) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278219) (lf 891817740988891178) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 8560118005998136262698) (lf 2072701) (lf 2072701))) (node (node (lf 720662262378037388) (lf 95667175669776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 9150512896649229615148) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 6789032397843495747592) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 109962706092076) (lf 102815948431499) (lf 102815948431499)) (node (lf 1941707) (lf 9298167921729048674362) (lf 1941707) (lf 1941707)) (node (lf 13429788191944845590572) (lf 6272640659568023879692) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 133603213615283) (lf 117661166649416) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995510293) (lf 9298276037806919712880) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 963877534318641198) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 8265006121918684200988) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 14966734898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000063196) (lf 8707854088174666743850) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1319055) (lf 7084252365015470014480) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 1044956066809086012) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 1417387) (lf 119858445107246) (lf 1417387) (lf 1417387)) (node (lf 13893198023) (lf 1116998268757901376) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 8560117989505461846028) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 878301992559493136) (lf 11745222795) (lf 11745222795)) (node (lf 12416622771) (lf 16643981396) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 860288693293219852) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 8560054953404329705510) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 8265123215508996046876) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 1044942878508122180) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 120958225186866) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 8264961079325340647440) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8707628889501600137224) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 8560280149878373056580) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900799099506311300) (lf 3539297) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 138550545711156) (lf 11745452175) (lf 11745452175)) (node (lf 1974473) (lf 1008916274136907848) (lf 1974473) (lf 1974473)) (node (lf 13577380161132323242088) (lf 8560262104693537964044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 13087752250) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 6862963500321660567580) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1004410478975811604) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 107763280150566) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 119859854393428) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 7084387488397454164012) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 14496292952) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 8707746009480191049784) (lf 8657969217) (lf 8657969217))) (node (node (lf 15302295724) (lf 8265069165716397735952) (lf 15302295724) (lf 15302295724)) (node (lf 14564270279) (lf 8855364995867386429492) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 972852292208787464) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326259) (lf 129755660517446) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 7046897673) (lf 10469670940) (lf 7046897673) (lf 7046897673)) (node (lf 12175256455500754599946) (lf 8855301948771138011194) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 8707836055084459556872) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3277175) (lf 15944059559941) (lf 15944059559941)) (node (lf 131954281660560) (lf 138550948364346) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 1117015860944044116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 101165002326036) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 7084387479601361141788) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608357357895706) (lf 1062954526829281322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 1044928579018129450) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 990878240020267148) (lf 105562780467216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 1080958476085788716) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7969624018563054534664) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062957271447273532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 837765199746654346) (lf 123156845821996) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1941701) (lf 900825484228100160) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 8560036924712169029644) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 837769598330101906) (lf 136352864600136) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 111060607123476) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1135006070465789987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 8265042150715703230492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057755) (lf 1062972119954849848) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 129753781469226) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 7084324422609508073488) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 7379562416274619760686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 15838576700) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 138550143057966) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 8855419045659984740416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 990868890009960460) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 107212048072720) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 136353804124246) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061571270) (lf 1004423672578670604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 828753594928267302) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 927851487487967304) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 9150666010240467468316) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304989) (lf 14966882372) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 882806686598266936) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 9297996761853464100880) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 8560090965708674318344) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 127556503011396) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 113261912113206) (lf 16040452239) (lf 16040452239)) (node (lf 1974417) (lf 8855446071655795523656) (lf 1974417) (lf 1974417)) (node (lf 1657395039200706664) (lf 8707854071681992327180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187977) (lf 13826023502) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 8043555121041219354652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 1062954525352886292) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8255332443) (lf 8560262118987189125158) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 7600923344060025405484) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 14764728412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 8707755016679445807160) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368103) (lf 1134986279256752144) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1135006070466052148) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 9127297032) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424567) (lf 127556905664586) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 120960372670546) (lf 155653)) (node (lf 100617059360903) (lf 9150666003643397701648) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 9298239976024551850036) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 8707745983091911983112) (lf 8255283307) (lf 8255283307))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 131953610063926) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 6567788569145960087572) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 16107724912) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 783712102706954268) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570696) (lf 12819152934) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980598971) (lf 8707908129171172032550) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 1080983770423492698) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 8043681230626878980140) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821465) (lf 15570108511) (lf 17248821465) (lf 17248821465)) (node (lf 17248952545) (lf 8560262128882793775160) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 873778601320824964) (lf 3260741) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 8855337977568157040698) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997285959254020) (lf 3473785) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 63225878470707) (lf 119859653066816) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369429) (lf 9298167937122211463254) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1044916484390223892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1080971124496269356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261812) (lf 8855274910680699322396) (lf 136352328261812) (lf 136352328261812)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025498287898684) (lf 107763548586026) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8265123224305089069100) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 13288128572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3359055) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 100067235512366) (lf 1417261) (lf 1417261)) (node (lf 15906611397) (lf 9150485886046581620800) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 8560054939110678544396) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 9663963152) (lf 5301723147) (lf 5301723147)) (node (lf 1482805) (lf 131955220676686) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 12818907144) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 118757188632596) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 8265069172313467502620) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 122609103093820) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 9297933711458680799248) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 9150666020136072118318) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 108864805060676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 113261777895476) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190345) (lf 9298239982621621616704) (lf 15101190345) (lf 15101190345)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 13087637548) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 131956428636256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 860280997248581652) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 882796790993616934) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627475) (lf 113262784577614) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 778331) (lf 14966898758) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 1062950674377441336) (lf 8658067569) (lf 8658067569))) (node (node (lf 1008911880453062800) (lf 8043645186436697161744) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 8043681235024925491252) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121098345) (lf 7453313342881852227592) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 8560262136579375169606) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3326269) (lf 8707908156658962727000) (lf 155659)) (node (lf 126456052433063) (lf 95667980976156) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638012041) (lf 8265042165009354391606) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 8707754990291166740488) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 16174817453) (lf 109963645616186) (lf 16174817453) (lf 16174817453)) (node (lf 63228026200147) (lf 9298167932724164952142) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105585) (lf 93468420816916) (lf 2105585) (lf 2105585))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 7600869292068403839004) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867454570696) (lf 860288695306485802) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 828755793951522858) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 1117024662070427760) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559289) (lf 9298059827641410191404) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 5460866824533992112136) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 120958627840056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 100067101294636) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 1135009369000935482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 666609714691473420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617462112403) (lf 138551351017536) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076869) (lf 9150666047623862812768) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 8117450179329202356244) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156100) (lf 900827139535339566) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550665754) (lf 7600923335263932383260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 1062954527366152242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468946156) (lf 8560262121186212380714) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 9150593961442522431532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 7969660047360073564168) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1044953867785797692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 113261375242286) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339946054) (lf 9298086860234290741312) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 7231952416195958210572) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 878296495001272336) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 14630469716) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415315) (lf 1004396184787566604) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259417176) (lf 129752305074196) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14429905047) (lf 900827140340645946) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 1080949679992766492) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305051) (lf 778300) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 7969939293626715226162) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 7084360451406527102992) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 837768492375031860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 8560262135479863541828) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 123157382692916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190289) (lf 9298086864632337252424) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946281) (lf 111060070252556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 13087703092) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 105013293056020) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531562716496056) (lf 1044926379994873894) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 9297969755648862617644) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 14966997074) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7969876246530466807864) (lf 8658034785) (lf 8658034785))) (node (node (lf 12148121733) (lf 9298023783451228373008) (lf 12148121733) (lf 12148121733)) (node (lf 12101532535098123517960) (lf 927840484922605620) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803303) (lf 101164197019656) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522863) (lf 120959567364166) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 129757136912476) (lf 1204357)) (node (lf 3825524745) (lf 105563585773596) (lf 3825524745) (lf 3825524745)) (node (lf 58829979639883) (lf 7600923351756606799930) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 115457848393736) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660588) (lf 123157785346106) (lf 131954281660588) (lf 131954281660588)) (node (lf 133605361377491) (lf 1117012562409111636) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 8117396136133673811988) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 1008913529384468508) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 9297969746852769595420) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608357357961290) (lf 909832139498405930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019293) (lf 8707691958588081111082) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117288054694580748428) (lf 98965710602256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 9298086849239174463532) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 630578718649188360) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 891820483057057852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 113261241024556) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663117) (lf 9298239979323086733370) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314358828) (lf 6789149493632830849036) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 119860189937736) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200349672429731908) (lf 860264503768612872) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130775) (lf 8117459186528457113620) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 1008913530592428078) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109979) (lf 8855301932278463594524) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 105015708975160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468831452) (lf 120957688315946) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1564833) (lf 702640712344371216) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 7600869301964008489006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 6272640657369000624136) (lf 1908965) (lf 1908965)) (node (lf 3178773) (lf 14764703804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 123156980039726) (lf 15906218155) (lf 15906218155)) (node (lf 16040714439) (lf 1135012667535818816) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 8707691942095406694412) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 864770297587589136) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 16912449620) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 105012756185100) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 93469628776486) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 900825483422728227) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853149) (lf 1062972120760156228) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 8707908135768241799218) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 7084387473004291375120) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 7379562419573154644020) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 93467615510536) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 8707854102468317904964) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109960357789828) (lf 3162467) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 1646737) (lf 1080973869248577608) (lf 1646737) (lf 1646737)) (node (lf 1657386792662171752) (lf 8707836057283482812428) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715085) (lf 12885426211) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 7084324429206577840156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1004411578487455764) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615731) (lf 108862791794726) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143888187405) (lf 123158389325908) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 7379535393577343860780) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 14967046232) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657838145) (lf 107764488110136) (lf 8657838145) (lf 8657838145))) (node (node (lf 15302230148) (lf 981863889644453904) (lf 15302230148) (lf 15302230148)) (node (lf 15638012103) (lf 9298086853637220974644) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 990866690986704904) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375413) (lf 118760812511306) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 162734700691494) (lf 117658213859356) (lf 162734700691494) (lf 162734700691494)) (node (lf 12175328513094792527882) (lf 9298023806540972556346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 118756383326216) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 131954281644176) (lf 109964048269376) (lf 131954281644176) (lf 131954281644176)) (node (lf 1089990970752647314) (lf 1135030259721961556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 882786895388966932) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 878300894926897196) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 7379535384781250838556) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733439179) (lf 12819185706) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553852) (lf 11408998442) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 990879889489035404) (lf 109960827043856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1614019) (lf 1116987273641623596) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8117197971152999383048) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 13153894460) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064430763) (lf 131952938975276) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1613965) (lf 7896107289032050409536) (lf 1613965) (lf 1613965)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973579) (lf 3506559) (lf 1140973579) (lf 1140973579)) (node (lf 1089973376620331187) (lf 138551887888456) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 48934106587207) (lf 882810539452432392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 8707809040083765051412) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703364) (lf 1135006070465912884) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998078618) (lf 8855337961075482624028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555816989) (lf 12348809272) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 101167015591986) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 7379472327789397770256) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 8855301942174068244526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 7969741112153366380552) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 7969885260326791331908) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 1417357) (lf 100067638165556) (lf 1417357) (lf 1417357)) (node (lf 1695945) (lf 9298140903429819285568) (lf 1695945) (lf 1695945)) (node (lf 16175194287) (lf 1044912086343712780) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 138552827412566) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1044940126306500620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 7231952430489609371686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361555) (lf 963880284506996808) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 9298239962830412316700) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 1044943978019749958) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 891813885987225656) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 7379562399781945344016) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 8855301945472603127860) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161895) (lf 97865662087176) (lf 7584161895) (lf 7584161895)) (node (lf 3326251) (lf 129755526299716) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 12214501430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 9150593976835685220424) (lf 16175079625) (lf 16175079625)) (node (lf 132507192107241) (lf 120955675049996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319057) (lf 1597524) (lf 1319057) (lf 1319057)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1062972117538930708) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 8707836071577133973542) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1080981571400237142) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 864785692092792876) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450662432) (lf 14967079004) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050817) (lf 108863999754296) (lf 17249050817) (lf 17249050817))) (node (node (lf 3691372583) (lf 8265123208911926280208) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147913) (lf 8265123228703135580212) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 7305793433487435923464) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473719) (lf 129755928952906) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 127557442535506) (lf 286725)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 7379535399074901999670) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 107761266884616) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 16174817455) (lf 136351656640566) (lf 16174817455) (lf 16174817455)) (node (lf 50033618231379) (lf 9298140911126400680014) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974509) (lf 747678906030800916) (lf 1974509) (lf 1974509))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 6862999529118679597084) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 11140849702) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315739) (lf 127554489745446) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 8265042159511796252716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101272225) (lf 15571083368) (lf 15101272225) (lf 15101272225)) (node (lf 17248952513) (lf 8707836081472738623544) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 138548935098396) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772377291) (lf 9298059835337991585850) (lf 15772377291) (lf 15772377291)) (node (lf 62129722712109) (lf 129751499767816) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 63225878437907) (lf 123158187999296) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 9298167939321234718810) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 1062930883168141332) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156114) (lf 1135014320024813612) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 891817741525762098) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 8560181056392919564330) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 11953868501719538221060) (lf 9150566939844758159404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1089999768121016514) (lf 666607515668217864) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260685) (lf 13556596796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 102266258800686) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970471896088716) (lf 9298059838636526469184) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127590573) (lf 93467883945996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301723143) (lf 9664225296) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286643) (lf 136353267253326) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9127583752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 8560280123490093989908) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 9298086840443081441308) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 127556167467068) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 8560181060790966075442) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 6641611572038928285712) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8855256909476329340980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 6789167505832317108232) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 111063828348996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924423) (lf 3375457) (lf 1140924423) (lf 1140924423)) (node (lf 11142112669538808283150) (lf 12080283700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16174932169) (lf 927851480038883400) (lf 16174932169) (lf 16174932169)) (node (lf 16040714415) (lf 107761535320076) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 11677319203) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1004396185324437524) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186392) (lf 891803990382575654) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 1062972121162809418) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 12348522552) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 8265042163909842763828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 7969822176946659196936) (lf 7584161865) (lf 7584161865)) (node (lf 3440943) (lf 8707836089169320017990) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 126455515504774) (lf 98966515908636) (lf 126455515504774) (lf 126455515504774)) (node (lf 128107668906121) (lf 1116992771199762486) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 108860778528776) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 16174653585) (lf 113262180548666) (lf 16174653585) (lf 16174653585)) (node (lf 50033483997203) (lf 981902372551442516) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 810733700471226396) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354476007624) (lf 105014769451050) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846119099) (lf 7453313361573549899818) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 85771570872336) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559265) (lf 927836086876094508) (lf 17248559265) (lf 17248559265)) (node (lf 942115) (lf 6124949611188743929864) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 8707908139066776682552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 102266124582956) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663173) (lf 8265123232001670463546) (lf 1663173) (lf 1663173)) (node (lf 13429734148749317144620) (lf 7969660049559096819724) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537279629) (lf 3416479) (lf 10537279629) (lf 10537279629)) (node (lf 133602945179827) (lf 113263120072776) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 9298240000213807661152) (lf 51133264076821) (lf 51133264076821)) (node (lf 113038991888536552793096246) (lf 8560172037099036901396) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99516339626131) (lf 927848737299611694) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 864776895999770652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1062972119552196658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946140) (lf 8707836073776157229098) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319067) (lf 6641530507245635469328) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 9298167914032467279916) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 8117233999950018412552) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 1062968266563715132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865949226) (lf 11677630510) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12322920488879339945998) (lf 981890277923520576) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 7969822179145682452492) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 11745239183) (lf 11745239183)) (node (lf 1387141674337476658) (lf 15033172052) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 119311441748119) (lf 860285394758287372) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 6789167522324991524902) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 963870385950048390) (lf 927848738104918074) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860085) (lf 1116978477548601372) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1826876) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 115460666966066) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 810727103401459728) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 8043618184630142189620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7969759126551875895304) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8707836088069808390212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943849737030778894) (lf 131953475846196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174932113) (lf 963880277192114248) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 115458116829196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 13087719478) (lf 1187983) (lf 1187983)) (node (lf 100617327796375) (lf 138555109113976) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 81370236289044) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 1062940778772791334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 7379517379178834346028) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 14496235583) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 8117450199120411656248) (lf 8658034753) (lf 8658034753))) (node (node (lf 15369412781) (lf 900799095949033488) (lf 15369412781) (lf 15369412781)) (node (lf 13490512069) (lf 8043708256622689763380) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 882780298319200264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162419) (lf 8707908146763358076998) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 129757942218856) (lf 1597573)) (node (lf 7046897703) (lf 109961632350236) (lf 7046897703) (lf 7046897703)) (node (lf 50033081278475) (lf 864793388674187322) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 8117540244724680163336) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 131953073684624) (lf 131953878499386) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 8560117993903508357140) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 1080971123422527516) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 819740899725983772) (lf 136901614297269) (lf 136901614297269)) (node (lf 104575551798932480008470554) (lf 990896932791222314) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019261) (lf 101166478721066) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990879889489084564) (lf 100065222246416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 981879282807242796) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 972885277557686332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 11543412780) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832722117) (lf 9298276008120105762874) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 747674507984289804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 133603213631667) (lf 123158724870216) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731860) (lf 1004384089891045384) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130743) (lf 8560181044298291658772) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966516703378) (lf 1080971124630487086) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260044443) (lf 9298023790048298139676) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 1044940129259290680) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 8707908131370195288106) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 9297861653864642740240) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 8855247898978539700270) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941733) (lf 747672308961034248) (lf 1941733) (lf 1941733)) (node (lf 3227925) (lf 1062977062656868412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 131953073193006) (lf 11611234445) (lf 11611234445)) (node (lf 13893165199) (lf 9298122889031309770816) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 864770297789153296) (lf 11745222791) (lf 11745222791)) (node (lf 12148170901) (lf 123159664394326) (lf 12148170901) (lf 12148170901)) (node (lf 118211661586583) (lf 122604942229516) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070709319761976) (lf 801731997163995174) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 3959644179) (lf 981890277923356707) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977645) (lf 8855446047466539712540) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 13154902084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 7379535378184181071888) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 7600923348458071916596) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 7231925392399170682888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 120959433146436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576454) (lf 3228003) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745419407) (lf 105565330604086) (lf 11745419407) (lf 11745419407)) (node (lf 1974497) (lf 1117002666804412488) (lf 1974497) (lf 1974497)) (node (lf 1657395039200723052) (lf 118756651761676) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187981) (lf 13087801408) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 7379472334386467536924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1004413777510744084) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615707) (lf 111061815083046) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 131954482479188) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 9297996777246626889772) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 1044956072647655516) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050873) (lf 7969885253729721565240) (lf 17249050873) (lf 17249050873))) (node (node (lf 15302295684) (lf 1008885487811330064) (lf 15302295684) (lf 15302295684)) (node (lf 13490512009) (lf 981883680853753908) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063176) (lf 1044909887320457224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424565) (lf 8707854105766852788298) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 162734700544008) (lf 119857237147676) (lf 162734700544008) (lf 162734700544008)) (node (lf 12175328519691862294538) (lf 7600959380553625829434) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 8560280116893024223240) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 113262583201856) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1117024657037197396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1126035163082014898) (lf 891794094777925652) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 46731190509587) (lf 900827139401121836) (lf 46731190509587) (lf 46731190509587)) (node (lf 1116998273120780468) (lf 7600896313666168111132) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003542139091) (lf 14966669354) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227422780) (lf 7305793452179133595690) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270363) (lf 113259361976336) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 1135001672419541036) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8559919828922833928200) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 909835981346619452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3244363) (lf 1155205) (lf 1155205)) (node (lf 1053937981860438154) (lf 136350985551916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1941725) (lf 8043681241621995257920) (lf 1941725) (lf 1941725)) (node (lf 139104396091621) (lf 6789167508031340363788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 1089971177462849682) (lf 13825114190) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254343) (lf 891817738707189768) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 115458653700116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 9150485866255372320796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718605909) (lf 14966784056) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 11945869362) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 7600833256674315042832) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 9298023799943902789678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 8117315064743311228936) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 8117459212916736180292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 1941677) (lf 102266661453876) (lf 1941677) (lf 1941677)) (node (lf 1843407) (lf 8855446067257749012544) (lf 1843407) (lf 1843407)) (node (lf 16040943823) (lf 9395732492) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 13087506460) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 123159932829786) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 12818939916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 7969822193439333613606) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 981894683016511560) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 9298275991627431346204) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353181) (lf 1062958376529264710) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 972878680487854136) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 7600923328666862616592) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 828737102253850632) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391789) (lf 8117513257211776352326) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 12953444525) (lf 117659958689846) (lf 12953444525) (lf 12953444525)) (node (lf 15101141137) (lf 9298167929425630068808) (lf 15101141137) (lf 15101141137)) (node (lf 16175194345) (lf 8707908114877520871436) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9150359765465805717532) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 12819005460) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599027) (lf 118758396592166) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 8265006130714777223212) (lf 35738222010401) (lf 35738222010401)) (node (lf 15101305049) (lf 1062977068226936936) (lf 15101305049) (lf 15101305049)) (node (lf 17249018097) (lf 8117513249515194957880) (lf 17249018097) (lf 17249018097))) (node (node (lf 6912598055) (lf 9298140877041540218896) (lf 6912598055) (lf 6912598055)) (node (lf 14564270277) (lf 9298140896832749518900) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621465800) (lf 7969876220142187741192) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506487) (lf 8707836095766389784658) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 129756465823826) (lf 90119)) (node (lf 127005875298439) (lf 9298275985030361579536) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638143177) (lf 864791189650931766) (lf 15638143177) (lf 15638143177)) (node (lf 7315742763) (lf 7969885227341442498568) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 138550679928886) (lf 16174669969) (lf 16174669969)) (node (lf 63227757764691) (lf 8855446074954330406990) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952553) (lf 91269397528596) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 7084360458003596869660) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354476007638) (lf 14966636582) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315707) (lf 129753513033766) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 1080987068958376032) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 8855337969871575646252) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005191840) (lf 15838576735) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 118759604551736) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 95669054717996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698504331) (lf 981886979388637242) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 6272559594774731063308) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031319405306755432466) (lf 131954281152576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 9150666044325327929434) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 9932603412) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 878300895061114926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064487979) (lf 9297996768450533867548) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 990896933328093234) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653533) (lf 111062083518506) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 131951059927056) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 9298140892434703007788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 14093533244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723179) (lf 105564793733166) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 927847081992372288) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 97865930522636) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301985295) (lf 13087408144) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 860268902083624972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 120956211920916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 981870486714220572) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 129755190755388) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 108863597101106) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 7084333429808762830864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 7084387492795500675124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 765686707470549000) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8707809066472044118084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1140924421) (lf 3408225) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852390) (lf 117659824472116) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893181585) (lf 8043708267617806041160) (lf 13893181585) (lf 13893181585)) (node (lf 8855513644349823500462) (lf 8560181039900245147660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971768328) (lf 11677491246) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 138553498501216) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 860285395295158292) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315186360) (lf 972868784883204134) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 7379508371979579588652) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 13556768842) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 7305793459875714990136) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 8855301925681393827856) (lf 352291) (lf 352291)) (node (lf 12101460469257547055112) (lf 8855337974269622157364) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121032777) (lf 8560117987306438590472) (lf 8121032777) (lf 8121032777)) (node (lf 3457327) (lf 118760544075846) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 129756868477016) (lf 1106053)) (node (lf 126456052375686) (lf 100066027552796) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560262138234951729288) (lf 8265105215404137693238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 111059801817096) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 16174817425) (lf 12482936890) (lf 16174817425) (lf 16174817425)) (node (lf 63227757748243) (lf 1135024762163740756) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 97866467393556) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 107212853379100) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 8043591149838238384156) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 882810541734133802) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 7969822195638356869162) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 94567664025616) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 8265069181109560524844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 105564659515436) (lf 129204361732267) (lf 129204361732267)) (node (lf 1810635) (lf 9298140900131284402234) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314407980) (lf 81373255860236) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 102816485367955) (lf 13422461000) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972254741) (lf 9298276029010826690656) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 8707745989688981749780) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626117) (lf 107214061338670) (lf 99516339626117) (lf 99516339626117)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 12819251250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910172) (lf 118758665027626) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 6862891436130552741904) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 9150666019036560490540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 14496235580) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265865949196) (lf 117659421818926) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12322920488879339913230) (lf 1008911876090396736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 8117396131735627300876) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 878300893047848976) (lf 13892722831) (lf 13892722831)) (node (lf 1387141674337476628) (lf 16107044948) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 135804250415303) (lf 1004400582834143244) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259286072) (lf 765703200144965670) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1134992876326518812) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 891820491177246788) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 118759201898546) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 9297969740255699828752) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 8264979113515059462196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3375401) (lf 118760409858116) (lf 3375401) (lf 3375401)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (node (lf 1843401) (lf 981894675970031688) (lf 1843401) (lf 1843401)) (node (lf 13577380161132323242088) (lf 8117540246923703418892) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 12482723875) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 6641602571436743295004) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882121) (lf 122605479100436) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058409375531192) (lf 11140562982) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 9297978762848117375020) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 14497079384) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 8560172056890246201400) (lf 8657969249) (lf 8657969249))) (node (node (lf 12081004676) (lf 8265042144118633463824) (lf 12081004676) (lf 12081004676)) (node (lf 128106595147973) (lf 8265069185507607035956) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 891787497708158984) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 127556637229126) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 113260167282716) (lf 7046750217) (lf 7046750217)) (node (lf 12175328519692063694914) (lf 8265006138411358617658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 1080969475363537040) (lf 136351925076026) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 981902380672499858) (lf 1080987063388209236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 8707691946493453205524) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 9297978754052024352796) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 1044940128319766570) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 972870983906459690) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 102264245534736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 1008900880974118956) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3539273) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 117659287601196) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810629) (lf 7600959383852160712768) (lf 1810629) (lf 1810629)) (node (lf 16175177963) (lf 7969741114352389636108) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945163411) (lf 131954818023496) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544200349672429617172) (lf 860280996443275272) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577880279) (lf 108861583835156) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 900827139937992756) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 900805693018800156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555817045) (lf 1062954527768805432) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 127554758180906) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 6641602564839673528336) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 7379535394676855488558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876165) (lf 7231871349203642138632) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 15570108476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 136351119769646) (lf 15906218155) (lf 15906218155)) (node (lf 16040714383) (lf 8265123235300205346880) (lf 16040714383) (lf 16040714383)) (node (lf 16175194347) (lf 972854491232043020) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 900827137522073616) (lf 13892968591) (lf 13892968591)) (node (lf 12416622741) (lf 131955757547606) (lf 12416622741) (lf 12416622741)) (node (lf 135804116066455) (lf 882810539720867852) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 97867675353126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107127827) (lf 981890277923381312) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386013) (lf 13154115652) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 129754318340146) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 7600896307069098344464) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 864790090139303988) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 7305712368694143107080) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8707908145663846449220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109960827576452) (lf 3260771) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 1135017065582329928) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723048) (lf 8560280119092047478796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 774704903452196892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1004423673115541524) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615675) (lf 115459861659686) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 7379562415175108132908) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 14764703807) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 8560181064089500958776) (lf 17249050865) (lf 17249050865))) (node (node (lf 125356406571140) (lf 1116971880478834704) (lf 125356406571140) (lf 125356406571140)) (node (lf 128107668906183) (lf 1008905279020630068) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621465828) (lf 1062924286098374664) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 120959835799626) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 1333122668064718856) (lf 123155772080156) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 14698537163) (lf 900822185693216826) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 120955406614536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32439284441139) (lf 12885590080) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 1135043453861691476) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 909808493555843092) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 927848737165393964) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 837755298235498524) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439131) (lf 860288695843356722) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 7969876238833885413418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 9664364560) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 8265105209906579554348) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 1044943972181000252) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3293515) (lf 1220741) (lf 1220741)) (node (lf 1053944578930204810) (lf 138550008840236) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1810573) (lf 8265042170506912530496) (lf 1810573) (lf 1810573)) (node (lf 16175177957) (lf 7231889365801174908940) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 107214061027363) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376486105234) (lf 117661569302606) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426781003799) (lf 1044940126038065160) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 8117540251321749930004) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 927848737836482614) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 122608700391484) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 7305793456577180106802) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 8264916043329066860560) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 105565196386356) (lf 15906218125) (lf 15906218125)) (node (lf 1974479) (lf 9298167925027583557696) (lf 1974479) (lf 1974479)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 11543085091) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 131956025983066) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 9396019212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 8707691956389057855526) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 1008916280780783688) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 7379481350381815316524) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 1062972120894373958) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 990893079265771576) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 864770298930003984) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745221) (lf 7600959377255090946100) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 7231952413996934955016) (lf 7584161893) (lf 7584161893)) (node (lf 3522861) (lf 8560235114981610897478) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 11745468561) (lf 119858981978166) (lf 11745468561) (lf 11745468561)) (node (lf 16175079569) (lf 1008919572671791182) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 127552744914956) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 14631329882) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 9297933718055750565916) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 14966489108) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599019) (lf 8560280133385698639910) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 9298023798844391161900) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890961569) (lf 15570108479) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018081) (lf 8560235107285029503032) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691307015) (lf 9150593946049359642640) (lf 3691307015) (lf 3691307015)) (node (lf 15638012101) (lf 8855446060660679245876) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 8117450172732132589576) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522871) (lf 118761349382226) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbde1bb82f6879f0e741e743cb873a0f2a1e3c39d078d0f261ce83c889370e8424d44d98ada136226dc56d09b5161e2b485868a6715ac299452f8ad614ba296c56b0a5914c62b58530a2cb0e748b2425f8b6a097a834c56d20d141c61bb9070a2fb40cc10785c9081d42fe2e990bea2f73a1c77e84af1de144b62a1912ca2f300c41d45177825245d687583a88fa322843e8485990de21623fcc8a10ff145ce1158336a2e3057c0c8516f8412082c8b6c00f0b2207d28b5c27122d3022c11e516780a6017c207516580be174c1e7516381aa034401143a987260ea28b0c0150b2e07ca8afc59d003608328aec5610ee615da8acc34522b1456e1828a0e89330e8424c51598a8a44b288dc037223616440f951578b92412c8aac00f041d454e0a8817e90ab1dac2b2914f090a217442f88b7115a219442a90dd033e13128a8c1cf10e205fc3e2c81b0f8944b60ea912ca29f056437d84850a2d429e381833882fb026c853817c8af715842bd43af80720eba8a6c26f04a2083400b8238a29713cc2748ad4a29321a444fc8a1113d451e2b081cf0a8a15da8a1c309062229d26d6d1431b5a05e40bd8d8a9b5b36b40ba8d9aa28b17242fb51439b4a364c0bb8df2a283288c54b834f147944fe2da825d03e519f613b867d052543a62db90e8a27b3ac47e784a31f9144ee7638fd50952400a89cc7450e9a1ca224cc69b093144de0ae80a7032144d62b686bb0782137a77bce871dee12a477851339d4e3e9c2548f9a8933045c24c513195522a5c1a18a3ca25f103c22883cea25b15843b9857721360e12895c153090a145212fc03d04be07ca19dc375067544a601b805300d91f6e40687daa24f2a141828aa8a24b043424d5123802a006c0365121806a04cc88fc01900d908d61608023046a44760b3833ca237014c10751198ba217343af511784560ce288ac3a1021a1262889c70306750e3e3bd838ea2230e8424c510f94ee0c1454d510d806a01ca885cef1005e38ea82ac5c904151f8682a87e0a21302fc135433d86ea0cf2883c3750e060cf2882c15f032d440e30e8091047d44063b0871ca1ff198c32f85a4874b0e4c1d24fe383ce01ec1144fcb881e114c1e74fbb9fc63f2c1ee8fbaa1e309248785025a04a103a7f1c3e307ae3f8a87eca231352026c51e50fb90fa1e82814d02914de296c1838a5e826300fc09850f98e9a1d0c37650f7805e43ca87ac1e7010208a2879c5ad075543c62d686070726079c03d802f04521f541d5482590c62092877c5b7008607d23dcc8630f7143b601e81eea1d7209c3ddc80d0f7543a602181f2a1cf387c2538e12a1cb16642cd870ea1c7164c2ca870ea067174c81950e18b5e172485550df8ea61d3c3a6820505f606fc13d50dd89e615da86dc3730f0e07841c750d98ef61cba86bc65306e202fc13450d5915622b444550d38ca618ac33a50d18ac21dbc2bc50cfa1561dd43af50cd8db21b7c3af50cb8102089a3f6c8a70fd9432616b90c7807e07d2862c11709390b7e1b782dea1230dac84850c380560e9a860c39d00b2035c1e750bf80be42f613b820ca1770b8c81950b989ca2b4a15bc023206a0adc17b50b786d61dbc849909f216b203c859c8b70fc142c643387bf915a1efa847c6a7211d42be3b785610ca2113c856c67720aa210a855c6ff0dfa1692854c373071d429e0d280e2a14b1c042aa872ea147054c28c50a18ca619da84fc65303f609aa84ec56103aa42442bc909b902e21b6437886ca13316cc84bc25b212b00f40f9509386de0c14848c1d5070d423e1b781fb0ca609ac0d382e0a11b1bec0ac832a8caf0dd438586570ebd422e2b583750e1a1d7a0cdc69b022e0af20ccc199035a066a841c58f210618c2844c5c1009a0eea843c0f1081601c2377d0791c991bae37787450dd542162c790839102229c43950818c0a18b283fc607049218b283ec0f900d941ee078806ca0f3092c7ae5077874e41d631890739042220e44b8882a0db19a414a47d5a0da1f52838c6bf02960bda837c0f900e120e641c906d914e2072835c6990e1a0afa834c6bf029613723dbc8870f6d419e41c88a70f4110362068074827716cc0f841358276004c09a4077810e02da03ac077001e01d2832c6d70dba1d7a831c2e90c67016c107462f8c6616243175061a0b204c282fc6050c6141761cd8403075d416e3858338a0b3042408381c68e6715bc33284588e631cc43a18732800b091c002482f90c620ba820d0410fa9415e3a08677116a415645b88889053229c41c478d8f1a20a2829c10b026d21f645387d4909b20ac41d4005800a000430382268f2b1e5442647918f2221f2828c10d0265413e00e813290571e44415504d85ae07ba825c5b303e541261cd83aea08f0fcc2fc50458f321f62821c8392083229c440503f8ec619da41fc6890bf11e663cc883ea07b0e6c1f883ae8fdf1fbc3ebc8970fad40ee073903990d61eb644887aca06f05140a48022a06b051c0a18022a067017c1075031900222dc454438586d60e12817c08b04e20902816c2d32057042c15e5029a05240ac1818a74a0572aa4814c30d05fe2a12813c4f309ca2b62812c3cd08b60f3a811c1af036e065a810c1b10372065a80fc4a51f01381e1ea83e307be381a80ec74b0e86057c19d501b861a241280cc393095e0e9280bc1d50705) (ReplayFast.packedGroup 6 0x6043e18816a4b7030407152598cd20a6292bc65101824422912c15124494956329909f0fc219d2929c15b02ba008a912c353244920de0b081968f631ec441b52518bca01a433990f301cd493e0e382ed04f51f263d687c8a49b07e417c519d8bca01a48ce524b82be441a91cc653017e219443590b30f5a223c86b923901c549263d48884a48f191c3985245a45245fa921c10d026d490635b875ea47f195422646958d2a1d7a91ec65504d148ee0ec9104a473092433a5237807e07da91ac81710da15ea3ccc7990f9548ce01780a28a9b1c042a6872ea463188439751f186be47c2901c353240548be05f80e2a45b1d5413d522b8a8e1d942bc522990d6223c3d68865216602fc32990a1115a085c072522786be481a912c6f70659488e309823aa4431d9c1c2871f243f221c4084833906621aa90ec857098d486e38091df82c2477a90cc1d5231d485e8db8674a42b40e42bd5213a1661eaa908c22f0c3d483e81a82f8a41b031c227520ba1e6038a904c547238d481e0e68547231d48163868532a38f073c04d917f238e21ac0d287ad01c5480e37b85470eca480643388870e39470e32891c2a3ff030422783dd0ced47f62ca82bca3f70e148e780e2a3f3194c8ea91bb0ce91f163e288b2a3ef056437d832ca33706048cd80e2a3eb014c10651f3883e14b28cbd1970af147c63b38384a3df16d40f851ed82c214c28f5c651089947a603480e4a3cf174c1e651e582a615048f1c6f50a31478641a88b0a3bf107c29851c7839e471a8e4d1c9089947762118092a3a31d8c8e8917ea3b71bdc45d8653044a46ce44490b3100246cc13451d9883e475e0b5870d0a6119e63aa84de8ce719e439c8672a3ab07348e951d190ce21ac443888f23a1474e3b88384a3a31c7c39e8674a39f1ebc40b51cd8ee60e128e5c03703e947262088444a38f45fc8e2d0b10301463e3b9918ea387030422651c1911e19da8dfc151030146f632883b3089d46ee40c8894a37300dc8c251b7a34e15ea8dac3b307d146ce0d2832ca363054c37a91af890a145a8d6c5e52357194433b51a98af2469e4368892a34b210c3d551a381f201d28d0c5e52141467e32a826aa33b03948798676a3371eb43e051998dea145a8cbc71f232b221c4335193a2fe464681c80e4a31f0e148c6c81710da15e28c5c8250f9546263ed87cca30f00fc8c2c5b303e945ce43b8864a29f013c02881c6a25f1e5c3e5512b80a20bca893c5af0bed40ee81d917ea22f06ac43d510981c619d4879c7b11129437601980b721a7005c03650cb8b5e4512861c3bf09bd428e06080e4a13b00dc0f74809901221c2849c1170d360afa847c00f003204e20bec1cb02f9421e1cf912e856f0ddc15b5077872641da42ac6a510a94066184908ea02f158c89548bd8ed6437245dc76321a522e61b5909c916f0dd48b948b58ac6453a456c371221122ae1bc9116914f450c89348a1872643ca44cc3932185225e30590ca9123158c851486f8ee6424a431c033210d0e1e1b5838684d30dc4134422983ce08a2113c1e7044d15e62b08578876b0e541da43bb872a0eea170c36f05c109ae1b8826a84cb0dc4132441b872e106a16ec36f05b909b61b8826c84cf0dc413342a783d20a9a430c36b202d0e0e1b5838287030dac1c0437f86d60dfa1d3c393074d206e018901887570e4c1d54491873212421dbc395076d0ee61ca83b8877b0e541de45158ac6145228cc5630a3111362b3844c8a27158c28947c790361f1a40cc81b1031202640d88088fff206c3ff47eb90361faa3efc81b0fbd1ec640d87b0835721bc0d547c390de1f0a424c86f109120d643788608f5f21bc3d7480d90de20d2006c80d0019202e406880a8f5320343d447f1901a1fc23cbc8630f2d1e9e43187a6911f224444748479122211a419c89110651f9e44887e68fa722443e94851914221423fac8a10fe9215e4508856906322844184887915a22aa42fc8ad10bd213e456884e900722b440147dd915a1f7243bc8b710ed1e6e45b879a90bb22dc42e4853916e214a421c8b71085200645b88008fef22dc3fb46ad910e1ab242dc88710b520f644b883c8f47225c3d14873914e21ca3c5c8a70f151d0645e874090f722ec3a0487991721d0243bc8b50e811ab644c86ac8b1f21dc2c7487590ea163a439c8730b1d1f3643d858e8f9721e42c741ab8f9606aa3e4c7c903551f1e3e681aa8f371f1c0d5400d8f3600323cbc79700191e4e3c9800c8f1f1e3c006478b8f1600328c1c1cf0ac215e443388ad11561bdc38e518188a210aa195c36d06550cb61b6832c8a2f158c28b44c18aca1302262c5650989130e2b284c2898f1594263444b8ace112a227c567089d10661cb8418883b0e5c20e4417872e105a2bbc5610aed15ce2b085728aeb15842ba515d83aa4572853c375214d0ebe1cd83ae871f0dcc1c7511386ea444a892c3a1224942ee2e990baa2ff074c86850918ee6424287ac60b21e9431634d90c4a11b0db48465089872a422282ec5b120b9416e1ba905aa09b00fc826427b86f209ea22cc56f08b114ae2b5852a88570e7c21542f586ee0bd217cc37705f10bee1bb82fa892b0e8424a433f86ea0cfa19cc37506710cde1ba8336893b0e8424e44978742125a1e6c39d079913862b684e089bf15b426f44dd8ada1372179c37705e5)) (q (ReplayFast.packedGroup 6 0xa8e151802b004e335a151ccbb005e32ca0d9c7911a064cb4152825b06ea0de468183770416166410480170482343c996825d06ea0de468183770416166410480170482343466493331a1207a498f8d11072a4c7468b82430b721d4c3a581b3037634642d48437085a345439781971a2605ec38b8605164e2c5c1519082854b340c978931f054a207c5db8cbb07ba353a5dbcd0307a20de41bb820b0b220824007904893ab4c043ec87a726050a960f38d03265a090c1bc8377041616e41048045001e4ccc98f881f105e44fc6118669051a11d4238845f196e27541938d471a82334c2d48607072a01ec31682a5110127561ba837706f20dcc4ea8c11180a2edc6108c1d0caa22b485a886e996f1d4c3a581b3037632f2611cd0326661d4c3a581b303760de41b9829901b611cc2308477184632dc65ecd23199a348469584370e5e065c693817b0e2e2cfa65bc1e706f2340c1bb820b0b720824022931f064e351c6a08cd30b52181c1ca807b265e1e84152c78b054a21ca611c37506ee0de41b98c11180a2edc6108c23183a031c85b482f9a06096c996481f9a064cb498e8d51267e340c999931d1a524cb4121837906ee0824007913f1afa351498087d90f4e10dc981817b1ae91e4698e8d03263e0e8c97887911ab632fc1eb933b265a226498d93330486097412d881d1a2e34a46be8d4519b621f498047919a064bc498f837506ee0de41b985ab197a082410580170b221664120932d212e090c3c886690532036c40f8d03265a0de41bb820b0b22425c1d388270f52090c1b986690532036c9978cdc903f16ac1d388270f52332465b8d0d014a08640ba8d0b2192338a3c8cd0306f20ddc10483750416166400b82411a360de46818377041616e498f92f1197a16ac1d3881f0f2217a436191431a064cb4121837906ee082c2c890970412003c89f9333074e207443e882f2686339c8648d1f1a664c0469b4ce799f233ac9808ce6a687331c8648cd0905f079c681932d04860de41bb8209008a4ccc1d388270f520e4c4178101001a01ec668837706e60c82417cccd1a4205d498147cb905e1f2a3eac7d5074d450e1bb837322854cb61bb8379265932f61ea83e319794cb6996837706f208249a0c00f03e54cfe12d8cdaa63709441ba837706f208ec98d8238a6774cec6c0533d95120c14539533b8b56355299cd2ef0fc222b2606c30518194cde0079335803204da999c37506ee0de4104801905824cc62cd820aa65f01ec04f532d8b22082a995c60710e54c7698e8d02a6530ddc1b988a6a64f182c20d532585860c6a3c7c82b0f1d4c8e4ca830713314c860078208a63f0ddc1bc85d300be084298ec37706f2415298dc599002e084298cc34715150ed62de83b4879b132402a83cca62f0204305841ca62b01f405153138afa1412988c1170d360b0282ec04120b91fbe000800304521fbc153530f911219da986c65304ce4c2e3f58740a61308ec11c8593002207ca983c0f505214c161a28bd0a60701ec0515301864e181c7f152ff960e2c141a38b12a5fb0f742de804b07751246348810509214bee5358a6994d214e453843af880a16c41d752f986f20dcc07c868905314bde1ba837705760ae497ac59525e7004c0fa52f186ee0de40298208a5df194c33a52ed86da1bdc43b51fb83a247ea975cb0917d20d4c5e446958d321a52974c6f70e3d48fe063923e889b074c060844d0af54b9e05681d7032d4a2e0b5870d0a5d032e3b2928a819303240658022a5cb1dfc96c52e3a39e0e1a970c1510dee0caa96fc6470e5d4b7635e82faa5b71d9429c8578a5b3076c2c3525b83a6496a96bc1d30af54b56355814105c120163fc8804a5a721a4435889f111e1b4c39f866ea5a340d401182ab05ed4b3e3288674a59b150429f8c9aa38b47142bb52cba02a1b247c852bf95ca2ad42778ad4a5674acc56884f115714af695e92be9c5b05e40bd8e2c90b31a9495d88a510da21642bd819f09892be629c854715f146ae2f191aaa593194443b52c78c561c8a962c14b09c14b0e29c8a24a5831bd48cb52bf956213b455c52bd89ee13ac56c52bb8d4a1b3a95cc15b0321044608a8111038d4ade2f283e88073100401c8072a56b065c882815d047d4ace27b84f3155d4ac61ba815f038d4abe0af833c884b05842128530a3bb034c8ee528382824a0a956c041026d4aae04392a98c2608f28e6c1d52399486e2a8921aa54f057c88945ff837245ac19e45fd8bfa16442ff52a58ec6074c2a19244a547072c3b7854524894a8606081cb245748ac94fd03901c54a76115833ca4af1dbc0e992568f931f24071529b83460cb294cc1cf24554a5e37a871e889b1134423c84710d54a5605a9104a5270a7c846529182160ae2947c14b09bd4a362a191d0a51748042bb52898ffe1d028cbc765232d46568ca8578a50f0e841cf852ca50b057c0ca52838d560b7a940c42702d214c293fc11f1d8d49f63b181cb0c56026c884521da43a211293dd1a501c9474631591d0a4f3086433b5277807601da93ac03b016d460e2a391828f33113c22685bd0f32107210fc1f9043d49ce04f92718f52209a3cbc7970fb149be01a914f004549b68a7806ca4d7173c1e652698f7e0602933c1610a9e065a932c1ef03e20044931c5930479498637f823ea4bf217c433525d870a) (q (ReplayFast.packedGroup 6 0x172c1e5536780b2071a9b2c99b09e2267a9b1c4f115794d86573935f957613c4569534f8d2a0afa067c56f019e071a9a4c53b0aed23f647e85a4a66b07340e8898c9a6313b4698532b94262a7c08f8a5ea63b0d041a28b10a04f409c57251ff8ca2030440b88150f5e212444791ff01c9197632e85a491731dcc45c52c38c561d8c33a517981821944227507b83c21e1c2c3503d810e08fa81dc7470e9e1ca26c4c7750dc936163b581cf0a7615dc434889f0da935960ec90a89ac719446be4d5f89ca22d492f85749aa7073c0bf4d3d839e0602698c76b257534b61ea9178892312ec2484d078e56157a67bc5b700864c72679c5b7008640f2678c3ed0901338607c912899b3014c019907a99ab0b8c15e801919a51fc608d87f0999f021c11e4a6794d621d62768a668fe31fc421f887519c1332e0e9903a983b079c2d4932a8fe31d443a487f10e5e1fc460e8d891aa635ea60eccff10ea35ec3a48757183a41343738ce1199634cc6b58511086635a2665c1b5209a1d24854856b1952316c1888d3c983b00fc3a88569036a06f42b5825b04a2336419e8ccb032e335460e8327199e323608582d5057e16540fa47f190ea3232082c1050d221fc2646c25f19c121d6646843110e933961228cb582f6028a43acc8d1b0a362443a8cf3259a33942d4843519e200bc65a8d07074d33ce6c28d8910ea32349668ce519ee33cc30382490b5200bc65a934920ed34762a08547192121d66c48c8d085e21d2683c607049201ec0178d2c90eb21d49668d1c90eb10b46ac8d851a66341c2d48d7b10ea1a346b584a50d2243c4698832502160b5415f4d079b0a16fc2de8d0690eb00bc1c986070492079c43a887321061e8c40e93030a9243da6a9c7171a9933ce2168cf0996b32d41ea8cf29a8b209c3d4932e9a730eac93880a29a5b15a42b58d2c9a0303e4677c035223e04da660c3e3113132366b48c8d19de4d3c9af8cc10c0a01f421b8d591a0236142d485690ad6358c696c82710421ea444180a30c6205bc9614d01805e10dc6ac4cc19a72330401790ef1aa533066a28cc11a02359469c807d072e357c40e88270f5200fc696813902de028a696c0fd02161e2c0f48d2c9abf34e401f81f521de169c6b18d529a8b00d469c93351a8934e616b8d389a0315b42b7804b0092357c8b28d009a731d243ab86e71a72070c3a481b50eae0b5485482f7114d4d7e9a78d89049635329a8cb4d013627da9a7c43d19194d0e309823e9ac736143a485690ada1d5c6b183a7269e1b926b1cd63074e4d446b94d6387be0e9a67dc1d50ee60e1c84d915c99eb49c41d34cef991a33d46b1843719e200bc6c285ab07aa0e9c21e8cfb00fa208444185690ad633bc0b7855f0e224d0a677c43d19f633c40178d850b560f541d388270f5233bc0514d63991a358c6468cf519e6361404a8569036a06f42b585ab005e32d41d3843d19f64d7c38881910abd4d7e41088830b564d0e82f8cef849633ba65ac56d0ade0f441f183c900aa32d26b1c43719e132366468cfe9927324c64c853b169932366bd8d631ad232349a18d330e921d5c2b586e51ae635ac288849f192532366bd8d631ad234cc9a185690ada15ac6b98d6b093e32329aec40923454d6e008823ea6b303040e99357a42a03929aac59b078d358e04a803f227e1112646c511192213b46464d078ada15bc68391651ac54d4e08582bea6a315a42b683d10a154d3e1e88504a69b184c324534ba34e19d29a4c71719dd4d1e981927111414d163658879913e21e29a1c5690ada0ff4282533fa2921b4a99dc593047d4cb6024878aa63f010498ec3fd20914c6e2cf849c824f049c41352f18ad215ac5a78c950a76326a966c56b0ade4b16048861d08554b0e388855e818b005c05b40c3818603143c54d0d8ad215ac9614ae19a1a4b1456e854715c14b1629d92cca5872b2c566853b143148f6063923ca4bb1904240523788821cba8f3c1cf238335d42bc51438ada15ac29c8543191932862b6856b191e14dc650512f84b64132862d0eb024542de3b8865103a242d66a783869afb1dbc8bf8d75a34e19da3c9c7a30f25356e0cf857a9aa31dc41c04d4fa38220526a3d21f0e39351601a907c90ff21fc41283a69a6715b42b58d289a57042c0984d29821a125a693c5b504ba07c2691c3a1218934862da91ca9a3f00dc89f4d198b6a48da68bc7790ab64b625a3c539168d3456386816b0679344e1af83531511344602f91e69a1f15842a188bd22921b3a686ca1d2586287a685c77d0dd9342637185fa9a07200c1954cf98b8e0f2a3d2c7b70f4933ae03e809e99cf1434359850499b701f466d4ce38b7a0f7402583b899b7181420d4cd78c0e09247f14cd385c6083a666c7030e5533262be9012998f0b8c15e41278f76049a65fc3d3074d32f63a687450e5532ee35f92c4996708c40b3833684034be465941ff83ca07fc100912e996f073492e42a780160a9a611c6070c6130861a38b64983b30bc618853b164d1fc615387f10f9930163b68386976f102403a4b178f161eca417c6070c59207e303863106a643d23f7c05500dd1e4625483aa8ea70de41b98298854701f420d41b3a63a340c0d9882f0546336c9788027197d0a8e68192f1036620bc15185b7198600a40138cc72192086466845b9864e1fba152c5b7212d) (ReplayFast.packedGroup 6 0x524e3b88670a9231dc4338948fa376474aa1ad43515994e869d08a38a91b0e741cd840ea917513c0e68a1ea91352241a3835f16415226618834516ad521e11592ae8e3f1bdc0a8871e8f8b1bd40a985410a2d1c7e3e2871e90134a644049224a7070cf49c18338a90b14d4882538f8ed613b49c78d30a9074ddc0d1832aa90313cc2a180caa8ff21249f8547da76e381aa3dc4cd0299272e4f58365139551e68498cbaa8ef44d42d25475877e1382a39c34b069a2cd2a38c7e70ff551be1b28c30999333248074b2f8a722cbaa36c1d50af551ae32285a4a8d3221c38c533f8ed61a94276933ea8cf045c24d54659326266418689a8a85f0aa4a17833aa6474c8c4d4546383a64ec2a30d46106b20d7c4d65461936a0d5c4e7545f869a2c6aa2ec12d032134f60a88d3ca8b723d418388eca8b33dd47c183d51ed5515e1a58c10a7270aa4659483382be4e4c19d43e990660fa2a2ac76d0705514e5988c1706a6317a8a5c34716352a46574945315c521d6276887515b62a448a58a1aa8a713b456b54518ed61db462e544f83aa073c5094be397d22f9429c8be2a89b51341ef83e51bd951367cb83e11be9512e7d58f9507c637c2274caaf156213a455c53b7a76e2b442738ad8a89314ec2a28c6ea88f4a3c95e54458b960f1aa21c1df0b0d50f62c8943ca8830b2479d52bf966a14ec62d52bda57a4afa39bd4070e6d406e47a901b11d550fe1a0835706b22c9a7e5cfcb0b96103aa1ec5930ccd303e3538c0ea8371674a0d4d5b86ae0d645ad48458766113c422884310ae21946ad939ea877021404181c69f77003c00880d8898f1a941d98fbb098d185e30b823ca87302340e35437a34e4f4aa1ac4ed159150ce50f811f14d550c61549113285f06dc17b542d8296501417d542b87c636629c4d3890da150a601e8076a71b0ac49c6542789e228c2a12c1fb25a9508e4248816a843166c2cf866695e32bc4577834516c52bc61ab834115e1507e17b82f5028e08329f9c54927e550761f884e08dab1b5451e541b8b42199aa0cc3bf09b1505e3068648a82b057ca09c2a9067550462e185f68cc33e1c2be8f8a8cbb198432e540d8ec21b3a75dc14b281a32ea757cebb09423abaa07c36515e5503634d82faa817157c2225409807604caa03c3a1073a1362a02c3a10d36169236ac6d51469500e47185a4924324842d25401855a0bda9ffc6fb02b2145a9feca2927f728d408f8a088e6f40dc26f46d589e628e2368c6d50e6e1b429b9c3b126e54fe60b0849aa7ef0c2405253f58aa214c29edc1fb1ded34f669e8574a43b137c9ed84d88283031c0a0921ca7e71c743e2c7c502fd4fc6208923ea43b0ecc355921ca7df0d7c57d53ed8afa1b929f5c1610aa614c29f4c55523d91e4e3c980a2a7cf1dac2bd53e5803a006406c53e3855241c29f0c14b05f545468a88578a1630c5c3734d3da16234f2944c36f0d564a2496a53df8eca150c2bb521da43a113a9eec54706be4572406c80d236919be3b4866ea7b7051424d51bf869e46fa9ecc5310a56059488853d786aa4e6a8c6c773231a218244ec88711394f563b7857aa7a71dbc2b953d18ff20b827ddc1a7089d381e7dd8e06a79f41640a653cd8226071a9e5c7171f154f260b5816309354f1e0a582f8a78b21f49bd53c3803201ba406c80d11253fb67108fd707ae3fb28e4c7f705c13f9643688490ae615ec29a81a12391217e42f88109f833f0470c8e0b07a6380a7e0cfe51f820f6c7e64fe587ae0f847f253c18dc617f29dfc4851ffd4ef63a787470e554eee3b2914aa77326a44c9830313294ede27784f515914ed67c68de907c63dc29d9d09305f54ec63b59394a75f154439447df8fbe22529d4d3a915d10cfe0b5833ea75b017c10653ab97b64e6c5ff53a995c613cc56753a78d4e343a703ce171c0e37f2706ce0d1c460f5470253a580a6014417d40c5801e03129d1ca3909da28da9cdc1d5273520ce419857aa74313dc518539f8766131a9cec3dd07c63f028aed15d213621829cdc773246a21829ccc01d016d4e5e088849ca72b13dc99fd33f0af5029635386d28143029400080a0a7270b4c0c85391881601d29c7d1490af54e360af833aa71721e4369466f8cde1b4c9c4c89f11194e1e447866e96eb4e1c1ac834116e94e1e5b8834d16fd2c5e58b8128a70b075c0c8538382260af29c0c1292693002c0515339802e08f2082c3990209275612589d490b313b442c42b78b460ada83bc5ad20ed357e29b8d5e99cb01ec672479180621e4265fc02f197d343e3b08d0ea58314e496052c78ca64ce293fc763258d47e63b891f8a3b70d448ed51838a9249fa42ac4ed10a9452e1a69182a287073c9a45027a296409a696c5ab1a5932868a18ca0a6ff16b482f5301848e4c02904c3672411463e0e9918ea36314fc8d850178a7e405a45ec5611179427e1b8909ea6f709249bd537d86b64752970c35325c110962a98424a3e307348f8526783b6499a8efc55323bd43de1c990f6912f079c44b48618ee62182955c0372095096612c92aa998316ac660537b80f6181c113510d80aa0fe4886528f8d7e4a3a9bcc5c30b8a1d7a687c4f31a1d4dde35382dea6eb08ac68a53738af2211c22753718b3a165c2fa452f8e0a14ba9b7c05d079114be0b084930aa614ba9b6c61508554dae2a9849aa6d3)))) (q (q (ReplayFast.packedGroup 6 0xbda983d25303213ff612d930685230a4c23c82909f8f00b40ba80a29d830dd41bb82d305713abe7578ec11f9a12a47fe4eaf9d5e12bc2518fc6a39307444d241418caa0502052c4f70ed6179c18481fb014a4e5444d819f239151aea35872aa90700fc825534b83ce01ec3c552738ca24d2a277c04309dd3d3693988988fe73a3c2548f4c859b0c0c14f86f729061fcc166558583b20652a41c7f71002520a065c547039e032a84dd53321365282ac1c6b309b1560618c90a88cc70de4331875eaaff075c0558196a38b073c8e2557d8b8e0f1a0b2c16902c9515638e921f28a955ee18b8d64aaf3178c33855778626436a902c16b0e121264902557582d64816386833a916722cc40c838482cb0594011470982d64812382c7050e121692ab9c041209155c6a339070a09f0044827556f8b8a1adc2d2556d84de4eb2ab5c27f275955a601f81f2907300f405b43f9805e0eb441c83a6879b0fe41e6556785aa414aab2c00b0139558e3be95618d661b92a3bc019026510662648494875b159c2b183ac882f159c2b18605082d0ed62b3856507690eb603e841882ab0e6c1d6947680ff21f403f822902aa1e2aaafc25725515576302841ca3eb010c2db81f6824b031c092518da39616448fa518983ce4622790c1d5231913561bb86b50ebd033e26a80ce8bdf017caae45eb8bde17ac2d24f1d8d661b9a6e4cf1d1e420f746e4555d8ba60f2aaadc0691325556635d84de8bf716642c985faaaaf1a5415d46938d2e1a4c3af55558d6e1d7c34b84e0aaa717241075031a0620cb244ec89d220106060e5836701360602aa8c6f50a7a1c62aa7c35d070947a60e891e8aa9b04b40979162aa971d942a186f7240348042b9519f818e467aaa4c749036a42a2aa3c65503f622b291ac7732469551643692d6aa871dc491ac1d52469550635886af0b4951ae31d946aaa7f1e0418c8d64a5c70744971553d85fa14d445c553b99d6419c66d52e3a5c60392a98c5ed2a6154e63a684ff1b1154de3bd83190dcd54d601f81eeaa671dbc96b55318be242aa3f0c5e30ed202fc85087e1213d54be1fa87eeaa5b1da496b886910d6227c44786cb2a571cfc33b55298d66137aa93c653017e4672a92c5b12091548e09780b3033154861e394452a3f173c3af44ef8b6e4122263c4ef098d5476881827aa71317849c494a8a45b48b417d551b80b20f22a8cc34d06b23052a8bc65304d61f84a5455159ff240442889004aa271f8413554a98ed252a2092c655247e0494135530b8ace0dc432a930b04d5131e32887690bc219dc446889310ae131aa88d2e301c5131e42484c6a9e353c47ec550faa1e2f4c1ae8be8aa1f0d541b18c44aa1b1944a65550b8bc642daa84c5910b321922610c1b903292d8e5b18c2116d5541e0d881b901564e14a2e812f019154163078648a9571da4a5553b382964a3c83493ad2765540e1919070825717bc2f590aa824b21243f440038256000c09243fb8b8e0fec2fc54b78b5e166430790cd0bed479e3b791e6a9130c145404c139656304c1a98c4aa8a75224a29548d8ede1d94631511d8bca19ca65fc5ad197d215629b8854846308c488e54518ed25142695c2d51a55500635c94009d771afc75d520d8caa48329c6c70727194fa638093e8a78f1afc9e353ad8ba64eb2212c7090849207e123881ea61b0dc4986525586e24952927c379249d4da62ae9246a04b52348124fcba91a3f2a8ead1d527a9114e22993688cf719eca5b550186222b429d1d3a3147953fe3b585769a8b35141d354fd806e53baa7dd027286a2b42a7cc4e5146d50b6a169068a9ef0efc94754e9a27a12bc2508ebc992f53a464b4c4f989e2cb429d8c4ca9eb44942aa9050a9e7023c292816ca9e340142548ec8a9df16d40f954ed86222b92337c6a70bc619baa75c1cd293d4d2e3b7934b27a517362e6820aa9d32b3ca73c4e515ad46263059189112d46a63b791a90ce953960ba89d4a93f527ca5054e38552429aa70c437081d537e65d8506a89b51349de54dd8b86536e2d985f8a9b318143038f0ca9af2ddc45c8b849b67373c10a8db29b1b367410a8d8c9b833c0c71082151b813c0e10c82131e0553566f494d39dbe085c7c654d18b665042a67cddd1db33b6410b8f60a89b10f4a52544ba89a512aa66c57d0e59532ea4f91d2a99336441f18e4aa98f11dc2864d979b2e0f546ce54c587c60f5c7f74c9d8bce179464e54c38bce1794574549fa376527a993c081264d530625184ad2005384e2528e12a97f07741c750bd8b9a42f2a5ecf7309523e02a5dc55102d952e66d88e050952384a20dc839083552de2e185af0bf147063b791c09dbb3b747c182171bc952d63a387550dd152ce2508e12a95f3f6c80784a1200d519e34d9466a917486451753b7a95e2ca45bb834f182113a69db84e8a89f522ca2751d58ede35d269ec1cf1a79353e3b88d4f23a952c6423923ea95f52bc1ad834516e552be57a83431635526ea4d8aa8a89f513c552475b8eba1d6ca56c111092d52ae9ea85e11ae952a62f08676a94f516c48254a58e9e1d1c39654a3a5662ad456684f515c952863b88386981f1a94607549ba9362a92a4fc7710ce952769e991a7a34e19ca91ad2352121399e1eb8e66a93713cc54f549985c251c413352178ede485aa4bc1d5292b1dcc2bd909b2399) (ReplayFast.packedGroup 6 0x444c853808d05064aa439551db8fc62b4c0d48a7b0ef60774ac08a650602476c948c2831499476e32981fb25ae099a0d4cad10fc62b4c3b48a7b0d4e1dec1418a4d0ca607ec2f183092932099c0d490b3261a222437886710c421caa3f1c7e31dab0a2451a480d84b2203450c47e3851e2b3c315825914320d9c53d8283149a07ec32982670fc61f741264d038f025602406c54708ee2b32132cf1d0dd611c42824259901a2b3c142826515a254fc532828b146a09645698363149a228c53d81fb1a05345e10582090b324ce2681d16f1ddd20361328ad11a2e0c5c53d953f14ca1e0412c8ad303b23b5455e92912642267c406862b146a09f405a9295149a065c5479547029e1bdc1a6829f1a061f8a406c80d159a495c0e9809523b54c8676a8abd04ca2b4468b831714f60964569876326414a4676a8abd04ca2b4468b831714f6096456987630a6a15645669291133e4c861448283146a293431580c724a93b5676a85350ab22b349488461133d4a461328ad104b22b4c3b1953f14ca074c8bf9229149a09f451a91df86c6474276ac26515a2345c18b8a7b2a7e29943c0825915a60764230899f23be18ac51a827d016a4a54526819703322a3c0fd815b25220d3414f813726423b528efd1df101a2b328efca6503a6476c04a925105c1476e8828197151e05841a692c11595345e1328ad110671e046b2480d8ab211bc22e8587155e2af427184fd00d2179488e880d15911ffe0e9925724a22af4170c45b155d099612c8ad303b20b8451a87ff151e0d441328283133e0a14567862b27a2359486d8743159a474429c8535159605848ef8197157a025492b42658ffe2a3c1708a35149a0964569883304ca29ec1898d650f0a476c56742658ffe2a3c1708a35149a089412c8ad30dee1d8435382651aca436c3c28acd159e15840fd930c8fff20cc1708a3504b22b4c3b081d902be4f446b290db0e861e1456692af282a2b3c2b0822314f61a9c3ff8a4d1a2e267c973855303f62b2c37a930c8fff0b8451a825915a620cc9e88d650f0a2b3c3158743282a29ec80e829d255e0764aa4827125620c242f1813d0ce64ddc3ff8894a7a320cc1898a7b27a20a1413251a7a34e45fa9e8c83305c228d456785e304b22b4c315831314f61a9c17e87610ce6223444f86cc90670b8451a825915a629941b18833061e3d92419c2e1146a09645698a6506c607640f790ed03e220cc0088e5d0b2616d40af823f24733ee41248f1a85c31b0c1458acf05c20a244cf85e308de17f4557807500d2388a170c2e10512267a232c5e31f6d0b861708acc859b0d3416642e183a607641458acf04b22b4c3b0827d149a178c32992291afa4b6c05a8535106e2b2a132ca4d04ca0bf412c8ad30ec229341708acf051e119423a899f159250d456681fb25aa55143fe42e1946a0bf412c8ad30ec22934315865303f6178c17095130ce1345e329862b017e074c8ed9109247215e454780952909228e3c0957a85c31a9c0fd81a7017e0b844cf87fb051e223c56786532af120ce82690ed032109660ec838f04b2267c144855d015a20ca12cc2590fcf1904401425981b61f9c0ec8259071e09f42ae90ed10651f9e9b4829484b307641c782fd0ef60c4ca9f8a7b15a20dbc353825905060a144cf8acf0ed2178c3f38acd1a2e138c36988a3111e19dc328845d15791f9ea318aaf0fce116c55e47e78ac21da43288d630cee14d444488770de21cb212cd53f15a207641c7831314f6293412c826585120a2c4cf87e1159d09663f38a4d0ef607641c78259151e28d4112831314f607eca9f8ad105fa09944cf828f159e178c329929b84ce1f943e8821a84cb293412c8a8f146a08940fd86a705fa02fc13287e50fd21fe443682e1033e20cc29a855b159a1dac2bc4833a09a06623f3ca4d0ef607641c78259151e28d4112831314f607eca9f8ad10d4e0bf404a80f50fce267a401c55d0e611f9e05f82650fca1fa43fc87af05c2067c07146578aba0662045c239011650e212cc703249620cc12c872a88cb2b4c1458a35050a195c2328a6506c642740f7813b03e237e40078fb70b22085c1068eee88cb138c3c28d6505fa1d841428a4d051e267c05f828b146a07642b6831314f61a9c0fd8803151e4a6c3fd87f70fce226caa386d3157a179c2328aaea537057c16e82e1053a04f419d833725621c2c8b546578f0a359417e8ad30ec20a14526828f133e02fc1458a3503b20dcc36195a9062629ec35381fb0cae2a3c401c351044a1bdc13287e50fc61fe4401929b05c1195e05f815f0cae1d34957833b04460a7413292d7a8e20b7232bc15f017e15b432b92d7044645ac13281c70fca04f49e852d782be4e3405f92af1a2a0cdc378921d053a4c2c16e8abd0ffa11a41df886d159a528c96b55a9863e1afc9d9904d21da45c2ad3c5350f0a4a6429d8ad32b4b2b2c32087010e5d568e1889090a42707ec05f8653115a484c07255a1933e29ec3f08a4cab3f0c4c9e3559d862e1ad4376559b8ca656663b78d752a65565e3b792392a65565628e8494a97b52f474c541f8b32167c15f941eab27519c65d53cfa79e071a938d271014156462d685ab2029563e2508e6cab1b0c44553558b8b32164c2fb5589a0d240caac3d28f275a4f1a3c1c3790f06196c3af53cd86ee050c9e693958d6a)) (q (ReplayFast.packedGroup 6 0x485a901d203253149f6060865124f956d6ada85490a8e25caadac90f0a86244aad9c4ff2b631acca0355af90d61eb492d53f3823e4fca7e8c54f1fa152ae27b94aaab5b04fc24484c4ab571acc27e9406ab530e7c1d087010aa214aa800c665073a0e7c06b84589fbb06dc0d781949d8b06c413d4eb3873a0e8476283d51fba12a47594ec5a00212a47625287816a11127e8c161250d3ef61cd839d1fa237fc1ee8fbc8e67035c39955a785524e5285ec941197625ba0e1c3170d6a0ddc17b82f50386051c85e875eab4b056c0968194ab431a5c24a543f86be46d2982d1b5287e4c12393c3472901148e3af852324f51c9639387250ebd3dfe53084f714d53a5674a8f6f09523dfa052c6a70149465e2a381cf232d5676047842aab131834307875eab030f04a16c6bf28594b061a692c0aaf7288408f8a6caaf305843875549822e41a2a1cc1452871551e3aa87470dd955163c0959caa272aac1a68a88a9333ebca42cea7095e3e6aa3cc365183533363bd8ccca8e33b2c257900ea8c7563c73a54398d661372a1ad4351d9212bc806543585ae3e3a9f3c031074d4f8601b806c999f095466753d184c24eb254fc1a9153d0a9e19382a70451027e017807b013e1e843d4887d104e089c2c483a6a70f00c42589176a6ef424c8385339a4be15ca990c22b04f54c360e7853b0af14ade9ea886910624ada97fc1d327cd45d68ba8002a52728c4034898ea5071afc9f048058a36519a247c34d053e4a4c40292828733012c1cc878d0f16123c97e52dfab124592954c5b321914a4622885eea4f71a4c24d52578d1217f2920c5c9107d48c622883caa427151445c51cfa39e03828fac2470c62410487a51dba8f241c28dad2ff287e51cc58c50c3816a065a65ac07d19693ff61bc83731ff941b62d982c303e93b562b692409597440c8fa8444909f0c4c107480d8d2a0b023ffc27504191fee26b83ce81cf075c0ca40e181c2068407347b18ed2204c40a889f111e54ac3694519836e0cea25bc577096e213c43342e18ece054c2a08cb685bb030493d917884b315e492f851883531ec456791db101a1ffc0d4899f05ba28d412c8a1901361fec56682e115a21e040e580bf245e1eac3d690b310d615e42ba873909c609acace81fb14f5203640687fb159a1ec456782e115a21e0412c8a190a6a14ecad2480d8352267c16e8a3504b2286404d87fb159a1ec45678ad32542117c55e47ff8f621a2456747fb8f6211d456742dd85ba1ec63ff8acd0f6228d41708ad104b228640d4899f039609f452690db062e29ec90980690ff51ffe0d4899f04b228640e587b1146a1ffc868876f04fa48a452647ff85c22b443c082591432151c8618ad28f6306a43d8824320d91ec60d4899f04b2286404d81cb0f622b4c3159209159a49443fd47b18352267c12c8a1901360b8456881cb0ffe2b342ab846f08ba41ec5578abd09c613f42f280691592039c3d891b48fff0b84568878104b228643ff85350a762b2c380872904b228643ff853b15961c042b581a9133e026c1708ad10f020dcc47d86210c72190c92b9541157a19943af47ff8352267c12c8a1905c22b443c091c7069e2a3c381872d087a1caa170c1a9133e096450c880d146a026c76a8acf25222b342f187ff1ac6332c55e806905c11ffe76a8acf0352267c4068a3504b228649488acd24122b4c3bd809b0a6a14ec56587ff0e0248c294dc0c1215d4a460d4899f101a28d476a8acf04b2286404d81cb08ba11bc55e8aaf0182194407190f329513b560d4899f04b228644068a350136072c23a8acd1daa21ac3d6922f23b70a145264ed58ed6569c2bc480d85ba1da4406827d1da9430e29a853b15961c0496f4ed58352267c56685e30ed2096450c81cb149a549cacd90a1155e138ca1a95a111261afc0a5928f1092430c1d89179157920360d4899f04b228640e5827d149a549c3fdc46f155d0b761458ace849b1c0c86c41a99daa0a0c1268ad10352088c12c8a19149a0894547828f1a2a2b3c56587690ca6476c16e8ad3101a0d9c3159297115e178c9c342dd851e2b3c329824d15a21da40d4822303ba1deca718703214e0e3c53d829d05fa07ec353872b0bc60b7431093870ff5476e0d48a4d044a2a3c12191db0e061dec8f7872aa3b7096450c8a6506c20a3c5678243049a2b44569862b1f72542489384648fc75424893424d83ba1e04ac08283049a2b4c1448a350352088c0ee8a4d044a2a3c88390a7071e058c18b82bd0b2a07c2126ced50fc6476c1269290a3b718ac3b18a6504b228641b2880d0352088c9749297151e345456547df8f020774854424d8ca622bc44792c283533b541418a4d051e2b3c32987df15a61d8c0d481dd04b228641b3862b23b642a43c0824ca3b70c5c126cad10bc609323efc283035207743ef8317071d1f7e56881a90ef60a3c56785e30ed229343298289146a077412c8a19071e0c4c5328361049a18846668289146a06a452686530ed2178c12c8a1903ba0e3c1898a6506c2093423b8acd0c422a3c0a8867723ce222429a880121b21bc4196424d849a1f7c33841a983521f8e1478ace83531f8c569877b14f607740d4958114ca0c0495491db0d3e1cfc3558ac9261a4a440fd929aa61b175c2f28aaf25af13fc37252a98ef60774ac08a6505120a7414f8a8f0e06) (q (ReplayFast.packedGroup 6 0x24a448289471226243c393898b121623d4112890911b30a2c1448915254a2322460c901118223ec48289470ec21bdc2d18325122e008400f85a10a861c9c4bd898b058209047a88f33064e4802460c535120a251c3b086f706da245c4bd88c1124625cc4a0856111b123064b78905128e24049fb853512c215843b086f71181258639388f5131614d43b08917073a0e7c1d0864b12c224b422c81bf0ae613844348745113e503417e8d64925b585cafb892c92c324bc393c6f703aa1c9a497c8f50516458246cc8d912c625d440b887b0caa24bc4c5834712c125d6436857291b3245c800846108be24bc46c89752a66194c8b9497b873a0e8465d896f922e141caee48ff88ee11bc47f4965ab46262a4b0c30710c1251e351890692531a8c483892911f524c62be844492530d4c0b78021073600541d0813322651a8ead486a291ff245c00d80150a12582a351c6a306da23fc37d892908ea11bc498493587360e7c32392869263158c482890327ee23dc3b486510bc2415a494c6a308ba23e2491c905073a0e8449846a3ac26241448b839d074226243518975130e260c42a853712f632ec4a389290ae621a4432886b0ff2227c859888f1246262c49a865512d6116c4b04923922e0c1c8ae8343068a248c9b4891492530e741d0885512f632ec4a386a70df6158429b88c186da245c46046a391fe24044c48905122e1a8c4638461125219443298963125a215429b898b127e0c1c67d4929925223ea498c6a50d4e42f2494c989120a14dc2f189171fd1230643b88650ae51a8e0ac86fb0ac60db4482891703a654cc43286a30d4a357c46046a3922e54cc4328563120a0e741d086a312de32ec4a086a7118321dc32886532bfa258a351c9172a66219442e81d30ac61c4429b82590a2e122cb0c88c10d461a9c43b86510ca6259480089308d47245ca99886b111e21940e983912c3a21dc33a8d7d0d4618142ee86c72106426cacb898b1251586648b953310e221940e9839d07425864b0e88770d3e138409e87c7017e0304b0d561d8ca2194cb0dc93f200224a2b0cc9172a6621940e986a710ee194c474898b060e426ab0bc6510caa24d24a1c39d07421a943538942ac2b1aa497e5613922e11c428695dcac2311c4286560f922e1b3c36886a72c0d583647a94a71171450e3b59142ac1701bc48f501b85fa56ec80d559783a6565ab04c359061a2182b03c93d0bc2251aaf9c39f074221dc97686f52c054fde2d185970b4216741ce83a10d4a1a9caf988fca323074c8c84961a7ee258480c893ca7ef245c2f390a127ee251ab02c7851ac925161ce83a10d4a1a9c4a2495d873e0e844ae515386a6454a49fc39d074224fc65d8964ac030a2447a55d382ae4662698c76b122e0e741d086cf1a621a9cae94929873a0e844948cbb126156c60d6833ca8d30cdc19c81ad0e8642a2a03c9172bb925de05a8198928725dc65d8942a59351a4433491791f6245c27192c92b62581a48bc4e3073a0e8496484db035e245ca0387450b0e2402afdc77f0b0d57e61809424abeb1c0c39652c98b46165c2d0859d11fa57d4afd42e186be0b824becf7309423e0248bc9172bf2245c27195b10ae2168c2cb85a10b3a57ec47e4917920257d427189172b62580248bc8fb2c0a25f49648916ac0b13d423788f692670dac1b8898b1265580e4c08709129d57fe3b88676abeb11bcaff52c9873a138ca038755073e0e8426d81bf08b206dc3a685332bea0dbc34f95b12c12580cb028901120a23fc47c8979120e23dc3b586f508e24c3448192c910c9580e237960311f558262ab84e32b622404afcd5f91209581e2798904ac0b138cad8890109ee2412b01c4e32b62241427a88f6ac03168c2cb85a10b3a23f27d3cfa709423e6a48bc559122d57fe47d84e711ed57f6800892eabf723ec2728900abf313cc47d55f78ca625aaafac39d074257ce65d88eca87f0bf4a1f55f18d6a1ba2af7c6f50ece1c7265bc09b196d57b60de875ea8c7518c73055eb8d0a0a6aaf4c6b505e9579e0af8336ab5f56bca99543fa152529a982d43f26095796237855eabc719a42238480abbb5774af0c0f9123d5776891891f923e165c1cd859d073a577441f8e068a330aa417a82f30e9a1462aefce3704963b9aaeec91f11ed0a361469160abb716b444c55b98b5a09243169073113156de3a687430dd135d63ba86e8923f11bc48f49218b2e0054adb81f4923f0e741cd840f0d12240c480839d0736103c2eb86892b72247c3b7892128da54cc47a8289118d24863b7839d0736103c2eb886b111e19dc328845b11f1247e2d185970b421674491846f08e6116c49088cb123e1dbca9986511ae956e6121839d0736103c3448473053656e414a55d988e60a6aaebcec309523ffaaeac74d0e55574e4a48cbb12fd57461449160a9d3138ca7455cf817e57360e980e2a53f074c94f8578ab97151c0e7876509ca46c492f8576ab93141467384e0ab8f0bac10755c583a646a2ae1c31f2b7525e62b388f892bb23fc38488f092970e7c1d0894b0e1225724a2c945197625e2974c62b25d157060d690a8ab7f165c00a81f4ab7b140483d4fe99aea15ca7efc39b073a0e847f48fbf094a3f7a4c5d5b911e92626ade89890ede262aadec7690ed6261aaddc1d9071d56e613e9160ab6f0c6486d52178ca2) (ReplayFast.packedGroup 6 0xa3e1ee8f66851b230447a4287917e0a34481846d050e23d414788c6850f0e4423f828708fa2404039909110261fe447680730b46165c2d0859d11fa5094474447f803e245c891891f0a02230446d446d920622fc454801b051a007c48b839b002a0e74464846d08fe01c448f88f1098911fe23f88c1120111b6039801f127a235c236828712b224ac063865503f609ac3f290b30ff2203c96a886f12b656ac4af48c991ea232414788d6919323d44c5801b0b3a083c00f8917073600541ce828f11a201c4466891f098a07ec3718db91b7e0f546db48bf917e23dc48b80150036036c038891f1152007c1cd839d119223c63718e0c919322a400a801b01b601c42ce80730b2e0e6c1ce8ddf1bc20f5441f8de6918301cc48b9234915322a445fc471120522a6389847912051c4e38988f6851b007c1468597002a0c540fa428d92060a34891847111ee1314389c069118d1316039839b073a377c6f083d50d12379a235c24322c10e866f083d51bcd0b4e1eb83e31eed01ce48b95dd05a613141e8839d07420c144768cbb0a0a11d423589172bba23ec26283d1002a006c0398597073616741d085f9120617942be8e011c22129470e446b922e577447d85a10b3a165c2d1839d07420b4c18288ed197623f426283d1043201a4463846b11f20ecc14685f90afa3f7a351c459090114562a391e685a724bc47a801f2ba2248416944c5803e131447b8501280d131626288f708e20b4e48b8901118e240ca9981d30ede21ac914888f11d2400447c82d30ca249e2262c2fd003e14544768305098919863c090a88a2b145423e88f68a2b145447b801f0d6a0bf448b846712021a8c18582870be623ac8af83830a3223ec483866111e11a8e00f86b505fa245c2d185970b42167448088f912061dcc0ea865127aa5254432886b2166223c33b85d7042a0e0c8cf890711d20d7413f94028a2b0bf428a4661868e44b228ac01f098b1f7c47a44499e3a14143754391ab66007a1c1c7750dcd0c1e0d790a885a703049ab426d87c63c92082c4770a0901be35a82f880431d942bb401f85a611cc1c188f100de240408280210aba24d400f85a1249608f44c5837b0e06245c136960d19f6505480d426d91f60e0c29b895c80430414ad4806f004209b44b8890f0a7625ca136c26d0a6e1514488426d922614fc4c04021820a56a40378905004209b448089170ed622f48a381d3119109b60378905122e25c4487914312e5008647d802104da0e0c242895c80430e442d180210b2e16842ce8015073a0e841834391870623c2136c38311e2168c01085970b42167400a839d074209b4183c8fd026632ec47688fb060e0c84476801b073616741d0837b1316083c9ed88e8860f04143818905003e0e6c1d094bd060e529c4c5877b21521cac0d6955f220d09b60378901120a1dac13681052b52245c43489050d4a227c16984711306178c365426d85a60f4447d8917120a1a94434889f0ed6215c26086cb0b7a219442e84c50346145c37c873d0a2a18240d38871103242cc4288391096a12cc01885ab074e207443981e503ce09b44b288be85a70b4c037850d122e5782169c06f122e006c00a850d2c1501be08283830042006c00a88fb11e2257416984770aae11d409988dd08de4dc429f806f11ee3acc7de42d38e061de42ad872c820b241c082838312b90416482890b0ace1d8437a891711f61c4c29e8661020a554445482d30d46112443b86a711fe4024460846f125923fe48b88fb0e2614f4082843d19911c4e08288fb120a1d8448a890b0ace0e0c1ce839f0742253c49989450e12260429e9551125222a4af9844911fe10f47fd4105922a23ec1c1839f0742041429e9603020a23ec29e87130a9224143b0890b0ace0e0c48b847508de4dc44a5890d1286260c32885e11afe4d12486c39f07421c247e8890c925b24141cf83a108ea15f49b896072a2919866b6857d1aed0b4e48b839d1fce15f47f54105922a2404a0388c100361674330898b11ea084486d86a30c0a15f447d838300420e6c00a839d07423f547f5900322763c042d6813705a607942e082c3020a3d42330c8c1120a245c1bd945b06421982460c39d074232ec460839d0742537a494cfeb087a3fc248ac9150ae225ea48ac917120a23ec494854311b221a444f891511d924a6482891711f60e841cf838312a21c244c2853711b221a444f8d310ae20e741848949197625fc24285071ffd248e32894a89217248c485940708b61432491c90b11f60e0c4828917073e0e844b6894d12d21c242a188d912ce21a44328857113e2174491893f0d4a121426281a32331248e48b89158d4e0c24a06490b92160f441c18905122e0e7c1d0847508ba25ac9b8894d0bc21c2480689670afa5452485c46f08ba256247fc39f1fed23663b585728d47245c1cf86a31fed1c9e3a6872c8d4715f47f9438391f61a8c39388d908ee0e741d088ff197611d42d185a1064a3f4438781db0ad224144a387610dee0db41c1898b11ea0dcc3c3846f08ba24b4a0d875f0d3e50fcb07889b12f221da1c1c6f706f60d1ca2d838303a2231a1c1c761122e0e0ca2a88130a7a227c4a1940c91b324a446e48c188de1422393c8c1125224144a38913121e1c9c4c5890b11ea56d43b086f7122a2364484835129021c740ce9030922b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa5a4c5ab00620eaa5a3c25d21d127f61888c0c8e53003ca3b439f8e921d4429a839f168e1ca21cfc39f169227f49784b498ad215ac1c88b490a6e14f45ab4b498ad615a41c88b530a862d425a3cb47172a35ac6998cff09622d225cac4a5169310e46ac4b47873e34324fec39f0ad215ac4fe8b47169127f62b4856b1a3915be06086510c564422288c47105350e7e29a81b5037a15ac0cb80b51abe14441cf856f173a14e45ca456f8a8614dc5d3439f837a14d40da8197032a02cc6af85111942353404a92e70ad615bc1cf85430a6e139464289f303a603045cf8ba313fa15ea5d1c76b0ee632a4a9f8c5a973f1d440de856b17fa0d245cf8c2e873f06f429a81b5032a357c2888d4d073e14e45694b9fa0a60cea4fec86b0f5a57321cfc7510e9206f42b58c9506c60d741a88bf5189a0e7c6134511837a14d40da8197016a15a42b58ca313fa144421d84331a7e32446a149fd8ad215b42b58b9f174612145cb45119abe328c4fe8535036a06f40ca87510ad20d8c1ae835117f6144429e8d6918524b349574bfb8ea21d242b481bd0ad62fec62b8c2d073f1f946b2938d073d328e29a81b5037a06546998d6a93fb15a42b6856b194632942428c9a93e727cc2a189fc9abf14d40da81bd032e1d443a49236992314442528c909a8f13cc8a34d318ab24b92689d14b16511c4e6898a11068e284a183c3130e2650bc17b8743060d18fe3c08307272918de31b863f0b49332631c8643128d31b618c94be984300448694c1f806649b2604ca4d09e6295a3f6d3ad251d0a9e43e87ed054d299e68a82c092c7258c0a284da9317026c91549898d661ba24c3c76f0ced26163df81809307194c00f40e78aa6058407349818b5e19224bfca3529f228e24bdc05d26cd25e62f885ed0b491c6e3b1830d0e36487c6a8497582d61c34a09497382d61c349458499067525c604d91fa8123024430e823c92035054154892f120125be203850492db11040cc496b86b648624b4c1d32901259e05880a7125925960e9919292c7136494786b705791f2e3e583b892c317242e380610045257e380872a92bb476c2f793c680431bd429c887710ca00824adc7550e8e1b9a4acc0412485172e2e5951e802b0054a354705802a1c124a8c0152add059600a8164929f0054983494d802a494a4a5c0152a0d252600a9530825700540954947802a55024a2c0152a99250e00a920e8bd700542f5465d802a1972064c0150191250600a92d0927f005487f493d802a49ba11ac015046924de00a90e0926b00548674933802a42aa497c015206924b600a90368047005401145a5802a1692495ca6714dd24a61fb85f88f63178c3d8471d8a861c72067c0cf19f1249e0dd95ec90df0d44437472386221c8a492c6532bfd24861bd930483871e040e1491f83aa426a48ec0c123d10506275814092370c54ad349198ee651b23fdc5cf0ff5245e34b9594922b1c049fa491383aa4722488c03703e51e0e2b48782921f1dcca46490d82163b02485c01522c521d63b588748e3f0d4c38f4909839e4542483c565251121663b58858856f1ae415b4905868251ca481c15b28b924063a682fa8e7307443d587ad216620544568739070d15363bc854c91ff073c86848918a76224247ec70121b123ee0b085532afd182e30591f491f300bc98148f7816a20de0ec883691eb178c33b48f189e64f7a476c0c125c523ae328949e91d3524c8dd8d5091c707548d448dd88ea0a6a46dc1d12941235e941850891a30c442f1801e919f1944a7548cd837e09ea465c1d12a19232632881d52995231e05a926691830bd41798745060d22fe3b1862b0e3522a634485f690df1d8c974465f8cbe09ea429c4f12a851c8e2f1859c8e431c8c39a87208fcb0c4c6b24671844a194c8d986708e271d343a295c10675168e1d9884310a6113c39f939e8b431324688459d83aa165e328801e852709bc149451594da18ac53844c5896212a47be448f8062123a24fc7550e8e1b92247d0c5075111fe6378c1f18ee31b42478c0888fb44f4a7495d688db06c461043818ece351c1c0446b8a8e22e21cfd02d06750e7610b8ef6873712ac24f8fc8872314fc2a4854519490a361a98bdc850f073c0e681cb13c901ce039835906ae2d3a039cbf906be2c32038c50d251d007e3b890b48037006c6f683dd1f2d006e1eb83d51be9005600a84770035005600a890080370a1c00d8771051a01cc00f900100e2235c4ac80c10e264b8a038c01f2002231c143801b0ee201cc0e894a123fe23e200fc01b06f64964143401b91ea005400f95bf0632436c4804015851a11ac2368287003e005448d891d00e2006c48c8653118223d418c953f297e242449285e50a2901c6146846b002a24741c8801b9182262a00ac28d0ae20a1c3b7846b0cd201cc00f89170036165c1cd859d002a0e741cf847d1182262c47a87810bf201c426283192152120489f825b0e2607242238de91b22378c6ef8de11bce4f54017953b07aa11fa262c8c1131611f4146846d050e245c49b88cf124e1794acd428d8b42131414645a1922e577400f85011201131648b95dd003e1404480837b153e0dec4c5846b003e11b414388e311d623a4a9f828911ba4a8c463447fa45224aa23ec8c12c0111b616195be87230a1c3b789191196194c05f81d32339) (ReplayFast.packedGroup 6 0x17a2a06d08b0abd501e52981fb1501500e6898132a7ef07ec8cf4d779aee55642d253f5a7ea0c2c1878aa8a7eb4fd453751fba3f63142687c6bb1a1d4fd61888a5ea7bb0dd40e34b538a6e2d4a9edc5710a0d4e0617c82fb05a20c8a931c00f002e498c0f94ecf842e3b3a62bc1f103de164462b4e3d9c7a091c7244b358c3608ea593d381164e2c641a88b34a79f53b455253978efa1b943ac9396908b06d442281c6a72f1df43729563272d38c635f814b05f20b449414d8f8496091c7218d8f042e38c2721c24b048e390a9a0c3c7079216449a053cd9dda37dc10b8fb49e274f3412582451e254f367b182491e154e7e6cb826d049237229cecd971b92092c00d53978e9a35aa9c8d2830bde4a3a9c6c14b0d7e0aa417d4b2786860d7459353878e2628929c0c35b06ce0d3c60d537980c225329bbc7770e554dc61aa836106c62cd29b3c6b905ed4d3e35c82faa68f187c2d25345811a08fa98dc70b0e0e25e2983c5af25114c162d990948da71da436952f18ed61d8465652e99416047c52052e388fa06a2968cda91d8d4b36aa49070a563171caac41c18eb2070426f52878e9a4a1a7bccf711bd20f5c7bc4b2f8a8e2cba944ce110c914a1e30f86b8867f1c3419f45d58baa169293dc693222149e6abd8acea4df4ddc8344fd18f023f42936c01d01b1399e80082089cbf015c1074d979cbe365c1f18e669f9b38647e683e3201549ae3ba84d4a4b307bc0f8800f22b9494e21e907aa49f138ca23524b9a7e083a72fce5f1cc60f746ca523785d61d7a4b1c19b12c548ae2588fde9dab3b5435d85a4a43f167c11f520f8a1a3c74282520199fe2a7a687c3c10ba925a60e989690e76343a2d1c19f0b4547fe29b854318b527ce4f985370a7227e28fdcb4d19324f7464f4eb5a596403a254c4a91cd93ab63498ea9822244426d4c4af095a3f526d3cda71d5a36bc1eb8eb49b4f369c1f183d51b51369e6d383dd1d511ae635e86b90b4914c60b28530a3eb1a9c53e51e98c321d7a8edc7690ed631e2816c6952059472636d86e10ebd333e6678593212946ce34c870e9fdb0d9c5554e0b9266452a6e7d44d282d135e02e84d69b973d947db86c91f5d37267f6939d1c060f54705426d9b92373c1368dca9b9f0f541eb8dcea33b31c4a248b369f27251c3734def81362ca200dc01b1bde3e4a730ce71285639828c9d4c91ca145d6396874d0baa24ca8b9d14b0e9a0e0a05bc085016d3e761ca83971f39458e3608e10a2c31ad4373515f8b6a4d328aec591041d45462e895c6a25b44b4324514f83f206cc34a82ef1c2216926b6c6bf029635b44a0514b8eea1caa8a3c20f129a24bc0e351438e9a1d0c3735123a286448c594514386ba0d6c59f513d831a061c0e34f9f8d36045c11a4ee58b7e3b926f7cf9f07c637ba896c9471269448e1b38c44908b13441e444c180262e4a079c76b09ee1a9442240e981e603a40e341a390d2219442b885d0982130c39d81a30a2d44664cf8993023e263208cc1b9037e0462884c42901253dfe7bf8a6ea1ff24b427050e1811e071a869c2330c3d14ae382852a8f7300b43dc87a7270117d603782f90b8a17d2867d1d70581433616182bca18b24b426d4ba1a65e4d2c3d04b938d2a0af22dcc5b913a92dbe2948b618c3210aa293c527124d247619a823e8e731ce448e414197422e2c5c98b61175a05045b750bd8e0a14c2213c165084e024a85ac4270a5942c60b390ab82c6008a26bc4d724d5426ea5892988e730c140fd8738a0cb0d0ca4b50619a2a519a183c2a9060d41663bc85570b0d414e2a491008e4315243905037927e40d6485827aa063094480dc26f012116861f885a0a003016c02b81c69fd70b0c8774fe9a78e12627f3c01d026d3f7e7638ebd094a3ac27e8c6b52161032e37b835301953ef6060865123393df60ec9170926f16bc49b95049e4b1acc27f86ec92f70fd420484de836b06d44bd4ec1836a49b260fc1b5183d172e0da85ca9d6706d4aab4e11836a5622291c1b50a45378e0da927a8e4b06d43924db9836a4f3a6dbc1b520c9022e0da808a901b06d44064663836a198a6bfc1b5279935ee0da94ac9aef06d4aaa4d73836a4d3a6b6c1b528751a4e0da86929ad706d4a904d69836a52da26ac1b509a9357e0da93788d2b06d434a4d59836a4ac2088c1b5022124f60da893c9a9b06d49274d43836a453a69fc1b5223134ce0da90cc926b06d449a4d1d836a4182689c1b520b11d7e0da875e838f06d40e34d0d836a1a4c9cb4d07862213cc67d4cff954a13945504ca9928e1ba2652c1b512f60f2a558c77f09fa55824b7c59b0b2a17e23f8c0c112c91d5e54f8ad3068e2a3a3a4c5950bed15b62728ab08ad319448f341b5836a15b42b4850729f635ca2b5d501153d06d63ab81b50e921b9c37485690ada25ba1cfc647053506d63f8839f0ad606d23a8c25b21d90e7e1cf843d1af515ae1cf843f1af506f620385fc836b06d40de8191073e35ec3a887490ad215ac6834ca398ae07d2650c01d047d32564d289a109da26a2648c99505fe2662642c2c30275315e007820c985f09249a34c2d8d061f8a614c0f927212ace5598ab50a722aea613c30b153530362e485f88fe34aa43f84bfb82ee4e1a5fad31b08552e9e3419126974700c48ba4b9f806204a487583a4972b12ec8444b519a26)) (q (ReplayFast.packedGroup 6 0x13c453248bf86c622fc96156378c5619ca45fc73d117d58d61b1862b117e43543395559ab0e08249d6820b02925562b19d63307ca0f848748f6eac67379c87483df1bbd58beb17830f1c362ae403489a8ac6328f41878a28ac5f11e42fe93f5061e2ae457485e51c2e58b6109828318ae3be2b12c7812c4958ae2e385f8ac532a0c3158a86a2d303348b4562783aa1944a4856258efa0a6ab11c6b32add588609d86eaac3f043c15f551590660a6aa28cd991be209146e64c518d121baa61ac34b06ca30d2288cc51234603e42884c5181f23142627c1752c3d2d4ea50838728a232aa1c8cc4f16a60e445984b538722150c5a94bcf979e0d1c6005393a6360ce2855d39321560cda039c0732a2a2f5ab0ed61d188a0d945944c5184a200dc894806d00a2013cb10832106460b449168c509e9711c403a41038202040c7a55621806e01b4027912904a22edc614849f04f63142b0fc02d13a9314603a84710531310e62883a48c93167c3244c419886178c620561d86b20d5c59f561b98c614e462c561998e222e461c4c17982e0d3462f56178c8e190414d561389ca2b6ab07c03503160614760560d89fe4a3ab05cc5f0c562df25ccc4ff2a512e365cc8b8d16f616745cb50b98b5e17b48964c8f993642e464756078ede1d8c64d4eab82f605d47555603aaea157a582c1b7160958060b28532a50f1d549434f779eee29baaffd5930a0d53e615f94211ae545de0189176821f043ca7c522b9a2604da89dc7590e961bb27efd13b24563f7aafec6b50dc957de3ac874b0dcd51669b684449ecf3d9ca2c54e79712178c5c34c97a9ce325aafac69b19754f76293940e8227044c08793dd057557ce53785e70bc62f9a30cc30b060229d230ac6150c3234ccac555bfab7e3f62af6c037230a1baaa35c77b28d547a630a91e8a6db2d849b684d4abc3075c8b855dd984e2982aebc4d5249557461b3835b17b9571e26a831aab830c2c54f4f778612296a6bbc3770d6a384233cc6791aed3d9e7b38f6f07a63dda7b3c3d907be3d9a630c5e70bca3182adfcec909624042910c73d244156e63ba8f92ab6b251c6ba4eeb9dd62dda9f6c77f27d956ce3ba872cab570c1454355a9a43a53eaad3ce6f02ea3afaacbd11108f9565628f849aa6e308bc9b8558d8a421112ac4c6b5128155beab7954aab035634574557b8b32164c2fc456d956a15b455744218d7a1afc35c8421079d55be9009489060a139453e548da91a28baa73d4e715c5555e2a28543167d55563a687430dc955463aa874f0d3a19723dcc1750f711fc65c887f117551d262cd8748894b12947ff554b94f62a7aa9cc35f182154861c195088c931654324551f8bca179c5ac54ed8a8e2baa9b8c2050b494c5e35c8942a23f004c88f52d1a5a253ea822c897208a4c5a582c1af032125c61ad89708e3b1d9438e4af1960a2bc26fad3711be92c161aa8b049b9f11e46e751ad8ee246b2a14c9492a7130be0178c2e991b00fc64654258e0e53b2978c2552851457e3b492f0999f095466750b584ae457a0b4c16921694fce3bd95f49a8f1dac6a3463f862e18fa3fdc6992849017602e87fa9a7f07e469f4f4d80563d32969c76925a54ece1b293f28b1b181cadc43998b1a0e6203fc1e700fd238e32888e2a3571da48d54cb786b632da968d581251d46261cb91889b530d34aa54d698d7e4eca306c60d1ad1348e06c81c698a312ac96843a59f9e36a475841278062049c1d24c079a2a348a4fec9fd180e0c246284b11aa3e54841ac835f16215526aa48aa4aa9b13c42b65549861629aaaa0c92f05ed54ee3c5881d075148ae253922b1f9154c62cc8017041954865ec83651661547e5ab8c5f06ae3002a8acc5306ca2cb234dc69b2792424aa86c3db1ecd541e34984dc85ff2a9453582ff150153e608981c6a6c71c4c9b154ed85620ce253dc30514f5130626081f4a9d71df437354e99ec237741f18f58a6c74d8c54c531da9d24c745ec834b182d4c7698e8357179d53a6598931d1641537e1578336856b0ad419c54c986b20d5c5ab54798ec21b32146c28d178d24164829478a96f3c845a8835f29630d1461254ad89e22a7aa54c95f02d94dde0959376a617031c9854be196122f4c1af8be888ff11fc5f0540f8222378a9b1c345270d4b263b292c90af103de9b18aac81d703dc07581c69dab3b543af4aef96d62bbc5b24b6396ea2d8a6facdf5281e2dfa9f7d3ef16f9529e01f82d503dd527e5c2923516ed5156a2a8a2ea6171bdc98554958e064d0aa49cd59047d52361828a2aa84f28d4a138a38a8ef0ec4906547386160c445374aef86be2bbaa36c70326ed51ae380875ea8bb48d451c53efa7de2eb2a2dc12d025e008aa2aca3f06be2822775cb8b06be2bd26fac35906ae2bfa6dacdb51bea084c7754db5843208546da5449947a0c4451753a1a74228f2a23c1f9041634fe0d98d3ea87f4a0c9d68cba8fdb1fb49414af9972e2be45ce4f9795360c4455c4ee39f2e37b66f682171dc53b6e76d82171bbd0ad615882b5063550562cd94150a42008c0b190e4a87706dc049892e960f4dc4583835d162536e64a68db8a85f0d3c583542b893211f2a12c33302260b02582c34306b62c12a0dc33d02c62e4c19c541582d2059c3874f5d9eba39341228f0ea827031c985487f8a8e2cda2f4c5ab10fe) (q (ReplayFast.packedGroup 6 0x1ad47bf4663a21e13c4aa546178b5e58f47bb86170e921f8c8939145282217142e387250862412ca41801305b253ec9e390cf2439185e8748f770b5e524431085d701d2033cb1e85ed2b6e52d489686132096520c00982d90cc6368c30b847d2932519c6368d15164d185e54f8ad306ba116c30b4da3a96a56dc49a926b2c45198e3098781215235dcad8880c8c2f2a7c5679627157912ee2d585ad1f1903a60748f77058612ec8749633019e185c33180f5053606a421f92630749198e3758e4b2b22498c6d18663081e2ae48e996509b4700ac0188da28cc738f41d488270f7655b47198e970496533a30bc6eb29463ddc12f85b521d21bac16c840f29f60f0433186130c2d198e239843d0536066497181a928ce13cca4c8d152281185ea02847325c60a6a25dd0e9260a49d47258e3d209600442d985d7019e185c2fe957b0bf256dc25d8947047a171c33187811dda424440987d104420f8455b963715753bb654d8aab154e18ac7bc4617a096004498292751c7a175c06786172b1608fc7768731199a14d445c949a9d2f3a5c7b181750005392e7258f5904963dc230bc0e92096004498292751c7a185c00990e92c7a11cc14d878125c61ba4359927aa9ef08dc14a52758b6649d4a48c5fd2af656d44c0527581d23ddc82580130b660b64b1e92750e9253448a285f70fc617142e394fb0e4a13649e384310582475ca3352758b6658f4adb94b50bda44b4309927529221e043ef90a9052a06c432f54918522591c14d5275ac7a412c007962d2bad498e2578e98a3a72adc8a6c5e315713bb69d48eed15a658dc54f4eed89e65932766cfe92621394eb06963a81d358f47bb8eed007e07cca7785931ca639547668087207a45ac074812d03123564a7d814900453b36a41803f29de3b348a68dc49d9b3d941238f909b8b3c446e282171d9945367bb948321d20b5477686109e27092c7b24e539eca092c7c84e339ca2364410b8e3284234534149826f060e498c1084e3d9e2638f47294eeda9061baa074d409209e042408380e924e93abe55b862b1575340e0dc827a91d3043c16046718082549225dcd750eea57520bec29b0ce20a42067cf77019e05f468188e9279e2b8c57285e306122a041838a931d5e12ec57383511f693abeadd8a1f069e372a718c62b18f9340e0be80cf21d253bc01f8ae515c6178c7648fd9095e2b32474c17d019e3ddc5718ae50bc643a47b79435159919c6076827a8c23528ca7d840f20e240ca221c309150105f606785b3228a3ddc0be8ae506122a0471894fa82fb033c2d985f702fa58f422184bb1f21110e2e385c50e9217f4a7d921d0e02110c6af44bb95c618ac57344438ef657620bec0cf0e9217f43f191270b8a171c21894fb226a48740db8914819f1bacb1e8f770bae110c5718ae70c5612ec56686110ce22ad487484e715aa19cc44a881902fa3abc474953f154a52241ae91d3278e4a3c83895870392244c10180cf02c2519a474c62b0ce6222c4438a1f06ce1c820bec5d7159a3ddc08d817d025e412a0bec62b0ce6224c3d787c3143e0d9c2a4817d1a061f7c4d246718c222b3425d844315ce2b8c7bb83ff18da18ac50f867106ce12bc7cc46718c56175c50f83670a92340c3388a93060e37dc47482131dd91846566844315ce58f47bb89812af61844a488c6d143e0d9ca42549193021c7e1ff957a8c2316bc4c0957b0c22175c636811b0c922b345738ae30c56287c1b385491a061e0494486b3222a19c454987090abe3eca338c3670ec618ac37b86710e3e294c0e582831349340e552944f24425242474c76329124154552828308b62694560809b039615ba25dc44315ce2b8c315963d1f222b9c571862b0bae19244c0957b09761acc22d8e1115821e043288aa506ba23a225dc5af159a2b54a7b911512fa0fbc25d4c6daa7e5762221cd750d662b542218ab50d63139c56644439eee35d435a86b10d5e52d42f88979088652245528c6d1a060a540d88e0b0c26455c13d44439aea1d348a58d750d5e17c4359874d159a110ca7bd0e9297a444400981f28887110c88a897c9eff58b43744443888656ca25dcf7b09763e027bbcf7708e23dfa7bbd6211eee58c4966c6d51f0d3ddeb108f7f259a29bc5368a6b0bc643a40f781f12a6a004c2ca964f27ea3ddc97194f72221593e09d81f121da594c7c354f7ab0e53dc947828314c60ec494d8992a59b5884966964f061e2ba2b27d2cd2c424ea47c352cdac423dfcb2793f5061e0c045728a8521d207bc0f8813b2a6a003c00985910b2a16d420792e32cb226a4b2a8aed259a4442b2cc28308ce561c1e7565586c64a34ae0564fac423dfc7c390ed03e204ecb29964f08e65954b2bd5bb0535595651190fd06c23922b29c5b50bc659469658e510496372ab27c1f10b6a5884b26caed0c563e42b25c4f3153d4b3683892cd199a0afa30bc2730c2d5926233829a8c33186452f830514b5591e066865eac8b1acc4bf563ba06618cca945637a12258be40a888f2c6d58b63c095d89eff5884b178f7f14de3e1cb2085e72c5a11e4aad963aac5b29bcb2085e727ea3dfc2fe8e172c5a556ab17d6212c8a58bc7c35645ac42528ab21ca61060229dab20cab9061e2982b1fd0692066136426d85d10c6537861f083d31bc158f61b98379052158ee3448e16ac73) (ReplayFast.packedGroup 6 0x643924baf8bca2eba739d5ab155537f630d870e80bb017423b8dfc9b7717bc6dd4e3788de17f26fec05d21b623726fdce891c5609247524af99f962be26d5c3e51bf52be62e5840e92ff080c14846ef87860182108c0232212169202ec05d04221baa02ec6ef12fe084402e8af9289243a414d84731b552c9e332873301ae547257cc6ef12fe084402e86bd21d22c9c51d8dfd1c2e4a4c1418af89bfb1794a734dab9bca3e0c7b583e329cd2c9e10886ef21d21af48b3840f0ba645f4b2c897f00ba28ec4c78b2720491bbe4bf805d0dde5764a1346ef8422017437787812c8a1bb2593c3b1077e28f42f18a39253628ca4bfc2110dd625fc02e8b2728923e1a593c97f0422017414284710d7a43a457cd3ad1c0e28c24bfc21100ba1bbcb228d0a8cc3085c76f4211842225fc33085af08e65242108c66112fe2be41088d6f296a56dc14d878109aa455c5934af992fe08446b7866115f225fc6c6c4730bf92be689385af2822562c86587e305360a543bd838f1abe06c4381827b047e0044825497f8d061986874897f04222be4230821112fe2be407a868900ba175c3304af98d1255ec2fe805d1eee4a4c14d8295090237f4a9f8b8d0e6610bc20f8e15290616cc6d595b509622be25c6c5c729b525fe22d930500ba175c10890e90d12198651c8a3b14661dbc32886771fca224a233d3dd038d084602e942707fe0174a139483042201742eb86ef12fe0fcca94928f035e198414d948d08ce2e346bbd2631ee51bbe02e86d48423017410886d4846f28f41848a2a842317cca13405d84221bac3778211046e01746b785af296a3634a4890b922ae58b46bb4d8d80ba08dc10886ef1ade2c9ea5a85af164e524430990b88ddf08443758f770dde08e402e90991c651bbe02e86bd00ba1bbc84c8e368ddf3e1484c86ee9adb1ae417c42119eee35b411c82111b1a0174a288f5d043237367388fab048a3caa6ddd3c7078e4dbc2e782f89adb01746c686bc842311047bb805d1b1a08446b682391c6535b602e8edd1d2e35b4aef82171b32092c6f84d6d9ce2092c7d546bd92023b72108c23700ba36347bb90951f0e164448082110d7a35b410c8dcd048e37c26b6cf2b048e3eaa480cd6d120236ea6c6c23700ba35bc2fe94d1209616cc00891450bee36343f18473052a0a6c1c7877b0362357ca4a827a9b1b017411b93050b6636348a2805d1c6f38dc739824b1d2f38641098efa9ce737c41098ee69c6f36641098e369b1b393483c8f848c2f19946c6423798a201747bb8617046e08e43428e32846f1a1411b4d6d842a084c70b49018432084c77c42378c2e1a2402e8f7708e238cc8748edd046e39847e6824b289508de23c8f970f0a0a146b29309060e08dc53346178d1243a423c805d1ade3ddc84a803d0b223e1c30b847112020a447cb88a71c0e080c68886bf1ada250405481e2920311e43c282851aca031410646bda016086470c461780ba42547c3859104be1a248748f7708e2240434586bd1c0e185a35ec68b0cfe39cc6b28291114e1af413d4e7388f2031471cc45f0795185e04a84791f2e359421f845f0e62185a480d0950b2600f423c808700ee08fcb028901114d38ce7198e391e5a09147d64e398496092478b4e339c8239cc1238e569b1b035c13d46bda78e06fc86086bd05f108de11b90fc98db27bc04d8b3894cf38cc067cd8d0432084c71c405d80ba033c360c4712945185e4cd8a15156a2ab49508aba847309bc68b8291060e08eca9882388c2308148a74237861229da074cedb1edd033e375868900bb08dc375861718da185c7bb805d05b20aac15682a921d208dc37580e9019e58f417782ed294653ec89a840f22ce58fca3386c12cb2299c30881d902c24dac0ca4611835213cc3084a67a17e51aa360d49b062244c4a428ad08c232bb45748a23241226a202ec617046e1bac7bb8611278e43a416a92bd05ea0bcc2078745035e017485496488c2f08dc37580e91eee229c762861721d2299c16c8e9725c606a47b8931128ce345485a86c09d2f0b64971931128ce15449f94a67846e185c07486eb1d8a229c01f81f329de299c7b88dc094cf16543758731071e32f4a7a81af09ba53ea30bc0e9046e1bac76288a71eee40cc30882d921d2103c95e963f2622185c68b8e4a8c2f43a481986171ee2299a725c38f035a441a308c2370dd63ddc87482d50c21345e1378d1694cf4b2c6e48ab88d833c0ca388e028b971d7c2e586c08e4b005c0b690008c2f542428cd15529dd08de9828725046e1d240748f771c96412c2d99483002617dc16c85c50a323df40ec8191058206dc17c451981d2185c39290e9046e17f47bb948320960044725958b0bae033c533823f047a146466682831d8a116c77685351d2e18ac51291e70ca22b1a776cec51dda3dc6315962906122bb2776ce97035212ac1d24ec595d20c245414e97a34e26a4184899494cf08dc39285b30bee171c2e28f7729060b6482580130e9253ecad493c714cd392e63688a69b471ae417a4c6da78e53ea392c2370cc716cc8a242378e4a412c00994830b6658f47bb95b7296a0b6459386630f021f7c37484d5052a251c11b880c8cc71c94a5a8b2701d2520c7bb82d920960044067829b08e655ec11f82a90cc52c9e0be87810fbe42a476282948e4b16cc2e485f922ae)))) (q (q (ReplayFast.packedGroup 6 0x15640cc4e4d9c9a0bdaa2ed45d145d51461bc82968667199406b8332a85f0fc43994b6595e22f1ca178b649d8b3b145325379a042408c9bc81969dab1d1476a4c2b9856387a730ce611ec950ee48582989a3b00fc68e53ef821e0ae21e0c3c109b143065758a2106be2a9a2e6d0c122ca09ea049c15d012514ae81987330b990596295852d040e05924fac543096d27ce4f989f499a7136ca7d4cc78026235e663859b19a50c7646b831ca7971acc39b53c380264f0a233c4cd0996119a9e4c37505714e6663985e318e91c96392820c9baf0f546eb410982120662847ca53211e295a43ac92b164a21d47b8405980b203627e5c12f125a3f9a61ac945255d281e39e91a8940b281c4da8a051f964e1a5aecfaf1d860b247a749fb83b2253a4fac9fb13e92c9661a8b5d069a2c927b8cf71069651ba337c9a71f9619bc9c3c1cf0af527ee500853d13f519be4f886510cdd36e60978db8a4db1da433a508f89da293a367c76b0d9d04e68478d1d24da04e29b7c1db0ab24a5299dc13529314cce2ac8976821304dc084819698df31bc63b53099fce1ca2982c5d109c102c605380b100452f265e48bd3068a2c2260acbd7182a0d2c5964d23a0020ba469152eb89623a9a969c073051a1a5c7ef52cb9d4e12c47cd52b19a5604c408382faa55f06e40d88190a537115420751b5a73630e2709c5b5219130964e88137125e042c17d492785ca0b9c199c333124e071a5a8d2eb16a2517c59f4b5186ca0d2c612492196a2384ca9c832506a62d42482d51306820d6454c428d851a46d449089048b9b4eb410485cd00ae1162146c921051a46d2659c337036e32ca93dcaed0a8e288a93ad15f0eca1dbc65846678cce1d7a8aad0f51c89453e1a08b1aa283043c40647278e8a1c9a898c46f0a0d449e28f8d7aa24716bcb154fe7831606140e34d3fa5063dfc83449d180223f9a333cd3f0ccd19be4e8866f13fd4426049892ca20f01ec7a650fd868e0e02867caa915da0d7c5115061a0c23eca396c9330e591a6634c92ae8667071c199961ea197132477644578e02568215dc2b91d660aec0878457284142e628084fd079141e630b8298a0e740d414c44a18d2644521cdc39b0941384ea588c449857384c70244a5aa32314c1a08c2a87370e6c2528fce979f2f3c60bcc1706b20d046184c6f8a7231ba830cfaf09563e6a820cbd711722fda81bca5d14e20d1c52f4bcf979e2f62801c1f9206606cc26f87450cf11a5e68a94670d2d12868048fd50942400a34bc339066e1a5c9e450258bc619ca805c5e321413fb60b0852c8d4710c43514fcb8bc64b4a3fdd3330ff53eb6a1282af206d3e863818eb29eff3dfca334f85833244149a94f83880e4f027bfcd1521251fee1058e670ff634fa7bcc11529e53ddea33937521253dd62048b4b0a213dc65ab834d16413b563a687550eb23b52089c11305792d2e1448074962b0c4c2884b038c2e40cc39949b3a0c24c423f0cb4d16962c5458187e113653dae1888a229ecf052c35f846719753be677c862c9ebb0d3c1b38c249e5b0d1ca4b4e0d9c1a53147e183dd1fb12476046891c9943186c1988ca1101936f610a82191b793bae009801d267607ca6f7ce2f095312a4732435b86b64fba598c6c91cfd0d6e1ad8c5f06ce2cc21adc35d06b62d5a4c5c1d3131531b66f7921918d9398e148867f04f5398675382c71e7937f6988870d28cd37de6fb83d71f41034e0da81c7194a034c0114de5848a4cba659ccb3066e06e44b04de180264e626b9c10b1ae5172e2e58dfd1425172e1ad8fec899f133c2e54c919922264a1d0ce61074236741ef8d9487430f841f28e6285a7448c775428f851e0b4c1d0426588ea09925f0cde11bca2f847b54f17a08241fa787c01901b2043a772c6b529d534d60ca843f032132e665c82171a6937be6f789da88d316f477242658d1211a43be82649e074f2c7c84dfd86ba28926efc3311bf936d61258db49b87388c10a8dc295eb2bd41a98b7297c30f5c7ba49cba8c2272c4d846bdac3a2f82147cf6f051e377a234c68908e211a428686bc9df341cc1d34e4d837e50ea6d9cdb30432084c7684dc58d2a0b6253eca6b14fa2a9255fc03f2acd07de2ca81f694fb0c3457249018396269239cc1d3039e2632360d0fd14462bb44d486c115c911a634284688d834a84562446989c611a2118c23106720abc19e8023036e06e4030446992021a24234805d05021ce49d6955905161b04a3e8f96920311a402e8281275a1a243348f671202094412d8e4c92031a24234805d05021ce4aac86c109d11ce63be954721f21354a2346c188d21a2402e840f08f70a049d644699b8a1b043be86890dda1accaa390f909aa44ec02e828b050211e4aa5890108f611a48878d6b1c0e139c4d08a4f154229f439c8abe92030a2c359956f1201371634486691b891b0634486690d82371423d805d05160a044538f972b0e3c0ca3e46c18d121b0435e4dc580ba1af477c80e904a2096c6e28a671f2216346f54f0388d236ea77dc0b1014e250a77ccef91ede0f946ef4ef987be0f846f3497d92fa3e1a4a8d2b10b4a2544a834eed8d26125276fc999062226a26f0cde12a1a377a76ec05f12853b6e01e91849d8b29bc2798a6a9c9b3dac6f28f851c9a163478747138e264e1c555834515313a5e01f94ee8e4b) (ReplayFast.packedGroup 6 0x18344c050ffa96a504267ac02f19ea48ca7f4d48f124938a649291bb23992ec635990fe95fb2e945d891e515f917ee2fd84712b15384681c80e09c1301d402e4c738b8e0fcc91846878dbe1a1c2fe4b818e2e18c259dd11518552cde34481bc95ef3fa44d9423984de08e4932452386f2095c8f78af708f2148a57bc25723de149412b91ef29de00449a182d10b6a4d3488981b70e060a0c21e826f0e4e56cc9c083208a4b148c12e86852791148e71a825d0a461a0430685fd13020c64b0b4523829a38d403a44cf87c238220a6c4410d0a2cec12e84cf1676160c2c2814d1c6a097416b95eb052a09d418c827721d214242338522829b1a1459d825d029a133e71a941c829b2cec2be825d029a16d4714414d967615f416b825d2bd60c640a6843908ba133c321917526821324291c5250351133e16b825d167615f42c195eb06260c640a6845d08720664a8486490b6a42d42d29289099e384426585250a462cdc6328c7713da31cc93e8b808a47371c6d38d97003605d457b41459daa19e426c9109028a148a59dc25d0d0a2cea704c3d31c112cee59d95eb0632134a59dc2d724a610f4af58319294606647168b3b2019494e92995eaa96f563c732541dabd60c642864e7d98d2031c5df4e439c8639f27dad4fb1c653cd6286941d0a0d39f673e8fb5048a3cd278cd3cd1cb6092458c8f18a953092472d54918a1a385aa44cdf91f364ec61f18fb6a71331a491e8bbe85cb0b9453551fd8ca64e2285ed023220a022a0cbc1d7032e04b409780c89caf28541af8a9a9c5b395c71695a69caf3a8472b81771f513e8639f93b096cb1dd49de8fa122952bc600991fc85cb075452f408d85ca02340e34915922a542485e45259fbe15f423e434b95e214941a58b6485f7587c17d44cd899a3aa26efc6951bbe1d7aa35d2c5066d03260648fe6a8af1cec3665445a68a09ea8a7c47309dd2f2694192dd079d2c6e5e48b1b06ae453aa12d1490da54e6691a8c00a36b1c0c8a54c9d803632728b6c3c922da0f1a59ec07d2ab92ceea8f8b3d0bc62cea64ed1b518e12eb664e939895ff564c8384afb95f615142a18afe83ef004c0fb4afb975a152457d528b9a2a33342af52378e62429ca5d4f6d9eda1314749521fab2216a47ec4eff886e1cc26decdbd1c3a084c77f45338e1a14ca82dc9332b653b3e7678b389b8f371c00d4f5dabea41c2767d497165137d65d485e1175514ce945842f0a65371e13682451b2d318666694a8975f09dc91b408d811a0cbc90f961e96e33b5427047a58f4a048a59fd5911fb216a47ed4b1ba8ae2ca2583d05b18c12bbe6fa8b0715dd2bd657a8f5d167e0d4458d4af595ea2e2a579d4e70bce2eba1a5cb7106962bca5facd1104f6185ca224b199d9e371a047c115011d149658c8b64811f023c2928bf49f5734cc2fe4c61a84a1692620cc6118813b9e7d58df1042e3b9aa28c86910d6227c447952b0d99458e4899162a82f34349f2849ca82b422c1739574a813244c8b18aa4a57f1d942bd49e593c6279429c89ea965f2cbc95f51f58d4a47d272dcd931cb5362e0178d8a92c74a3c4b153c986e65142583d5d1160d4cd629c91ff1899458e0e9899897274f245c94e3584ba47bc342933504ba0c6414d4d939b26085c71a4e1186e60c4c8b1460f9bc250221ced4b9073a53c2267c60f099e384299ac68509a54bde99a8a129ed3129c7b45281a21254a293ac6b51c99081e1038940a3430d1c549519ba9122a928afc1b92539046613d811920693e0e95780929887138c6214ef7862a562260dc76f23412dd660d8b7487831aec1e04e138ae249d25cbc6891f052dbe3b3954e95f302acaf04a05811e2dba466c76f24511f8e1bd94b68f97072c8cd40218ac60082383c3950f95130697b84c0856b1c1c15a47dd8b32505238dc3590e351b06326864f10e5134e21c86c11c260974a778013087a16d4714829b0d820e2c0a6963d09a61c9ca358de325c5134e12e94ef001e1b0469394fd0b6a0a6c189838b029a58f432487e3251254142078af909a64b8a360c25d029a53f402e46b9a3ae1c049409342829b11bc0a6466f855a1ae417c893f119918462a38b96849f52f4a7882151ded0536220840707e210241fe843d08b616d47d88373298a349c271862104ba38a489f82951d2e003c0088013282e52446d68611049e1dec393946b27e645d4406816d04ea0b641c481c7029a13342b7cfdf0351093e2718d27298a3ec42da845b087a0fc4203844104ba3a5c3108409282e52446d686110ade1b0417e915f049e19ba308c2951c52188418982d90c2215bea4886c122be093c2b782191356269c4d28547293915bea378367140a2802127c09b0396093c5738ac10ade2b8a127c09b270e219c43587dd0f5a093c92d8367158d18463bd861122e9505ea0b9490a2eb1dec8ba5491943e1ce45109217142d505e4c78a331476524451c5109836e06fc8844e29a94a505a0bdd46f02f605e471454c584be097474b94b1887a066287dd4b9043253c2113c07b260643ec11354959caa3d941228f149f63097414d4ee9929a065a58cc36115e20d2458c4df39be63ba410b8fb098370d541a48363183552460e59216a8df3a447af81771c911a6608384e08c2309dc308410b82161a6280fd01f1ee540ae83885068d3340ac34c82b8a8bf)) (q (ReplayFast.packedGroup 6 0x2d8e3888b6306a20d745e3410b82be042c19b4f4789de099236bc6dd0dae4c1a467c8cf16f9249e34a89269e87181c842882e9e7b12e424c410f821e0bb4870802298eb11f463a4f3b8d123c262d98c0c9727098410642e78e8a0b9c5c94ed78f020c5caf84e8f84ba391e4a491729c6b1dac27b806926ad376e2cd859920b2161c2a5870e9a5f099414090e89a430b5c09a4d0982ea28225d3c4e300b92e8e21b81988c1b0fc42f743fb8d0616bc3068ba6829b0fc494840eb862a4e5204fc09f029a03ac09d8f5481d703ac79d814d013e427410c8dda813f027c12d8e46813f3cf41fd8ddb013e036c0a691b91eaa00dc1218d2121de472c7ab8f430b4e00bc7ba8ba299ef0e9c5fdc7d71041027e0a683fb1bb646e47aa8037048603ac79d821521de3b5c7a1918d00a60944130906f1e120f4404f4ba39a120e9a1fdc2511e12009c1218f3d04ba3d5c1fd8f430b5a1f5c4108cc1074e3d542d9868917450fee877814d81d63cec1fd8ddb17f605347a183ff1a5d0636203805c829b03ac79d83fb1bb608647aa814d1eae06347238bfb07a216b444c8821004e3cf416c824b0fae33dca414bfb87f6376c0758f3b17f634be10c8f5497f716cc1fd8ddb01d63cec10992411dad20fe2e3883e856f07b40f5822d056e4dc25d1c3d107ae17e42e38f4687f703e41fd8f5501d62fec79d43fb831a391c0a68f571e7a092c5d192ab0b660fec7a383af1e8616b4017840d1e9e32fc684c8210fae33de1288f08881b03e42064ba388f203ac79d8ba30b663d545fdd129042a3b5a5d1c68901d600dc0f9828b08f22e8c9ae86ea974700dc0758f3b00da44a489588a6831b03d412d8bfb174600f40a68f5701d634bc84a90e90536164c7a18d6503b23cf416c901d030640f47608f091bb6091c0c64bfb807a03ac79d904b1eaa086486e8dda974703ac16c803d01d634bc5d18183031204b40548023127a4004874826497473cf40a68f5724ee3c2412390dd21d2376c7a1818d805606320a6c25d01d63a5c16c40eb81d63cf412f8e47029a090c12294ef1e120f360088522829b0f3479e82d71d1e03ac0a68f5504be391c0ba8d2f174611e412e89810cae28225d1c0eb0a4a0f32405c0db0a4905361e68f3d01d638d46ed8d2f0bae097c723880b1e860f8c2d58ba329de00442918f09048a01ec5fd80db02992fee7a18e471c6a3d346ed45238a46557a5d1c25d01d5202e5a380ea879b349c075c0eb1bb60f344058ba31eaa43bc7a183d707c23d1c1fb8f4e9747202c1e680eb1bb60f8c5d1480b879a2e8c7ab880b25523d542d480eb1bb600ac44c8821209a44bc79e824304a2391c3eb8f089017202c79e4ba3a1de3d0a405c80b079a1d42405ce8f079a03ac6ed8f571c8e092c0ba880b1e8616b467a807d00f63d247848251206204ec76b82171ea9202e87783cd85ae0f344058f4319ee3d3c21b8e8f1e7a391c0ba8f571ea206643988b498e2e12b45a749c384a243a2405c2d71d1e3cf41e68e4702ea3d5c12582c301d6376c2d6862f1e9e202c1f183d71eaa0fdc7a3480b8b5a3a3c67a800b00fa2fec7a4842f1ea118be25783e117450fde2d985c707ee34221e6c25b21323d540758ddb05ae3a3c0148f3d1eae063412383cc831b42647aa825b21d23d0c1f1818d0c0e0f367848239042e3b5a0c6d0770e2e10fc7a840eb9eae34bc01b8f3d01d6090c123824b03e641347848e470b26021c81e80ef1072057c1b4818d1d810da6ac2851081d73d5c6148f550b523cf49248f4301d6472c84e859104a2096c7848e47005e1f5c41080f919de0f32075cf5724923d0c6148f550b523cf403182fd05860b5c0758095212e096c0778591079a209c410880b1106308421f883910063d440b7871713860da48e7862e879b3a3c5a493e7095e1fcc1ea8f4f079a3d1a7bac3d107aa1fbc7a340eb85ae3a3c01b8f3d1c8e05d49248f4318523d546978f7503e628242c98b0529ce53cc11f934501d63082a79cf7d0a21539e2d48f0900f633d4a67c3d123453dd679e817504a23c2461784af1eea3d3a924cc291eaa16a479e90ef0b6e43a416b909704a23a3c7238f09005a05d49248717086e3d4271ad1a301f238d23ebc07b0fae1e8c4418cd701460d4c61154c58c0e181479354bba976388c70283df1c3552eea5d83e107c64032a5dcfd907ca3f3aa5bd0932505523e80095529b170e9c44c8d8aa8c700c40178e2ea39f473c46d5445807e490aa20d4411d3150761f8850ca82311442074efb8d6a3bec811806e92cf259c582540f84060b02071d40901c5244e4898386a0e7094483943bd8f1a0ef20adc1b902b62582691cd231ccd4f26a7d85071f0d4d365fa873292db40d414a455b8ab625b4398530381ea06624b6c55b260625b29a0c4cd038d4c0e2ad87310c8e156c74b8730a4934c0c9248c228bd717acaaa4bc1a96e518a5d4c6510ca62f02467ca09171e233c5d4526d81f20172637d61918de31c2657c617090122ee32988bb24da32ba944c1b902be5112493c927022533562ca859119a949f60cc8e2d1411494e07c80370fdd0bee6ac82faa35f054c8d752318a3a503a8e6d53f053546ee23c8074a36f210c8e1475b8bc654b213cc2790eb544b63b791b723551836306912c99f30fcc67c5175862e14424a4c949229508a630382289303) (q (ReplayFast.packedGroup 6 0x61c74c40018a463b2c717800104963a9a000cea7185a3a1c0008db107723b0c0198eb107c2148c76582131d32202c4c08ec902760b4482580110b1a3a2c00286010c0a08fc75c95750856116c44b4005985a3a1c0008db107723b0c11e80331d620f842918ecb0b5a38bc1d3882704263a6440589811d9204ec41088830f52001477c907717021d8c7638cb519d610bc75c4cb581b60a6c18c8a31147a11bca28917f147126060008db1185a2602405c0331d620ee476180011b620f842918ecb0b5a090c128825b10163a2a616c0331d620ee476180011b620f842918ecb0b5a1b5c7458c2d0486096c405c80b1c5d30b636b8e8b00020ee4019805d030e16362918ecb00663ac41dc8ec3000236c41f085ad1c5e0924405423d80663ac4015823c87730ee42c686d71d0d16369ae8db1042e3b242d98de487730ee49ae8db100663ac42918ecb0b5a0014745858d1d0e085c76485b3213217e471785c704923adc1eb880b905e3a9a2c6d35d1b6200cc758800507723c247648cc1103a20a40fc858d1d6e32d4306458d80663ac42918ecb0b5a0f5c44c8821110620743c6887d0c0e0e4c10c85bd19c64bf474c8c1d030e1aa47178ffd04924dec7f1866d2616308a1dcd35d1b6200cc75885231d9616b41c983d1080e0fc444c8ec91d6e207441085bd009621f43c6888307760ee410c82171d323a1c0c38e2f0dae3a2c2c68c1d26f619b4354941304921bcc61146d784a208e203fcc1d00fe1bcc88b45238a463d2a343c6d71859148e000825d101601740198eb1000236c440586871d92330441387a90056349c89f8ea70a4a004429180db19ed1a1e76180011b620974343805d23de11cc292480b800236c42da825d23de3794764821919fa202c74c4de5800a101c6068b971d0e084c74c4cfd80663ac40008db10056330410b88271d4e3a1c3d4823919ef37947454cd9831a303265ac44708a24c9c75c403380662fee1ff84ee806700cc11ec0011b6100ce01984391d9500ce8748ec9087638bc01982191d3100ce121802704a23d447538e8b26021f643d3842d1d7210dc65a8ec6800b00cc3428ecb000236c43348219042e16a474c8e87047a096c128847b1c5e3a2c75b83dd1eea3ac40028f1719ad08f674c86851d9600046d8866921d208e47588e8b07c616340c38e2e80671a2476440059ea20c9c753400198523b2467e8037227e3b2c00080f90066244487482950536164c2ca8eb104c2468c1e8840907ea00147618eb71c5e32fc40e887d0f1a4dec745916b04723a1c8448b95042a12e475e8e9907123aa2019cc291d9200dc89f8ecb0b52090c128825b1d4e3a2c717823d00663e2c417d46319ed08f612d8e2f04a23a2c753824318523b2401b913f1d9616a4200840907ea3ac47618eb728c62fec65f4033806e41bc02a8eb718523b241ea8f8a800b43a40c38cd900663a1a000c037227e3b2c6148ec90b5219a48dd83d11fda3ac47ba89110b26000474582391d0e001410a8e98800b11e4610823d050a1442000c037227e3b2c6148ec90b5219a48dd83d11fda3ac47ba909d203e00040028e991d4e0b44123809f105e0c9c440887d0451001680f8037227e3b2c6148ec90b5219a48dd83d11fda3ac47fe8f7508f20bf47538247105e220443e800504c20a443c28d6521b9407e01b913f1d9630a476485a90cd246ec1e88fed1d62181c77c82471d4d3ff63038e2f28c6092477c4fed880246ea7c5c4ef1d613dd6121825104b63a2ca3186071df13d2e12f8e2e999f10bc39948979d861174219842f083e3dd2019c0331d32412c10a8ec8830f10cc75c90991d92097c765921f1d623a9c0c38669199e36c41f18896999f03d47a548978c0a4264764825b0056225c77c8261048e333c74541879d4e096c07a84331d724264764825f1d963ac414a8261030e0f8c44b418784b603d414d838906f633f46d890dd26ba307c761818718862a7a44bd5db103a085c43e8e8704723a2c12388969303085c743468784ba10e4271806300ba16bc3408eb107c233f472f85f90d0e26042208d5f087a11dc3808f759d8e310c0cc919c9cbf1494693478f80961e3c97e4905920a40da697c1bf05ee397a5facd110c2e546c5fa493d925a2dc23c1d55108b10bd68b282f48c1f437402e403b84b6183c3a882d704b63ff40c181890076307c02e403ba1321d4416b825b00761e0cb0282948f07096c01d829085e3051c179408984ca0a5201dc751025a06240c18ffd011224f40c1875104b60b5c01d808903123ff40968023200234bc8e682f0899b407c7c542f18ea23ff40c18189007602244a281c7125a44c428440898ea206247fe8183128a071c0c782d5010e0224af382f1212e097c2c985950e621c3c2668fec85e3021c12d875103123ff40c18945038e0b5416b8f7504f6425c2c8863320e20bc43c1829b2a7e40c686d85068f0753ac3c185069eeb021c3a88945025a0b5c12d803b04ee25b27a4cf49066d3d5e8a2958b1b453d565768309150d0b16162809e92db398c6b296050e8e25b2731ce6305353c0e7818f649ea343bc168809e9e9f55d4146855303313d261ba81ad0372057c68e4d39805e34e2757c179178f12c4018812921d60eaa5bac4791d5e28c20efc1df2462510a5b1d03d268a06421a1cb7516c62f745b5834317a1) (ReplayFast.packedGroup 6 0x3f7c47b810322ee3e547ed82471e3d095e05280ef26ba0b5c874843f006e07cc2ca816d25562cfc26382d1058601d486e8511223e0f44237816f06d20c6436a816109363f7c19740a584ae533c05284710a220e241b982d705a205b401b90e903e6095ca6780a501f201b4028804f038e0e2c88f8c21063216549558b3f00c6131c161845b26ba11bc51d828302de06649b586d508fa0cbe08191771f9d0a0e5048c61050639740bb84650fe22702141ca0902ea263c51f8a33254228e2052c075162a2db403182fd08f22e1c288831905062bcc5c48b5f044202943e7425784ae11c48dd4257a34603e401b81f30b2605b487482d105ae144414a83191842095c11f845b2aea53cc66692c52bca111212bc0f9006e01b4028911f02da2c5488d90350eaa4d744bd846f1f6905b612e816d05ae1494129825f1a3e10f40cc8dad1ba637e450482451b3d05b6292816d05ae02b4a58416d82da11e4292416d8a4a11cc16b825f168e097416882570b6a2ab42928dcf065e53bc0098011001e04f423b8461087a10c412e8063276e0fec7678e2d01f603b4b1e817d172e45442f7816c87f75214557416d84ba4edc17e8ecf1c5a05b47ef8c9c82db0fec0b681c705d251ea1fdc9150a1a1b84293432f968e09742da85251b9e095c263832f04ba2824031862105fa118423b813d02fa233c51783fb0bde22e40bc801a865f2d1c12e85b50a4a373c12f825700c6118409e817d07f617bc6e3425784ae0cba5bac26104152ab68539509160d2a3609e817c8807100c2774a2783321cc41d28eab169d22ee2d988a88c170c9c3054655880213ba263c2d70001113e288807180e201d220cd4f1083250d217dc0f9184109a63108dfb048e092c713422586ca28220eec161032104f6239807081e72224052d0b30fee4062045cf73042a3bc2038c08b00e21f7c079846101f20a2405240f3850601c418b82890276499462b847708c203d407c8283051211e455a8a49155a2adc5188a770ede031c0fd92551816363c58c8ed0814b43a409d81ef03e2003c2c883cb1c19022e5ce807188ee0a0c23c807114aa01c423c8ae900e222ec92b846101da03e414481dd08f20dcc51d8ae31586179c052856109ee1dac32a80c7150603cc56b86bf0296071c0a7808b1442073c9c3813d10ca0c4c8598a6d233e0d840fc850d1dcd022e076837303ba01c423c82891476495c1418d59152a022c112850d1e5501c645d846124ae03b407a8283051207741b98b750bc22ea427b82690ca2131c8d5912d112622240d081cf10da2124859844f27a60ec429a8a27014a09ac0fc8071145628dc50486bf0296567c75d82fa80e314d45468a0f00e2286a513c4f70bc20a0c1448a0b144e2a36141828903ba0dcc85e850d1b9909a652584f71836194c5198893111252ac43690b30342073c9e98269142e14d4112923b15192ea62308ac111762dd41418a532356224c42484c7018e545c90683b1280e01c456a4b75917611841418ae50bca2ea44c38893111221248598a57158a031c906909f237a0ec4542807115b122ee55c8ab516ea328481288892166224c436888d0ff2178c23c91db05120a0c45d846101ea33dca4e9387149214d450a90192b76066453b83131a321cc25bac289146211e455b846101ea0a0c1448b7515722ab43b786210ca246ac446889311121fe442490b3149240649068a770762493c8748fe496eb495c23080f501f20a0c6348c7b177e46ac44490b3271231e48cf48bb85122dd445d4c7983f2302e12394a891772ae42308283051211e48ed8cb5274233dc6348c79177e39f445d92551126302c4249477249d33de23c91db14922ab455b91d3018e42bc92a83b1249e29da65acabb08f22ad455b9025112621b49e98543155d328623c8ab6985b09146e84bd58a1a01725cec3190fbd2e06161813491eb1da447a41ab8e6a515a0b8d1391b1103fe03d85ad0726181c0b98171004e41dc44b88991e9a1d8c40e80dd10fa4dec3298677112606ac07f804726952d4e07a803a8aab1554a33480b8376202a486c90d20592bee2d690808a7f14fc8d747ff81ae4d3235cc6470d7119f63a1867c85cf1d54173405780ae1ffa0b1c16329bd26062b891629203073c480425388f2094a466c1d3119924de8488b5291ef138cad448978b5a3be243cc3752835202e0d693dc884f005c213467986f64d8a0e0c1c10cf100863b280208d73154435c4779a966386a33ec74f1941184e27f8e528c2306a44fe46018b9651522eac6f50a72144a1fdc5af2c7a172449b91450cfa0fec6db805c8b1b154c47b43cd8aae491a09ec865216621c41b887c704d604f492642b190f21b320e6c1cb039a2662129c0f904a60ac4197c3cd29dd0ac6129805d04a60ac49a1801129dd0ac685a870305621de4a6642b18b1a0de4139826f216a1c0c300828305620c84191938d0a0d0ac62c6837904e609bc85a87030c0206f407d8253019a184c2da8d271d2e0b6421e847308c20cbc1588727108a1752300c6131b6e47242da95b88b1b42d4129858c82f705eca378e4f02ea3a4a2c6c43d24464fcc1484523a42e2f521dcca0915f618445ce423d81ca43cc4c3418786320a62071c1d3242a038a019d4c12011001601683a7104e1eec67a800b024500060198c2d1d0e000484c8ec9042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5c03e8f2301461b5c3d0932d1de1003600184ef011e01b40b684c705a20b0c04f8101001a129c20c843f024e3ecc8088e1f015a02d494982471e661b5c26dc2171e01106616184c702da01b4047800305a2027c08084ef001a129c01882d7083206647d98e7b0953092c4ea8a0904a23cca20cc2c3098e05b4036808f00060b4404f810109de00342538b3f085e106473f8d9f19820f8c317881d22ee39d43c684a90afa141425c84c925fa39a220cc4c705a2027c08081e900620e4c0b6808f167e01b416b84191bf2383c125807d1a7248cc67a94b90f4252ec70688290f16132466d8045088e0f2220cc4c705a2027c080803102da023c59f806d05ae0bf420c8fa51ff2275479386d7042e3bd220cc031058601f41fd88271082228444c87911982336caae94bb1c1a4014223850f083213249aa44a7806240547128cc1104e0fee3dd8120801b00347dc901302ea10fc740400d82de027c08081e900620e4c59f812706d210bc1fa94891cba37e47d293e700fa2074413800d105201240258cdb1dde3e8c22385ee87eb05d47358e7f1b3e330440e882110fa220c40f83ab9c8a1b5c10b8e3a86d314947d94127807a10fc3988fb32022387c1f1825b01ea2bd405b92f1066d000e0b6808f09de2cfc03684c705a20b5c1618535024e0da40a18199075612c400143ab8286027c7cd8e651fb6092c4ea8a0904a23c8a1b4c12702da023c2778b3f00da131c16882c308660da404f8101178e3f647ed8e051f8a1c5c30583ab1e45095e0b68fdb0e2e01b470287b51106417c12b83ab8dae085c77840038756209c3dd800286d305b40478b3f00da131c16882d70586027ca448f9b02024bac8bb412789de023c03684c705a20b5c1618179013e52247cd810125d6049a19ac17702f2397218ac9c31e6506f61938f36811f1a240474143805a050a047c08f0b8e16cc823408f8b66425c5fd808e837701f458b4143805200c46ca408f8d12023a08cc91708f9023e0a186e3011e118416b86df098e04641fd847d0a4e11cc07d80ed29ba48c47d5411983760bf419a408f82861b8c18a83190376023c2eb82d705fa0a6c3a98187038206f42f6845b0232523c13b963b03c634cc4bb891706d104660a1818703760c640e081bd08b605b41e8829b03d6090ca0486e30bae131c16b82fd0232192c19a94990a4e10bc94083f51e5e3f3ca388e750b5a20ba1faccff003e325a19ac5d7020504660a1818703760c640e081bd0bda0a6c16881eb0ea61b7c36c86e30b660b5c699907302321c1400e87371dd906f67848cae828b0a640e0827a82870cd42d985f70b8a17f48a294d10e92562c0dd808f098e0b5c0a18373062606440de847308b60fd40f583890716094413e8d5f028a0dcc26d941708fa129c3f044db894e1f8423e851d0a4d129ea7d8e2d122e4b8a1fac1f30022004c11f829504f606fc26f9597035106460ec8190828716cc8a2958b05a20c849a781430bfa16cc8a294d108e60a6c0f59072866b17f404782d1066e11cc19a831303810cd60b685fd05a255d4047833707ea06ec16b833506410fd6222845b25890cd67be91132c0506ee0dd83191c6d06ee71b808f05a211dc23781bb066e0706128829a83773c24a6e85b30bf21b8c23b86df05361d4c0c38fab04a209ec0d88dda811f1a240dd81b9036e06b42d985d705a20b5c17e81c10dc61b6436f808f09be47a42cf957b1d521e0c2378368838306ec0dc81b7035a16cc16882d70e9217dc8a281bd0bfa44d496e8ea925c60c82047c1bb036e16cc2eb806d02da0b4416b82fd0632251c37186df0382023c69983f50b4a25e42e481b9036e07040dd81ad1d5211f419a847708c2040a19ac1b9036e01840e081ad0b4a0cd482c85870fba07ac14d4335837206dc03081ad03763aa42408783085e14a4398870f066a42c40f58e6287eb06ec2eb896f0d2611bc22d836988fa040e5678abd153e1674566408f837606e40d685b30e9e170ca6e85a508b61a740479127088901b69ae80a50a220a2403683f500e901b61b482d705a2029428882891842447c01b8373071201b4027828300ea0c6426382c302de16344bb846f26ba129c01b806d00a20f4426d94fb0802040c5cf8fce87eb100428880a503da0a2403a846f06d200dc036805106e60e24760909704a20a0c145827d06322c5416882d708b60fd42178a0506721f847bc8cd31c590da616b82d102da0294288828900ea131c9ae825103da0da2253cd7b26d61adc39b4369a12e10041b44033806653042538ffe8c63195c91b4527874a310c25890088a4b05e40ba8e7a88cb3ebc2568fb287f735542578d6e87eb02940f6824302da131c16882d7058603e484b825106d2027c0f4810107ea39747cd8fb91e3600b487b807b072620743c5804527c10fd608083f507f63c8c6278e6487f7531401885ad11422074413882110fa1eec44181290c6205d41a991551cd50fd679c8e811ff60c9c3dc87d921e90da6a4c83691f9e00c4a388e751e5e539404f4369895e027c7918e65189e3f6a197c5ad1a710a0e01b805520f9095e79182471fb5029612b80a501de00dc0f985950b2605b495590e9167e2c5488d84c705a20b5c161935d087e01d486e85111842447c1e8847108de0fd40b781d906d24a1418c829502c208fc81a849b0eaa) (ReplayFast.packedGroup 6 0x9448c28e89001e181c9bd907f19ae308c63981fd0ca61bdc3b18e9d10e6415c354908884034264751825b02460802134c16d1d4a090c15386d704d2426409182011d450a9e1218e85042e3a8c04e82131d2107168a78e9b08f203e46d2825502da3a948a78e9b0b5a071412180db04b6094471591071d110a962d885c707de17e212bc3ff1d4507160b68ea5229e3a6c2d6847901f203d46d28e2b04aa362c40e887d038a3a440d9809d04c23a8c9bd82171d121b5c74241c588f2453c74d80f91b4a095407a8e2b027a05b475285ad01b6095c7a68dfb0dae071212bc47900f63a2410982931d0909561e883e307ae3a8c5c68e9c845316dc488416d82da347c6d241cd8fde3a720b6c1cd1d4609740b6820184323a420e6c25d0d0630a46d285af03763a4466c81c584263a120ddc25d02d906ce148813d052901b60368f39048a3a020bcca7106be28320b9c5410dea2044443910082db000c8f74123800643b2024c12309de012204bc0970f15048e02483fd07fe10040d9812322764ca465c4127839a4bda061c6a70d9d0126024825d2c790126b1e804904b63372024c25100923554ac880c3024e05b4afb93291a6d05b61b98510824f00dc6c082431a3603e430381b30b7e00bc1c981e506ea0ddc1bc8373053219a43168f43112e220434683d107aa21f49e187ef02d9030e0248cc30366085c6c040499aaa06cc0fc875d038a0dcc06181232c7a090c12e8251024e1a2497c8407028a536c4b780db0b8e330c0b980491a3505ce1bb83731a6e35741eb910e809316b40d98049005e0e4c1ba837700f64cbc5d08f4d0f4203f41eb887d02db0b046a093011a49049e091874b0eb21ba43ae81c5036607e41b986891b1a0512091c37706e60482061d09906ee0dcc061812180060c6a061c1b319a2084c10040ad83720584686409d800604ea035c00321dd002628883891d81001e003800321de3f6a003c003237238945cb8fb9255251c4001813b04a2001c09080c304864614012809f1e72403c1f0806a800f0274004800325520484061813b048646140128fb9201e51c400380db015a4da450c40ad8d12000c09d8251015a0a6403980031db64aa42d992af04f624fc15a8904815b000c76d90ef255228647be909325c502760018edb1d0101ae08082c90246123c3d985890b160a9a004c0031db63a04001918523720484061813b004a43bc2d980ac800f0f84257812700d6001c00487a50139049e3cf879d0f6e1e8cab28122815b090c056900f095e206c41387bb0f524d2409140ad9f8211ec0564121a5520002061d2a90002000c76d8fb902ea3a02056c3d10bf217f42e386e31f81028e1b786a72715023e1c9804b07ae54ea036c24704963912030c5b3107d011e27694fe801b1a24a6d40038006023c036816d098e0b4416b80ad00c200347cd8fd91fb639940ba80a30a6a1c5c39884450332289c239847108de116c20884e3136a2d6c5ab8b450cd619b4226400d80c205b404780ad167e131c168809f02020b0c0068335178d003603084c7024e00a4168809f02da0b5c0068e7b0332404c1b484a91f65003616184c702da023c168809f03d2040409380ad167e018400183d127ce209c40e882910fa0e4c014800d1a923ee46a58e5d085e3e9403e8cdb0f1655741fd80c3008e0124025815302e61f1c777884b0dae48349bd8f1a801b0b0c263816d011e0b4404f8101024e02b459f806100060f449f3882702f2207443e842f02423a04735800d075504861e893e7104e1eec0148175024105e60148fb71cfe05d41fd406182da023c0568b3f098e0b4404f8101058610fc03081791f6e3abc808417982da023c0568b3f098e01840dd843f024e0b4404f810109b60b0c7578129842e3bba030c1bb086610fc001847108e600f40b6808f015a2cfc263812700520b4404f810100da0b5c1618f9b1fb23f6c7ea8fc502f21c5c12b81290c16149c79183f104aa4bc42368fdd00c22534ac2829a837710cc21f816d011e02b459f82d1013e06ec7cd8fdb1faa3f1438b860b0dae3c8a0ddc433087e000c238847302da023c0568b3f098e0b4404f83d127ce207443e81bb20263ecc7fb800d0dae3cca0ddc4c705a2027c08082c3178e05bc12d9097053603142c8884e815b05b405681bb054a3a020ddc16d015a3ee4263812700520b4404f810103d2000c161817507fa0fb42168437201e3fc47fd9013095a0e540dd40ad898e02b411482a5086e1492114c2a5015a131c72e8177086e3eca056c4c7024e00a4168809f020207a400182c3015a0a9472e83fd07da10b421b84651f463e947ce81bb809606ea056c2a5015a131c093802905a2027c21b8e7b13aa0c52056c2a502da14d439887170006131c09382d1013e040404782d7058606645a784ad0e2e00a41fe842d201a39d47f985a9049602b482f412785a2027c00183d1011e01b40b684c705ae0b0c6fc8e25024e38141fe843b086e386c3988dad1c3e06645a441279c4616a408093e7104e1ea47578e1f087e10bc6cf83f51c1e092c03e9232801b091c19380810451000e26384ef001a049c00181751f35000e2778003001a3f54277800d087e3992093c2d1098e05b403684ef0006003405140ad87f62212051c09f1f363f547ed8e0503d2040421f842f005239947e2824b13aa)) (q (ReplayFast.packedGroup 6 0x355a01cc7c7198a0ed43c6881d00720ebc6ab80f119be014e01787ee80731f1c66283b50f1a00e4682881d006e360c10a8d3b26ba000c0358d7103de355c12d83b680731f1c66283b50f1a207401b8053007241bc6ab840901e235c41dbccbf19bd0ed601b85670aca0edc1da80451b06102c83740f18f8e33142b3856501e200ec00087f1103a1e341db83b5008a218c6c147f180621fba3e3c5670aca012c1db882d107a1fc43e38cde8fe3159c2b2804b076e1e3440e882d107a009c66d8d670fde10b46ab47ef8b5a0e9a3e3c4170f8d1f762b3856500960f5c1db47c78866359a3e0d16f04fa496228cc619272a4fd2067c0f9019d124e6648382819f124c06782890f8211cc88785e5019e124c14487c126d239cc3b1827f08c211cc23b910f2336552c27885430ae621ac4478c1b0cee194452540cf892603d43e38519019e1f746e0813d1b6a52323eec47904a616d46e78a8c8a331f1c249847905fa04f445387dd0a321744a9047dd8926345c81987c701ea5234874939f08e6443a3e3c49322ae11e417e805d03ae03d409e84072af61f1ca41904b22e24d6a3e3d4dd02f9124e09e87dd0f8e09fc9d6847905fa1fbc4a581ed03d611cc23b8493209230341e486eb1f2d1fbe3ee825d0f8e09fc9d680f508f24fd487780ed08e63c2435a88fb08c209fc0eb82fd1afe11cc23b95dd07921ee494a957f088a507cace47e180f601f479347dd8f8e03b417e805d08c211cc23b860d0927075c2828aff1976124c0b082d08f73154c3dc47c785fa4f1c3e3805d08e604123e3c46105fa4f1c07a84790f8e11cc23b8dbb0a0a1f742fe8f97229e51f23eec2fd00de57a416a8b048f8f118417e93c701ea075c23c93f508e636ecaee8efb086e4c4c3e383c889d713ac56447c785fa16cc3e393f52b163d5c0f582d5226e4c5a3e3c06f2bd22c1416a90c68f8311e45538479060a2a0a3dec57d033112962528bd717960d1c5fc41b5836a0f1c1cb815f21c9133e46d942322f10f6e0e8951087b3436c14c43c99c0e0f241ef84ce87930f241ed83d91c010f266d58fbe836b06d41e447bb8b3644923d9c7b314991ee657f85048f6709fc2398479159e2a7c23b87b7146a1ecc17e830b14f654045328acd155e17943dc8ad32c5e2dba3dcc6b51aea50c42719065151d1ede0ea8acc8f672a7ca508815111e11843d947b5911e46b23d9caaf235a2af234dc69b038d1e9631591a88f4709fc02e479f82a20caa3ced0e7000100ce0198000840f081c056c47711b9012602480ac80130124004479b809223a20efc04903bd1e46024922a8f070124a01468780921a1a087c049021d1d7e0248d22832f01240cb475d80922d92046c04901191d660248926819301240644753809234723a5c0491bbd1c960248bae8e0b01249f746df80923eaa199c0490665119e02484668db3012439246b780923f2a250c04909411ac60248db88d2b012498446678092199a349c0491ecd19f602490ca8cd701247f34139809204e232bc04922810aee02482ba8c2b01246b9460b809225422fcc0491dd916de024913c81a70124069459d809219f22c5c0491b891626024961e8b0f0124b07452980921852292c0491d51136e02494f8898f01248f444bf8092575a256c049108912a6024924a894f0124733448f8092400223dc049228d11960248ca4836b01240da441d80923b0220cc049183d0ffe0248eb287f701246f143f7809236da1fac04910190fbe0248d7a875701243494397809235aa1bcc0491abd0dde02486948223012408843758092350a1b9c04912690da60248d12866b01243af41c78092071a18ac56d0d622b5216bc0491d590b460249340856b107c39942a7853a046c052426baa6a000c854426989620002131c04928421a4a12bd29315e658c46f34255809253e400e8f0e840f155c39882018f0e078485484771cbd07f6102829083cb174410340d980924cdc06c922a839b027c0e2c2c9000105fea5585e11f4105de00982b32a8105b620f8458827f12bc00041258b4e01fa002c1770009037e0018cd503e9029600182d880ff000c8e5404d809a3a6c0528257009a3a6c03f8e9101be08646d240df814a01342008e9a814b01342778e9a80ff131c877404d81be36940e2912901be369461480df1b4a00dc0e28ea3009a0f441ea81cc809b3a1475180df1b4a0134715825b014901360e280df1b4a00dca978e9d02da3a942d6802f074e208444188270f5220743c68e850b7e037c6d28ce919da01341dd8125049201fa092ce8904a2029684e8215014a3a4203fc87d005e16fc2d683930c0e41fc9bd88f9265e30749a58c230cd619b413181cb0d5204fc03f40df8746018c06f83d107ae0f841f18e9d1d423a8c1fb8f3b04ca095206fc16d1d4a16b41008e2b1132208444188270f522074414878d04d200ac6748ced024a3a7c302807d19b633ac57d937f083a33d4060865101be1d8c2a081530dea05fc3de87c1108621743cd8877111e45e48cc84bf25fa19da092c16d1d4a16b41008e2b1132208444188270f5220743c6887d04d200ac20881e51d0a1b5c744937b20fe4cbc6118261017e194c0928763275a09ac74e90b319c64c3a0f2c16d1d4a16b41008e2b11322084441881d0f1a21f4134839319d233b40f282171d46084c748809d098e) (q (ReplayFast.packedGroup 6 0x2b64000803105063fc42e0803720fa013c02283d1076e085440e8f910f1a01fc28883bb172a16541c484b90a4a401a202cce11e0e10140359015042a3e42627c40b20291c9e393843d1979037e00180df001e331a621c6f721f9308e2a78bfe983f154c8ec4c1d8d6650625d0cba11cc10446088865a981b43bc84e8c5704c9302e9748a4c97ff07640b0883716a606522cfc5950b3e166c319900297df0e2c2884be9885e4812427c651109d1986a4a8de90dae1982190c8a706423e1a5ebc275275913b63bc8e04808f13b495d9149008d0b26000809f05923eda5e5c77b214927a60ea81d313d12f1e2288444977f092c68448e98fde11d4b088751000611e44744baf83a638d25d4d59d28d51c2e38590d28e831d143a04049835a0122377c1490ddd149e08d852682b706dc0ad4ba185965102077c0ef21b9202e0dc880a884f004421340878022021a5afc00316bd025e3b880969037003c40d4177803a05da32cc4790cb11f5e3bd8c608f1f0e543c74247848e1f5a299c16b0a6524de1bd893688cf0aa4855415b82ba056a15bc003056d065e0cb938485af119c16b479b8f3602924c5d221299526164c59299034a26144334b9fa34a496a5cec54324312e5ea6191d2971b556c530437586ea41f25c3c367039e151c31587a50e7a465a5b7c15f055222da5b6c76920152d9e3bd8ccd24c21caa42fc85f23e1021e00e808720692d969318f8696bf00dc02e4b5b876245e45634b5783b615648824b4f8ad64e54aa54b498efe45825a1c5910b3208146d14b1789fa49ba58ac4fd25c904e67dd813895f735dc7c34ad9a8e23f6a02ac6b309fe1cdc02a802295ab03e488f4ab3826a075c3c8494f8022005c4e8894e8d0f528c9e5856c8d071a0c3434971a1b625c22fbc5b306f217da556c4ff06452a361e584ff079d28d694e822b1a0500566ba87750e9a171400a4a278d6a250a32dc263093504469f281108cb3196c32c93e48d274ff434948b38ece22ccaf7432ba4ca45bc3a88d27013a3c6214fc6f7053e0d3419549f180d22aca4f7c003213927569438e4c905f102401a882f20dd26d616a918692ff25ec86d845b12e125ee2d7897b087a134c2f6905a92f70e3c0d890db0cf6448c35149718c8625c409e86390ef63e4c2694971827a49724a8c1af037e408c3c1494b821204d24a3c2ad014924d609a80010b9f173c55749298a1a249ea518f8691d72fbc4758bfe922b04d4995800091f32334a9941bd837a3eda15bc203056d0b2e165800091d311c470444c59eda13147b448dd933e2b3c54f90b715790ad615a8480919f0b0c8c34897885a103a441c4fd1a611db6161831e823b43941bc40978eda1d9c658402d805a047404b441981de106208ac11527f121fe1c5878890f7384c2bd4877a0a2126405240779bc201dc81a47eb8006461226cc4dd09b2052467c46aba3ea2a143558ad8847b074c11e466d8cda15963f5856490c750149b3483f83b24a12349c135000118de2e389288c6b171c1bc816d21c9173e41f8a1485eb41c41e785cf05e907f623794fa815302a41c18635197902a6341937681470bf440180a31006190c31c864101520bf4add936904a656e4239867b181a05f2054c2fd2b764da434993f50aba56eca91872710c625344a092e70152408ca0081fd053618dc4014863801e005c4bf89428d270bf4add88a68c7b0efc06b86650d2518d631a863d2b7104ae09583f6909f4b0c1b190d524fd212e115829a87b703041ed4845a1b6147c3c0920e907f047c530483d83a6072c50f482f809e014434a482d999e120240fd437130d170e2e1847929b5206e00b8edc90232d9c5f4862b17cd203670892fe8fdf0f943f747f184063bda3f7c47108931a24345847508911b9e37391430fbb1ad4a2347c9862635a21f2c0030ea10f8633f833487bf0f941f083df1c410f967eb83e51c050ace1e894a28483007415982408f8f288c509830d14191d0617785d1041e00641fa41fd85f24da40fe4681a07254ca051d5bb2c2d00e601c80a2856300e415840ff807203fa306c03920ad161e01c92ec8acf00e43e4456580721d022b1c03910f5158601c887683ef125c0fb84948a9b123c107451f89a614321d2cc43074a149c1348ebe8943138c37594a288730a1c636896b188a276c94c898b10ce0694934441798fa27bc59c8c3f170a1d9c4b881a5196d0fe61fc8c7d1672152463843f9aaae21fc63b43ed9976183483441938a9e05840ed819287ab419c98a43b787be16ac1d443ad8b0e4482168c51f05a103c61d584a1224a132c28e833480c313f43bf8988807303c466280610072361c22084390862337c6ab8d67075a20ec414882b103a1f746608d611b06171c34094da81e3468c030c45b0072361c12f8cdf04ba10c4342846f0ace15845c78563190616d421e8473122a27c40b0809b168500e62b38561007203c46b3842d08a2355c03083f11ae210bc2378d79095631fa030c03901e2359c22880610c42159c2b1856118ce31a42a6842f18d635e438b8d4a81e301840788d570b5a0fe420b8cdf107a20849f380f500760002078c03907da13ba030c03907a201846c183d1076e33141f180f0876f0f449298038876b336c8218afa8073358401c83d1076a360c1ea80f0876b358401c83d1185233141eb80f189de) (ReplayFast.packedGroup 6 0x52d40e186b524d64e54af48d2f035e0fbc21f85531e9e4cea0c6c22b067d045e1d2847d2856052c9378863100a1c2a047d5c114c900d601a872920f90226955809d008606342fe40438f020ebc04790a9035e06c4080804304fa0a1409d8f0929b65374052806f04f616741bc40438f02023c85481af008601bc2e4820d001e0224145904a8113023c3c090a9035e010c03781011e11010e047810123461f7c021811720aa022208bc1010f02023c85481b10fbe436c145896f0902045c2d791230921045e047828b0202436c3ef84812af6468c3c090a9036206bc0d683af04a207a416c825b0b66536c0f591dd1952258408b823083d3023c3ef81010516436c12884812af61e0485481b10b66536ca6e8ca90c6e130422c9469085e100a080c407011e04043c083af014a17c402194b513124b8c1d592f3222104060f483af008604049888ed709fe12620f4c08f0be617c42f68781215206b43ef83af00864c6c19e8101280a08cca7b4101880e4b8a047c71f08b602740dd891d0fd6004c38f85f100fe001c1d7887f00860c5c371831904fa17cc4a482fd0bae098c4bc82bd0a521f3c2d883f3124a16b40e6804d1bf2397404f8fa31f4a01f40f48101011d24960e68f9a8f9f260c3e787d121662234495892514e124ae5da8bf11256467a4c1c21b14b607ec520492b976a07ec5e249258ec640fc85086511765247602183af0dc610fc43c42638f02098c971487f804a1faa43cc3a503511c7e18c83170dc60ebc021871f10eb066c971471f827a468c18c86e3075e010c0d485b1171a18d670d813f1c0916c60e6949888071cc431a43af8b664aa4344948304a209743c090a9035e20cc86d803f008641440d482312b6e52d4654839b054b10bc30f4231880e18dc282957b16e1010e87483af0b6210dc03590ef00860a2c4e182a505b2100c13e8ed72b6e41541189311006606a22d8c87520ba1e042d8828b0e3e32a243ac31921dd187630e865e90970b0cb184845955628bc5c38a12847b194c05f823c9043553418a47e7819e2f823edc0030645131626280008f37194485691ea81c7030407147958ca61da433b444184fe110232ec3130f3515fe2bf865c8e6b116c5f546d592ee00fc08446c989c641ea34ed5e52b791a4609a92790001077e2e180ed0f662a7c34485d7155e2b3c55e8925018e224c4368849123246f45668ac90efe1acc27e84d903be0cd233dc7350e7a19da336c6e110fd19761c481e286970d2c3818aee8c8b0e943d9463ba2fe21ac3d681d3214608646b14441873e452c39885572b6e20b42d98636873f0e7c4bd9616873f0e7c42286ea873f0a6c31d86452b710a563f38803052a56ec1cf429590061f9c7d88389062e191c14a855b0aba120422084310c724ad45814659a6d20274b2b460f9096185a2e0c5e5130510e6557841780d2267a202c2d307f2105ca6b843911722ca2036c40500da39722dfc6d524f9124632e86a2883b074c896440580da48e21ebc3d71bae37621ebc3d707c63d121ffc19b21264f1c60343739ed6284a1a9c3890eb106e60dc81b108390ce621984588653076441f8b532209022e04583fe864f219c443871c8543151c4c242898d5e16542cd838306e6382c747867a84531abc34e4017801e005c1018942837b19443b7844c824b289caa5408b857219643824055943e2a4c1a98ae6809f186c48e40499f4e3eba022c7811e3900ee01d8037051209f403a907d009e022c03f800317de0e24022809f0eb2116ca1e4045850600ec1448075011601ac24880370fd601fc2ca8bef00120494001907d223e3084670825104b609f41218405008a0c7c02a81a9026e565a022c29d07a200c4aa2928f274a1a7c3a68755197a0ce402481bd045211bc1948607064e3ebc7cd892b07260a84022432986da3c6c7978329211e2a4464a86530cda435a024c3d1006211bc0248f2f1e6e2a442f18a968093181c7f187d9104a014c7e78f9b1f863bc4813892b10ea0e542e08048880b0a745f78289001204941e8907d04fa00c473a8e3b1cca39747228e7f0726181c11485bf063e4a3c9d2874d0eaa32f419c846f204e24ac43a8049809210122dfce451cba0c9c5f7849f2aaa45d443c8a7303f62912045c03b051201d4200849100760a0c128825b0062022c7bd8f731f0e39547b28f15197e16b40178246811700ec144807507a23384128825b0062102c59f860f042a022c71d910b1dde16fc769460f9cfe3cdc7db8fd9005e16fe0298247848e2082248c03b05122eda005d3e7104e1ea40ba8fc7001645da202c4050d220a847e48e6d21e23ca2202c1e90b1e10143ca8e751cd21244736440583d221cc40e804500a63c8a114c5bf0b7a3bca022c1e910e61f3440e87db00a64c047cd403b80624d748d180f907a208a495589ef0dd6436c01b8ce1050641f40228051007640347828fd91fde1704a7d8fef201a12e426f83bb0e8a1e346b2881d0c1e32fc73f403b8dd6436c01d84051dfa3b84257d3a3278e08da202d0db042a4b3201dc6eb21b610147708f7b095e00ec7898e54895f3e1c7b98001027e34b440e878d211212e49e44405842a3bf477886c9080a12bc5684405800200ec777824b1c7500c68d180f9006233bc205901500063e4467082151e0d00c62048c4f19c23c1c80784051fb6)))) (q (q (ReplayFast.packedGroup 6 0x2aaa066c13d08ee0332129c0f5051e0274239801508f20a2440882530156453c07c82e5273a03ec076846108e6453c07c84ad05250b96239801508f20a244088253027a453c23b80f90526138c17293ab0c564e645ee42e595de057c1a14293a896092c1d0428f88e6005423c82891022094c8a780f901ea04ec8c9824b29d10a261298015027a11dc172847908e61184144828f11d62f62147c461002a04f423b82e508f258e491a852317b50a26a878be517a62f9c4648bde84a7005451440ab802a349a027c13d27e9005600184730156005402794bf229e03e423c85fd04a60a244538f97079211846dd428988ee249a129c4770156005428640ab88e6013c07c805d0b5e531a00ac04f0b5e0a2400a804f0b5e1baa027c0ab04fe094c027835b051e29649138a0a851f0a4c1ad828f0ca6013c23b813d289e094c2398461070a470490c85e51cae2aea1c2c3050a6a2b841c2867923ae25d4208915b1ce6426c53c43859c5217941fc435b8526013c23b813d289e0a3c129835b155611cc2308a130a8e194c3b785792382219410a85e52166467c61b435b827a291a149c473009e11dc09e944f051e094c14983f906b6214c201435b9426151c2a28c528527094c147876f009e11dc09e944f0af221ac44788b90732306c523428f84a611e409e804f051e2a9c23c90c124310a3e23c94ed1441094e09e8477154a11dc5738197009e11dc50f91f108e6118440a8ab50f6a2b020cbc47904a502ae23c81970156094e23b8ae2832f02ac0278473027a047623b847906b611840cb82530ca204742f2960b1a9e287a129c4c1171d065e230847706b6513c0ad8771070a532c40a8651111e4474634415b88ee2a92055c13d04a6056c0278197170e02aa0cbc479032e2114599419788ee513c23080ab0c56065a0adc04f02b62894027813d08ee513c129828f08f2243c2bd886b10e2223c40c937d08e631142f289870ca21184625428f88e64d7a129ca3f009e282423c8a3b2532151c438881923e204f4239846116ee2de42f28568832f094c0cb8a0906ba232450b4253947e172c4648ac6832f151c1af898a82b711e4575411d9c622e12055c47708f218045108ae3240e2a9a027c0f50156033c001813d032e056c12980f900ba013c203859d08f20472027c0ab000603d409e80cf032e056c12980f908f2013c2ce811d85263c4c533404f81f202ac001805d08ee14340ad80cf03ae453c23c957b0b861b748b483f705ae013c0d981c704c20474a5e87b284a703e402e84e3019e082e23b945c82b702ac067800301ea04f407c805d09c611dc0ad419781f20174271847704a6056ea4a945c819b509ca2e40c99ce60d1c99e40ab815603240cc843d085e11cc9b4815b032e2be407c824302de453c23b80db019e03343ab8003276a464c14780a12ad61ea4074888504a212ec5b294d90a0a18b426485e51d29033605580c90332056c58281d71206128400180cf087a10bc23980ed0156075c13f816f08ee3e1c2e4956b0f725724105859b01991726121914f01f2299c074825109761f8467a44a1815603240cc853501f204f423b8473019e58640ad81d7226e453c0f584e30d0e55ac0018b6501d1056e05580c9160a056a0cbc0ab01922c140cb815b88e6056a0cbc0ab229e03e4121816f01b6033c001815d9ec237747248f5924e23302064c0c9019e000c7b240c988f2032423980ab02b6408c0ae896f027a000ca6d85c70aa614d48a7847701f244943f380cf12fa58620adc47901f202ac0f5819702b6536a0aec47308f20324abd896f26d217f42e180ed0156075c08e83f7032e3564abc40c988e603e48a780ab03d603b40eb890304fe11dc00193690942143408e8505032e356406482d501d6057426480cf099a1d5a0aec15d17624de49988114894311cc23b80030942033c7c345bdabd23d5a2d8c28f292a527a2d7c0030eea513423b872707060cd420387030a0a03b407d85af0b7a16c49e345bd8cae520c05245b18e4e0e0c23c8f088b5f513439383350e061c049b485af278e55ac57f45af8cae07ac3c182d88b3b03e406786611f19047600184770a1a03ec076836901f2167436e812f08f20b5482594db04a24da447d8cb30239167623b8505025e138c07a8951085e10f488486d704a203d409e847701f2033c53394d51e265172294c5c312b51306643862b1915128e5739497155512466dd814b1eba071a201c5c10f650eae834939102961a6a1cccabb142a2a6c2358ab485a307ec133417d991e584c57340cd85a2126a056c0ad073241341f880cd0b86256c28640cd8732075c1d5829101ea0fc40668491095a05840af818502ba17bc23c817d25124d0c2c995730805124623083988807111430e9180875f1b840dd831b255a51621d5c13d0733413405683f10a1a589428295150d123c72056c0ad0f0e076c13543798266414434c8506867f190423981bb12fe585a131c6050b7a0e542d4887300960e54414878b0732574caae423384ba0172118c2e307120e2c3fd421180f61e5c9bd420da386211c8bf4205840a0aac10841e98abe10bcb0041c3a3c257ba08bcf870002128c7c0410180ba097437585f10bda52d423e8101022e066a080cafb0202262483887810c31040657d86eb0386040430c41c3874a11f437585ed2b6e) (ReplayFast.packedGroup 6 0xa1433f87c90fda5054a33407580ea1e143f286850a164af413f8b8d05120d8c1a48abb28da2a2a144c7850fca0a143448c571dcd09fe6f886851c32092c4748d9884a708cc18b9604846703dc145823301ee005413f89bb04a6282213fc3170fde52543c2827e84a703dc11983170fde1e1400a82532526525413fc2850cfe135459a83310c7d094e07b8233062e005403a87ef1b22026c5184233956a285407b828b002a266ca518a310136073c07b8ab925fe21ac3d6922f050a292207bca9b01b7036c23a8ab481b703dc91a84e301b615c411982530ad908ce07b92b3246903de06d837b05fa3e5c34486b50705036e2b8837b01b63e5c07b40db957615c41bd86b501b60bf4aee86891a16138ca4b8505068e4f8c54540db8ee62aec45c85430cd2117c1198c6501b623b445c85430871094e34486b31b1108fe23c84750809040609a810084672adc23c89ec8417450c19e41df84c61e8207fc07b0b5a03fc67a40ed8b5a209c420888500a60f4407641dd926212020b3c015075905763b4860c827b08fc7314121862a2084275856c820b14c48f680c481f73c5c9bd40d993a2036207cc05d08f2581489040f5837608ca076c01519b6578c84040e7802a0a62057d133038a1fcc492405f815611f4288832306361b8c1ce82e300be0a04a1f847d1fbe11c4989405f80be11f2055c47d05160a149ae813b18ae0e7202fcc5708e23f7c2be828500be5724174812080bf017c2e98e388123403409f8fd8809f1a249e0401f805e351200ac01f08ee11cc286801501da0a24048813d002a02ac18d810501da03ec239846103be03d40278243229e03e406d80af02de2be407381dd120a0572057c13d002a007c08280ed01f611cc23081df09c611dc23c89150d22550c14740ab803e041400a813d01da03ec239846103be03d402780ab229e11dc23c814b0922071c336820b04a602bc146816b02ce4db4a054253809e007c23c8477002a03ec076810508c211cc248866d012209fc07a8af901ce4ae426d865b287d082e0e389d106d204d43358161075d077e17e84910c31077600f804f08f22cdc4b7957b0b861c3c1fb410588e6041400f41d7940e4b22080c5cf0099007e00a80ed0512075c048827f01f603b409e8015229e03e423c801f03be2bec0ee93f50c320404ac3896f0a49077e8a7801f03ae03ec07680f5009e04f400a831b293211cc23083ab07de12647a741dd8dd64fd457d401f81f603d4027813d002a11dc23c8acf0f66023c3298a9f0f6e077c0ee801e83bf12948b8807283bb024400a808f03ba2be405741dd802a023c05784730bae075c048827f01f603b409e801508f22eb4375831b1ad2039c1f741d7809e024409e8015229e11f40eb8af9094a077c2eb81dc83bf11e456787b30ca600540478477009e581c33b88951032354454f41dd809e005409e914f08fa02440eb8af9094a03ec07a81dd027a0054047804f229e11dc07c8473289631ba0ebc13d229e11f400a808f009e01cc057415b851a0132057c015026a04f423b804d032e4cac23080ae823b065c45c932a81ef528c91a40cd9e6a1372027c0cd027a005430c80ab197a033417e801508ee013c3ba91b507061ba44a4850508c22572027c0cd002a013a057c015026a024405784730156453c790939b10c214d427180f7102e1114a3f8644819b02449b4801501561cc429a80cd027a22e448a40cd802a11dc14793690123075c08e809105fa22e429a815a8123075c08e80cd027a02ac00a80f90122028c9fa805d09c6525c1a5914a812303e408e81d7246a138c45c853508e602ac8a7847701ea1e8c2228091292a509a0ebc46108e6033409e8015229e11dc10582530eea49b4271850519ce14a490783350e06257417f828f03ae157407681df05ae1332147c135032e0002129ca7d1251082e09e8015064602ac066815b0aba452c00a8135027a11dc1a5804d032f50cc566415b81561cc4066411d827a11dc55280cd027a00548a7847701f211e45178a5f154e1dbc239846115362a74328828f153e13c40ad944f14264cac8ea83610a8a24242eb811c82b71574981411d9b4e06949b940cf8a1a0f22066c0cd019e04f408e8a2f023a11dc0ad8a38823b04f400a8477019a552408e815b802a033409e8aef01f20bf45d39496823b11cc09e801515de033417e80ab229e11dc07c8479032e0bfc61f8c5f18ba11843158dbb1bee3e62066c0cd023a056c0cbc13d08f22114553415b827a056a08ec13d019a0054577820b0a6a3c84239811d032d082e2308473027a00540668aef08ee082c1298a0916fa2dfc2a3948a84a703d409e8015229e03e423c81b304c2094c191904d013a07bc0f8800f0c8a164454d8a8d0035094ea4a8ddd04de04ec76c420b88e604f400a80cd15de094c1058f6508f206cc130813d229e11dc826864509c64f5c08e8ae2841704f4066847308f228ec504811d08d628fa066c47308ee0334a1380cd027a082a066c46101ea02ac8a780cd088a408c07a819901f603b40e38d5902c25674881859321925252066c53508c20334129847708f20a4c1728ae3109e2b02172c47715cd0a4e2308473027a11dc7908a9b05264d842514293827a11e45538a9f153a18ac2789272851f03b400a8289807e2aca066c253027a11cc066835506c6)) (q (ReplayFast.packedGroup 6 0xf8c98e88b914bd04ae42993bd015202ac18d807505fa04ac3988295026a468c3ba895f0aae14d48a58703086e04740268da7263a06c433e805f18291ae637184408aaf214c2ab873081f303e413246a390c20c52345c76f24891a0e09a864500991a0646688fe86830d041ab8b1e8cdf0d041ab8a10836315c407a87312a7a02a2023c76b008d04e60d881388cc355d45d44649878a2522323c3c51c8d190e4208ccc8c731d543a0451f8a3e200a310c55b21b100c60188e248b6b147c398456f83d62d7a003c1bb000d156e10080f48a472f2c28fc55b01e905ce1af817284af468c12b45198eee094a281c2fd169d0016258800489a719bc6d142bb81160aea249c2fd0a31046608c83a4887b2afc7a443e3839a24947db83e31bf10f8634583e0878b11bc07a429780d211e20ebc8cd22fd03d60eb80f5078a1a0a0ebc1d704861a140dd829710c603d42868685092603d20ebc0f5052e1a140eb84ff09a5075e12e80f50376075c3c5920e83af140c50481d70773073c0e5852283af0f1428183b90d0a28ec310843d170a075c5c5443d81ea0f1428183b909c61a14310851f1bea10f4808451f94761794a4e40f59a3e03d2281c25d1a4e1c2ca9f8503108a468a281c6850376147c02e4493852e13fc28f43c58cc206ec1c781b10d0a1e8c249877b0c8610f414b872d294a134c35183c509011276575835115290a5e12e82970d0a192441085b51d2e2d1c89f8013087a12742b7433f8d02573214bc33f0d72191c14b850310710a5e32382970c8618e40dd843d0d0a56e482d94a50b8e17b43514503867e140a35cc6470d0a06ec3ff82528b6b1a140dd825d0366094c2da86b90fff1e8c4b846b9883e116c35c87fe8b6b097421e8685086219242da950527b121fe0d48b7a90c701141294861890a0d6a341c25d0d05214e34281bb073d213e8389028908f4b2c7d948458d0a134a420c43d27e520e60dd8738852f1a140dd81b101ae0e3c14b482da32254ca413cbf9159e2c345fb92090ad9208612e870a902339545988e748ff714e48e847f3821a50e23f7c96709c11fb68b790ef04c906ae0d591008fd704d432280008fcf154c4bb4321a9f60c823f2c30f0bc623d439f94788fc31af4080472584ee039a254c725095104f658d8100802b005409e426b802a09aa0eec01503b9041600a810481b3005406c40e3802a038a3efc0151921016600a80588fbb00545c641b9802a06e220bc015082d183e00a860e8aff00542bf4659802a19621cfc015073d0a5600a82948f9f00544f44111802a04423dcc015287504e600a81388f6f00549f243d9802a0f623dac01511b91ece00a935080ef005403b47a3802a25ea3cbc01510590ad600a82b48d470054351451f802a147a3c5c0152c4910e600a843884ab005412a4127802a049a12bc01504ad070600a81c0828b00540a24009802a00223c2c01519e1061e00a81868f0700544b6475f802a1d7a3bbc01520e51dce00a89128e7300547044727802a502238fc01513c91c3e00a89808e170054af546e9802a2402269c01509a51b7600a89f28d3700546f04699802a1ce2343c0151395198600a9616818b0054062465d802a3b7a32dc0151071195e00a92f0816f005405b4645802a4462143c015050d190600a92928c7f0054a304637802a519230ec0152645183600a8fba8c0300549dc45fd802a4d9214bc015052d120600a848083c700540f145f3802a267a2e5c015134d172600a88c48b87005446145af802a23522cec01511a515b600a89cc8ad300544e44531802a273a294c0151325149600a89b68a4700544df450b802a263a275c0151371137600a89c089b700544e944d5802a2762263c015132d130600a89c4895b00544e344a5802a275a251c0151379128600a899c892300544ee4479802a26aa23bc01513fd11ce00a89da88d700544cd4461802a26ea215c01513f1101600a89f6880700544ef43fb802a279a1fbc01513210f7600a89ac87af00544d243cf802a26821d7c01513290eb600a89a8875700544d84399802a26ba1c2c01513190e0e00a8a0286ef00544cc435b802a27821aac01514010d2e00a89ea869300544d14315802a278a17fc6b518490b9669f83ce853740746b242999f6e08646fc428f922a33ec1474293ab1645146b64289a75a2bfa092c1250ad509fe263845d085509ae128907884a7005414d42338726462c02940f98efa017468590f905021f72078d3a1170a2e246c28b8281571a241458685199a1ddc23c80f101564ef40528cbd01f208cc02e8037223e3084670894307e908ce00180aa81f302ac3428cbd2a6e33343bb93bd01e202941bb895f0e62519c2be80f9071219740df8f3481f31a1405587310afa1ddc4af80f1014a519c65e9537071e06bc79a40ab8d0a4ef43bb895f01f203c414581ef00260fec05581a881f31a1477f40f185161ddc34280f904664ef43988cbd01e215f4a9b8f35035e09aa119c28b2a6903e6145904d01f103de077805c81b70f5c7a08f3f07ba375203ac47501ee01d417e960501b628c450a8015133608cc1508ab48467036c00a80750d0a266c50a8a311576026c119830715161cc41a7843f1cb908ce17e82851819036e14580f680eb036c03a828b153501d606d8a9b04a608cc00a9605146201d428690690f0a) (q (ReplayFast.packedGroup 6 0x1e120c3c015030d1a1600a8f568cff005487f4519802a1462334c0151881199e00a8af28cc300548604649802a199a323c015172d18b600a89368c370054b0d45f5802a57ca2f7c01512dd17a600a8d5a8b9f00543a445cb802a17d228ac0150a2916c600a890e890300549d4447f802a537223ac01529a111c600a8c9688d300542404465802a1e2222fc0150b95114600a8b228893005454a4417802a2eea1fdc01514a90fe600a8c4887c3005456143c7802a2ba21c8c01516a90e0e00a8ae2866300541fd432b802a2cca192c01514d90bce00a8c1885a7005456b4291802a2a0a145c01514410a1600a8c58850300545e1426d802a0e0a132c0151805094e00a8ade84830054653423f802a32aa11dc015154d089600a8b58836700545754143802a318a0a0c0151959044e00a8c3281cf005407340ff802a06ca07dc01504a503e612480fe81b70054a6e86de819f00542e7408b8c0e022a055c933268d022e2d69075114101d649782f2803f0054ac0401d88a2275200ac4710d12007400a847523462f5403a801f002a0a2c4534075803a005423a892880bf13bc1e4401fa34601d4277801d08be36ec00f401d80061a2487791a3003a01d400f805f001e117c1e5859103e200748b6814b0bde1aec00a828b2701017e0f7801d08be005423a805f22da17bc28682511a7d017e00e807521de468c00fc01508ea033a00ec01d002a0c7c8d182810fd9007600a831f234643a492c8264802b00542248319003e00742c881f0803b007c00a8449063200742c981f0803b112400a8389062e0c643be86490cfe017c00e890d255e1d6200ec08b002a112400e8285062e007c22f807106320bf405584750c9249940f881ef2a6a579c2ca800f00262c140cc83cb0aa64dacae480db08fa558c23f408b80d6112202fc015050a112400f845f063202ac23a805f0d660f8409a80f90e1a08ec07d806b002a112418c83890efa0c5c386808b003a117c03886490d0a036c2328a052b1903ee57a810081f31924342855f21d207bc222801116c1017e00a828508920c5c1c4801f08be01c418c80ab08ea192434283c701f2017c874926503e207bc19585950c1a2d4408986612516111202fc475002a02ac2248319062e01c400e845f050a007c02f80f98c8228a40a082251bf1017e324868521d24e7200fc28b00290076021801588be468c00a84ef04ca17bc34491a309de007400f8e0d221d007e344877d2346005427782650dae03e427184750c9216c414086e6803b00543448ee4802b468c344806b00060c6c03a8e0d0cfe0074001831b00ea1df4366874d00d60bf48d1829508be11d432485ef22da4a0c00a8abf1efe017c0cc84170a6a007c8208df906b22a7a00fc45f0cfe1df4001801d063617bc36682950e9a45b49418015157e01ac7bf805f15a50076344801f0dae468c22f85ef0c921a1433480a9003a090c14080fb21de45bc03a8dc904da006c6cb860700f60a341928cd70fb221f43d388811f8e18b46d385a7218d03ee344801d05021df400f80030dcd036e32486851b9209b400d8d971b4e036c0a194e4803b02a4344801f0dae468c22f85ef003a138c23a86490d0a19a4874829104c208fc00185b105320b4c6e4826d1b2e2cfc07d423fa1d2468c22f801f0bde1a243239259003601d200fc01f00ea468c11f90ef0636099211fd1a3047d007e8d1801f047f000c7a3401fa3460074344867f0efa11d487782650db602a400f8241047e37e2120d40d0519007e34491a321de0074132877d0cfe02a436d801e847f4ec4771401fa1de468c13282fd09c611d4a44828d0d0e2c448458069246a0e4470f401d81521a2437580030efa1b94357801d2346117c9cb83c905fa57f4aaa8685167e090436184750c9219a411f86bd04860a0412893831f6e511c58c86fd1b2611a46f6801f013217a2120d1bb0d0a1a2429a817108be4e5c344801d079211d41fc401d80d6314200ac74b0662186c817906b003a09041408014852f0a5c55d46fd96521f8c59c46cdab8e0c8a2ccc5990b26328a295cb650a5502f605e80e48d7301a41d644a9895209ea33ed4b720d1192612d88e882ab10940aa464781522bba17ac2f5206517ae129937501cd156e2ad82430e15173e02180e68a5714ac7b945579daa1cda295c6551bd5115e286873883571d842f181ab0e7e1cf444e86cc83571d8433b888d1116227c44381aa888310443cd439fab324f5439f9424866702a453741b1973e45e209ec775275d04aea4b8acc823b01a42e540a9823a02a4323839f22e6010c129844101cd0476001812b078a192465e8d8907fa1d4409e812b078a04740d4914b2852115c28f8135141a37bc8998175000104f609583c52296192408e8fd12852115c3ae81a9015e147c09a411d825611c4129936902560f1465e86491b1214048a59143026a0bf43988535023a0002095c85322961bf437f8557025655542f5804304a63c241358480825704ac09e804304a61ae4073413d90a604f47e8875d052a1cc4095813523461dd44af8557277a120421b842f0a5606a40d883e30202173c0e28da11d1a085c74141b1a3461f74a5c867d1c1a298209ec29510a61cc48a591430afe0bf4095813523461dd42ab85350dfa1c0c65e831b01ce14140a5813d090210dc08e8333009a) (ReplayFast.packedGroup 6 0x2fca178ca5f015229bc0518c04857b29ac29b8543017a02cc5048b6b16d2148c07d41cf817a02cc53581cf0a6a14dc39b82bd05b628242918b6885b718843809369161d0af639b8a6b039e150c05e80b316262dac14bc58d25f5075e53584f314de150c0548a70839f14a419281d714d502f62948a6b0a8a02f434083248373073c0ba89f4817b290405e81b914be29ac0e783250a8a4344438881902de0a5c0bc918e852f297c8f88530837309f40598a28817b06e4199406580ca02f20dcc29714d6073c192854521a221ac44782bd1a0e2db40dc8a5e857b29ac279875b06490a5e53584f3064a02cc3ad852484ff1a9c18485e30da5091630186f50df2420a0d8c4f30df902ce05983248277116c37f40b38a5204ec05980a914d606c4537841d14c6116c3ee41b1816602a4762413b816602a47628529016602a453781b114d603d4406824b02764d746fc413b848602541258e33011604ec36b8ee6834712140d141b1836202ce0598a70836303d40d885350e6106c60598a6b0362469c122827f0152179455d427f848a29ac0d885f5234d091653581b122fe21ac44780b32b8a194412280a9204a29ba122c45b17e506c60598a6b0a6202a4537827f14d602cc29880a914de178ca4e40b38a521c44059862b14d606c452f835d251a232c39a41b181660a5c22d8a6b048a474429a832917fe06c2122ca6b06a2074c12287a50ca2298a122c5350a722ffc1948bcc81670a5c53580b30a6a10fc8e8835d06a2297c0ec824522e22972122c2432a6902ce059862b052e29ac12180f5057a0b6c97d91d106ba091452f8f3124762b2a16dca6b01ea29a473c42bd816611a4223862b14d6074c07a8095087610cc15e925117c50af6315876f03a61e948d38ff5253e332c7e9864d0176106c66040b388d20a5c535824301ea058460f8553083e47cc13280b3248634d453281d906864a32132c55302c209940cc429794d60a5c58982bd0a861c0a15ecb130c56074c3d291a70ca22c2c2f2845b16110a5e535920914e109fe279856c84cb14b44ac8444836329ac0d88bf30ff62fb20d8c65104ca224c0d892c317f90996535876f03a621b497d8578836303043288a6b0ede074c403889325864b3c33b893912762f44314862506da056437d91f7211a158c124868f0b7609940d885670b1e1b1425e82db0d5909e60048dea83bb022c6f541b984fa1302084c26101fd010602090da80af06fc02b82f880830c640d481b920f656f49ae84fd0db61b8c22e804102122ffc4b9807500d645b47068b51108d04265ff81348083117483d81bb03c21e1c13c829716a6274413f81dd0082042214bc1e128be11b421d83ef1fbd09e683d935d03c21e1c03a8135052e1f743ce85f904f2044214bc135052e1e7424b92f509290a5e14b9183070a01a450a41b980ea152c2ac869d0f0e06e415e845d0e821acc02193ec857b01d42a585590d3a13f498941b980ea152c2ac869d23460c6409a81a90afa10dc31a81b902020a0e04883c88373468c18c80430e9206e2103c365142906e63ee8a1506ca2aea092c55925b103be01f81328123010c92b408b8012468a03ac3cd040d00ae12182511eb23d8c785802b0115018e17e884e80a31f1c337834514b900ee2f18f8e806f0c2414883af047a290a004c009006e27bc204803b25560f1475a803501de00044088bbf1b9500ee01d8409001227bc955865500c6014467080350a56024410a917a80a3002401bc9ef006e07cc2c98ce105f62b5483e80fb01fe242c3c1805103b2524a01dc409001227bc95586eb006e0f140318b9b01fe03ec48890db0b2600ec6b281d90e8e0dd467092888077326420286fd169a1ecc1508ccb193e14d447e8c928013102401b803b037200246708075035252d40a24075806e0bec14184090076338412882f100ea0b6457b90c50012049403fc46f279101d656a82fb19c20bc401b803b037200248e5859500ea0af44a187550352051203acba114c900ee00481a90a2100261788655006e10241d2847d007601fc2ca8ad52b2a002201dc25105e2102432a847d0d2e00dc1e2803b19c20bec766807480771954031852b08fa26cc05295ed007640a2178cabf04b6195401b840919c2094414182fb15aa059c01a8d0120fa408c810800303da0bc419090db1066359441b81d90e8a137c9e483ef07361842190c0e70a32197c3a3867f2a8e155c96c83208f0b1b3451e8a39073f178c0e9839e8efb1c5c0184775816a03ea132c77504c91dde12180fa88571bf46408c9b2b5e10aa3bac531180256bc5f94761944a18ac145475d88f218ac22f474b957618ac37f4749886e0f2206ac0d501cd08be117865e8e830e5cabe95548e6f0984073472d8182482c8d54725924237e22f5c24301fd005600a85ea893b005424e411d802a0472385c0150e491c0e00a88268527005414946ff802a2ada0eec01503b909ae00a826a8b7b00542de4089802a0222336c0150cd91bf600a8ace8c1f00543074691802a1a4232cc0150cb1044600a81108dbf00543dc403b802a00ea366c015147517de00a85f6812f005404b43d9802a0f6235ec01524f11aee00a887a8d5f00543da4689802a1e5a15ac0150569198e00a866284ab005412a4257802a095a0e0c0150381051600a8144820700540814687802a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d408f418f86ee117c285862b0e35047e0c993532a0503b605e84c7008e0ddc38883cf01da1d7428580b5023e499c1a4411f8a7a070c45a40ed88ba1284023845f0ec611bc1e7837708be11ac27386510cea532c44481a10b45030e96784a0817b03ec9b78051808e0ddc5ce83d6808f0ddc1b5845f0ec60d741a3850b098e011c1eb87270a860144250857911721944471886505fa470438a90b30ac2175c36383ad00b2088c115923d07ed01660af820a80a3011c1eb854306ee0d1c263835d0a160d6401880e716de0ebc22d85fd060a33ea023c377068e131c1ae936f0a1500ce279804700a200cc241849900b202f4061839f05a5030e02880330906011c24c805910b102f642c83ce80b30b1c04f40338d8615c40288507008e046c23e84370065014605e84f30ae21b0c0618059070a0a2ca99886910ca227c4218051141e1afc0a58cbb20d20ec4286917928ea285a02cc6c30ae2011c08d8059018603b434f80cd036e06bc69a40ed814613cc3b586cf114a21b40ea85370ae5030e02c80c301da16d42aa92a681db0164061848309e603b40c7875b023e143c0ea418f814613cc11d8cfb0a6e0752076c523023e074c0768253089214dc9ff925f1179047e279876b098e0d240ac85370df64ce428b40ed814613cc3b581d32a5a54cc0bf85dd0bb221a4432886b10a2227c42e888f0d9e099439d873f0d4214dc28b85130cea12cc9ff81a50c0a23bc119929e8187016402380bd09e60b0c1c2828b2a660a5c434932b113e014450780c3212641c417e85e30da1030e2b880ad81ea333202cc047017a13cc161811f01da219c4358871110e223c40c8059144a0a2cb0488bf2656282413e88f914150166061819f28ce0b0c8498047023601642a9883e80b3073c361857109e6011c16180c3023e03b4434889f00a201640c7819f28ce424c38686bf10a2120c232908b0c9609a42598543015a06ca134c11b09e61dac134855327d6104422683e105360fc4804429b87464a3c20385e32b7d073e361857109e6011c061845b031d067e279811f01da21a444f80470236027c0e682c712d21b442f181b2831f046c286818f0aa6519c5ae418f89de149a08fc047023602f42798479070a047c43888192c120ddc6d484c7107e10fc7be411f88f2150c27988d881871b0c279876b0ae205dc02c83030186229443680ed08f2150c2b940ed89e6074ca9988f10365016627983af05222a1c14b854314ea477c08f404789e6073c15e80470e1e22f4434886510e2214444f8843103212d4028848300b203b423c960906ed03b62b886c301da582453a823b0d7e052c65d9069076214348bc9475153903b60d982f1150d02b614b8aaa80b31b0c02384f30ae2141c1618001026a0af438788bd10d2214425a84830ed612dc1d1839b1f5e03d4807818f1cea092c05e80ec808f0b0c36181cf000204d42b880f509e6011c22f847900b2141c1e7900f0c56142c2c683491a524efa02cc1cf008e11e415e82c30d86000409a84f30ed601641d78601059a1a9c06193a7098e226c0cf87f705be0a7418f829a80b3117c161813503b227442b8814b0ae636a4434886710d6131c4288887111e356425a88bf0906142c8348cbb04fa14341df8058808f13cc15e81d3117a21a444f805105f20a4442884b509060b0c361800113a204d42b882db008e41a465d82fb04fa02b2023c2f903a60af402382d285f741a435f814b19761434335947500b1047e51588f9023d0be615e82f903a622f4434886b111e227c3f240ed874603d48078bc1005e10bc7f980ed0f524c5217cc4f3057a074c45e886910a212d4241889f00a2219442186c3039e15c454382f115b6011e187804685e341a435f814b19761434a3a8b5a85b740240bb8506857b073c279854308f21d6c0d94297861a247a0e7c0bd09e6073c29b81d505161d6c1c241d583aa099629183490eb6094a0eac0a3246a0ddc11d8aa325fe4fa490d8865082246dc54e41cf8d860b0c27980bd0ed615cc435886910a212d4241889f00a2223c2b881cf01461b3c95d88b90e7e0754ae18a7483ab1b0c0bb88f505a5073e2418135141e05dc2838a1b1d7e12142a88a1c82ef41a4a0e8cba823f09f452140bd858605bc09a811f0001014618180c2806300c40bb8a9e806301440bb8a5f008200c405e8b4b0fba17d40bcd2571c4500c6028846f1452014403a8d2702f21d2c3ee803082f3014403a8d2714520c940bb8a5f008229bc2f084f50a2a403c59b901482ef02f429481d100a20c943b8845d064a14a45308fbd14c502f6237805080431a9c01040b3862e09e2028ca65016628a453580bd04ca297c02893f5117102f605e826514be01440e78a6b015205e42608531117248641a381770ad105e60e78a4100a229ac192826514be075486888711032236c8c780bd015224140bbc2fd290e08ac30c874d02ee005c058843d22862c1498d8f3b0b66172a05ec05114d60c941328a5f03aa43444388819017a0f748c788db28e602a40bc426584fa073c52041d7816a076436a4051817a29ac29a85430a6e0af402882db052e2c4a028c2bd03ae29ac29b8543039e02f419280f514be09941ee8b0116262c3ca4b891f0e0204f49ba805084cb29ac1928a5f123221c440c81d501ea0bc429892fb016a0994208841f037a) (ReplayFast.packedGroup 6 0x22c482940a3810200e40d986cd00a20a2c1b380210136011c22e854b07c203043e581510892475c2198e58810300e40d986cd00a20a2c01082a107050146023803903661b340288383010208ec1ae92188103014401c81b3010254fc01880a30dea094c2a98bfe81471bf401c81b30d9a0d8c1c187650042074c02391950e39020601c81b300a20e0c01081d3008e1bf436683c7006600c4040849d060e0a4418493a681031bf41e3802103a6520437a82530aa63eca028c0470ab203ec020846f0dfe468c3239257023a3872023c03903661bf429e82530a920a2c29a8bff01f500e637e8075070600e429a85450b6a0a2a01cc6cd004201d41c181d30dfa02a41e388bd10ce1efc01c851f051500e601080750706074c04d896b237e08ec3218448804300e41c280470692054c22f802106ee049c3b880510be6028c03a877f08f21bd49d980310102120c24283cf08ba1acc27e84d900061bb2040c0a300ea11e40108377007202040238349070a054c42f919881470f5c028802106ee00e41c2922701450146010805108f201d41eb85f3075a00841bb80811a0d01461d683770072011c1a4838502e647c2010c047069200e422f80510a1617cc05684790ec61bd401083d700820eb43f590db2aee09f417e83af07ee0dbc35385e30ca60ac2010c047069217cc05684790dea117c3b18039070a054c34c95cb27660f3c01880b3098e09f418383f7075e0dc432980bd075a13cc01040bd88be0fdc329808100720e140218781030e3c9423585e523cd02ce056847900720e1434c811e815b011c1a48039070a117c03a80a907ae1ba41d680331a8e13cc018886910d6227c447827f075e0c4c18380ed098e44b423588550942067c1e74081808e0d2401c83850a7615041eb807508f101462f9845f00a20f5c3b78039070a011c1a4930d10d6223c4328801170e11e429d815301520eb42798081098e1bec1a78d3d065a0924812408180a20f5c22f8039070a2e1c056847880a301d423c875d08be1d8c01c838506ce011c1a48541252e22bc4478041204a0eb2023c039070a117c023850b00a201d423c875d06ce117425086512586222c44387210be501460288039070a0f5c023850b08be2e1c23c404788be02f423c8763008e0fdc329850f00720e142e185c901660f5c061803101e60ddc093835f23e247e47f48817101e189c31188492166200422e84a1018e48f491f8223010234543cc84c70de6161c347879e81e7117c02083ad2aee2db407983ae818700e405e847901660f5c22f804707ee030c1bb812706161704237846a818700e41c2836508be01041d68b6d0bc60c3c44681ab113e14d436486d08167117c05e84790ec6011c1fb865300720e1434c929910d22194435889f2166223c061811f098e05ac386833d044605fc018813d0fca306c8508267075e085c1d6846b042a02ca0bfc047017a11e401c83850d32047c263870d02d60cf4111929910ca42cc4ba83af027b117c1fb865305a1047e94c88670f7e2194400854727764b848a982a70061030e01c8385244e0dda05ec07500a30f5c07a87010aa204f431085f306ee0eb401c838509e600cc9099159006218744ba84c6808f011c23c87010aa218841bb845f00ea03d409e83ad07ae014422d872309410146023847900ea0f5c07a870100720e142358551027a18841d6837709ee4dd42f9850d098e15141a28fa8808f01441eb846f08be01441eb845d0942194401c838508d6011c020837706be17946a7404780a20f5c22e84a100720e1422f83ad1246225440c91f1008d014601c8385244e011e13e8376807300e40548479008e02f402885f2808f030c2c68046818700e402380a908f202f41eb80f50a161d742f985430aa6404a023c039008e028e0548478808f0d2437a80bd07ae17cc0518727008e0c9c96d40a38692030c388875d0a161bd401c80a308be02f41eb876f0f0209f4419804311460fdc17e83af0ca607ec48383cf0d664b5a061c349017a0f5c29c86f50072028c22f876f0e324b2445888af033a21b441a888f0ae646642718483023e0f3c60e80c2823f02f41eb84e50be500e601c8031017a047c1eb40a3817a0f5c01c8031014611e414a811f875a00cc2f940a38146224c43680bd08be0f5c3b7811f0ae6150c2f9411f817a17f41eb40a38e2211ac22f80a30a161d7488e40a3814611ac05e83d701db117c13e8c1b07ed028e05e83d7007200c41bb8727014611e41ac85fd292d028e23580bd07ae117c051829502fe0eb205ec46f017a010403a80390be600c423c83ad031e117c23584f50bc258d428590db04fa0bf48fe83f6817b17cc03a8479007200c41bb8359031e02f4076811f069214f41c082fd0c6e2c5c3ef411f8a9e01d423c803901da2c5408f418f80ea11e437b84c70dea0d24611818e807300e407d819326d211e20c9c1930be600e40284193816a17cc01c837700ea2d5c9338479098e0d24076853d1106197462140398a3e11e422f953f075a1da40c9858d04fa0d241fb85f30dea14f42f1865303421564abb90db20f60ebc17e84e30071068622f83d709e6207a0cfc3bf15fd064e28f850b0eba11e4a9f83ad08be178c00190db07ae0eb422f85f309e6150ca4e418f817a17ca08fc3ad01da02f426386f700620b341d7818f0a5e)) (q (ReplayFast.packedGroup 6 0xe601e806d0486138c34c81a901fe021c04093df0a86219c44380390c5621bc90b84a524122c72040ca2501da0202044c1cb004100f61218039081200f4315809d080e028a01ec113019a11bc12180ff0812045404d8089006200f408e4089848603fc2048361010a00f40448e5a823b0214001808914cd045623b80a906a9044e361810588de02dc28340f788b62b12066c06d0812033486d8075144a1d8404e40cd80da287a05bc06d09c613fc27d80b7048600e450f8a2308b61a648968a16816f13ec27f84e30dd200840d4809b016e2b9412180390042116c3968ac0816f008404d824300720214040833f06c20304018959f08b602dc562830914f102062a2808080db01b400180c7818e02240458085019a37e414c8ed8819b0214533824b014501b606381d90ab6090c0f895350b2603cc5b1806c80df090c03780fe818f00f42f540c380420f6c560408780de02141218617220650ba040c2430072471c010407787fa111201ec243007a021404380770e9e10cc21f810500de11bc04090990116156c81d8ae11b79021e1f28b53007a0214121877703b207cc6b285930e8e4a2421f8194810310fc01e80850486031c03b808107ca090c08a4081848600f41f2843316a6021c0408743020a03da040c08107ca0214063806f08de141c04384cb278e2d4c19a8dfd0159021e01e8085018e021c04083e500de11bc283892d08660fc43998b530876138c84c80950ab6131406686fd01861d143a6862b0e5e10aa063c43300de02041f887330876156c1f28b5309c6426404a874f018e131437e80c30c5611bc81d842a81ef519c05640c7807a090c219810528ce0f945a980ac818701bc13c855b010a534a05bc021048600e4560839f158902061f280b680df090c07d80c300de1b0c92b85e7018e03dc0408fb70ab60f9472140f780de030c063844f0d86495c1218123048643a408e40c780de1b0c92b824321b603dc08940c380de1b0c92b80850486030c3a5807508d2185c06380f781021ce2063c6ff00de178c061874b00ea11a404286170d86495c040806f0d86495c7db824b00ea01bc361925729460f9473840c380de1b0c3bb92570dfe156c04285e301863e341c58389018e3edc55d807508d2199406b80f702a3000c01840f7810a156c0618f8d04860b0c3ac8f53209a0712061c08b1b81020603786c30a1a090c8d180fb04e609c4037824321b60e2c1c4800321d24134018875907c60b242f186fe80e32f1c234406f81ee01c4121808b00de030c00190e9209a03ec01881ef03e23f4457883e280df13bc04280f70eee1e0485481af00de20cc021824302a22d4c040869b12b60fd4056415180e2022c07b8777008604743c08041241d04f68a1861f1f2504762ad83a12896092c1ef8fcc815b2e840564115906603ea07bc24301ee03ea089c085018903de8d180f707160e2406180710ab6090c874904d0246000c0f881ef01fe4e740188591001e0f8c1e5845301ae1d6207bd0db0486115a079c0811ef9031e045809c8187090c05ec09101f501c655c80a9048603ec038824315761d2c07d809d011202f204ec55b010a090c04e80c2818b185c23440c3800600c41b193cc817b022c3a580a38ab602146e094d4810b028c12180fb04021b5c042806c816f090c045805c814703d404280c50486022c87480fb01fe1114044827501464134a53956900ba164405b820f0c661a5205bcfd12055028e12180ff04ee028c2cd859503e207cc001858b001e15bc3c580c3041d028e07a8085018a090c05190e9088a14d407d8089011602dc001805d1c7a02f4079811301ee3f4408a80c7144904560c88d65160a04543a28f34818f03d412180fb0112022c14c80c706a22c842288399199618ac61640f7848603ec044808b01ee0d9c14c40f7848603ec044808b01ee0d3c14c40f781ea090c07d80890116031c07b411381ea11140548551206255c40bb40f79862044c26a809b199503ce05b80bd01e60b0405240f38486004c00c915d03e502f6051808501ea090c00180fb018a43a42228d151efa392c2af40b78486028c04280f501fe09d413b80fb011203148748445006207c492c81ef0b22080c0088013017a235c1c583890952418c0e386310a42438caf3928a8147090c11c4085887e090c07f827701f602141c680810ea22d4c0528639066a076432d909907ca0784045805d09c6425c2c9825f21d2025439891b302d2168405180b701e6211c21540f3944a03b61a78a98816f3c0c14c835106ce2842042c24301fe09d407d8081212e16542c88751007a2d4c21f80ed010a02dcad280a5281e11ea076c24316a61d4407f827504ee425c2c886d70a9a353405240c588660312044c2430111031e14c82191c850316121901b086201b2061c2ad205502f60458e3d01670b2c14c40ad814a00c2041c41f08d102065a99095007a1d442c883070102031432b865b016e083c19e80830e9e09ec07f40818ea20294157812321b60c1c84a85950b2600f4040883f2a7e35943a180ff0bfe08d42db81490a0d028e33280d706710206040815f010a196a040c12300ba02040ec84188103048c07b405195c2157ca7d9008808f0c1c01840398d9a008437e80390366011c028828b01360d9c04080a304a61bd417081530476060402087c3078e) (q (ReplayFast.packedGroup 6 0x3043bb84eb016a028c076811d0b6205bc04d823b069600b418a871f0ae62194421885d01ba0e8c20183d108b6124420a886b111e021c67a8651130e176c13080e12332122c351918909fe070472040e18806053c0ac84db045622dc34b8abf1bdd03768f181a523d6116c24840c1955600b408e9335005a2a8c11d811d0b62026c08e877708b603740608a9c81bb54cc432885d1086074c0b7882d253e019c4798a9d037a485c6b19179082a032e0ef931481372a6c051816f005a04743bb809b0c361c7c8ff95330bca01a4434886b105a20c43d6888f01760fac05c832f2239026e54d816f005a04742d887770ae621a4435883110ae1eb4447809b050a316c18a895512ae179404381d300d23ef403280b923aa20b495b83eb0e7e193c05d802f1a7248cc3c987a12b5a0ef204dc11d0e1e04742d8857310d6223c3d68a9b02de1ddc04d80b9066213ac60d80b5095a02dc05183310bca047495b83b10d12366c737840d1ced02e603480e0813704742d8857310d61eb443488310eee026c198814300d21bd485180e507f202e40d280bf04b2105c208866508b20ec41f383b52591026e08e85b10ae621ac447886510ba1ddc2f2911d23aa194404d85af0b3a0d2c05080870f4220a43608cdb0baa122c201409b8bca475432686510ae621ac447867b10d220c4034882d07d6069405d82592466419c15140878bbe189c339402d805a021c04d80691535026e043802d016e11ca043c02d023a028c3bb80cb010e2aac04d84eb0756039c393937509b60cc42a980b508b6124432891d50432100c2a18da902a2393a04dc11d019616c405180e30135021e55580e7023a032c04392a10a8e1ddc22d816f0b622de40af929f034a4712043c16f010e039a065c0e708b6028c065944f04c200b4287811d0b621ddc2bd88651086021c06e8a13155608ec5178a9d23d6151c90b91790822411459e8d63101220ec544882b031a1c2479e92fc810f04743bb84eb010e0eaa065c02d0a1e04742d880a30eee05bc06587270b5e167419884eb06964dd426d836d0dee116c05084910f4215ec32892170f1a20a443291d50ac2189c3118b3d1086176c43996150895032e0b780270a1e16c411d809b03a61944226921707aa2cf2016c11d0196054c073811d0b62032c9ac81d3005a15ec43587ad01ca02e40ab8b2906562cac95b8665076204e20abc23b014611a4065811d0b62074c2bd886b0f5a154c8d180e702c203940d380b910d2215c33291f302da120c1d892b7098630ec2648e1a819700b408e85b106960eac073877709d60cc42ce811d01da028c07a937509b6032c1e880b50aa6116c39384910af6194490b886523aa161c31386230bb6055c20484ff00ee100c1ad85430d52366c119842d1bfd055e08e808b1c2a150c20140cb866211cc2f284730e4e055c1f4402d823a00b43bb84eb01ce021e1a580cb010d00b608e85b126b2028c143857b10d61eb407280bf005a050c6258bbd083e116c3998abb076217941f4402d823a00b40a9c5b102a5057e9ba8c1282a74d6404dc45b153900b60518287023a16c42bd886b0f5a039405f81a501c2019443387bf10d220c43bb8153005a026c2f283e7082e055e1d882b481372ddc5dc937501963042016c11d0a8e02640b78777072616ac04d85e512a62ddc5dc83a7187220740168d5326ea248204dc11d2406026a0a9c11d0a8e16c405182870af621ac3d680e5017e4d640a98469050e15ec43587ad01ca02e40b683b107d22a6a0a9c64b1afa0fe433284168273028c0b68468824702a4076411d81462a9208acdf9179e057c45b82e30c1d03b605180ed1549044e242853722fe21ac3d68065111e219442e876f2146496c10692cf00ce01f4122853f0a2e055c3c940ed8476028ca4d8aa9019b1d6c01040a3814611bc54d80b780d20dda051c0ed08de02dc06691a3022a08ec08985e501460e8c4418a9f0962388c2f78b3b000103b605b80cd024e11bc8d181150476044c051845d01da386c05b81270476044c03a84fd02460474010412388ba2a7208ecfbd05ba0ecc3b18c5481db0f4c255840305ba311a066c46f2346044c05b80a3019a0e8c558877f08ba15f41e49555072d033623791a30a9602dc05183a30bde033424a857d01d903362a580b7014611bc0668a9e822b11bc8d18e1e822711bc54d40cd89fa0e8c31a8ab10ef217bc89240b788de468c237866902f1028e23784ef016e03340518635153d03b62768a9e819b11bc066867101d9041607d932101cd03b605b8e04819b03340ed80a30b0203b403586ea81db02dc11d846f00ea38046ff85e501f6039c55d8b290a8230f49ba8724819b11bc11d80b7014657ec21b8e010bca2a6a05bc46f2345028e2378a9b0476179427180a307d620c4446845d207e194454e40a380ea2aaa04ec5f112f224fc908409b802a0bca043d37509b501b63b7857103760bf491a87731172138c40b853510921cc45708445083e55d42088713238641846409227168100e6121803901f500f61c58352807302dc01e85710a0e00e4054803d0ae202dc036808717d2157a043c0390352090c05b806d12e6021c18c813503ee01ac7ef4087807202dc4b980430f02256c2fc8781215206b40219143067606a41218abf21d23f7a01cc03901520412040c1390ea5) (ReplayFast.packedGroup 6 0x3a467a807b00fa3c3205bc407008902c623f82511e7609ea022c04501ce15f400d80b1128a19ac28284d10d1102c602280e701f6006c2be80b1014a02a42af846901ae107c21f82510c2e109c581803f0fe101162be80b1014a018c2828091008902c6031857d0162141404880450a1902c6031857d0a6a006c271850501620b5483840b1805a443c67d8ab480c7000c00dc0630afa006c1f88063026a006c28284d10cd61154234406381a6006ca9a806301ea02dc05a813480c7006c1f8801b016204d428484c909a24cdc22985832a6a349c069910d016a11149b7845d03ae053430a8bc900c60c7405c84cd0871034e679801a81970c8c17f831a818b590441995dc803700fc92180c5003604dc083857d2b91006e06290ef230e022c065801b026234ac0838e0d092659047e89642803743bc8c3808b01a6006cb20964311465772069d0ef230e2d4c0458031058a3234706923b2bb9032ea9a825d21de2d4c01f80c50196034c22e9243088a108c5d8850481a711a42c2894a819754d412e8731018a431c2ca803f2486029455d8f030fb60e2418f827d019650fc28440cb96a63e1469540c5807e04d406280e703b2116c06c40c5807e04dc083953504a210f455f81350062138c08d827d08de124c0168727246a03143ed80a9182e0dfc40987f5059d03169b48c171ec903061b28298817337ac61589fc816f0fc403840b189fa14045a9877f00ea1614058926708ba06d2058c72908ba42e2053d1a302f102961e89257234601a43238e22803f007c2f383d1014a01a60348020814b495c8d18099a946524200fc2b3003e039c07f80990bca0f4492b91a30d72524204cc0f5047e0a0413680bf00d2074c07287ad10d61aec2ba877b0a6a1cbc38082410a764da4112401f87a201bc04c823f0d9a09f4032801f246902661e8806f014e02c4052809904fa03149e781f90bca4f5443487d1004201a410e40998bca0f440378bab09ba1dbc8ea93d5013201a47de873d10d2219443583b1105a2e44418885d0f5a223c39982b5034a02ec1f580b9223a10445d285ad1122096429b8d3881630f4403780a701ea09bc23481c104fa2eac26e93d5013221941d880b0814f029c13e87cf15c902c642e8733056a2c9c34484110866093491d8afc814f2eac0e984dc814b179405380ed04fa2eac26e876f27aa01a47de886917221f4405240a78ee20e1c91a8597102611dc64487d100d2029610f86168147009c303822680bf03ec051809305fa029400f88a70cba3e5c2f280a700be41c483487e728cd017e8d192571a22017a053d1a324ae4f1c27480691c2d0296051809326661432051c09300ca0c2c01882fd025a04bc45380a30a1a14240ed88c70d7e4f1c0a58aff1036174c4a680d28147024c277809324ae01948d18f97003e19740e888a705fa0f241d88dbb08ba4f3ca5180988127019418580310eee512445380a5025a04bc0498183014e0624058892f01aa071a049c0b700ca0c2c01880a5025e1ddca2488a705fa024c811902101ce09740458abf03da09444ea82f7245a1a141018421112d024e05b8065061600c405287772892229c05182fd02ce039c097812d121619ac0a3892f045a024c55f81ed168622a421a9086816f01941858031014a229c0518507016e15f409780e703b63ba4204820307e24de2052c065061600c43bb9449014602949998506814b029405bc777016a5122052c065061600c40cc856b0146029421b942a81470bf43bb9449114e41c401184fb02ee519c55f87e6804741c415593c720d24a3cac383c301622afc0f582b70332008c4028f8281434244032409b8bfa15c407a8121234610e4a5180a926c2026c3be8df88137019445c918f05fa023caa5834727c62a3a032ca9f0136047401080a301da00b40918065047614dc8bf886510ba210c271920115560284509845b0f8a2a7424191790762560a04dc11d004200b40918065047614dc8bf886b111e1eb4432885d1086074c2d8877702de2aac05088f308b62a748bc820d1ac6496c851809b259d019611d811d0042048c01684e301da028c07a8777016e2aac060887f189a02d42a9842524020284032845b0a5e1eac54e89791086470c20893eb088a01ac87c40c1823a048c555802103a616c42a180c10af102de0918aab023a008405b80c190d61eb4032c02d023a019405040b7a2fe4a642a18b2c814352b454d4065823a008422d8a9d0ca22a7c2a195c5023a00840e981230b6215e4432884300ca028c016920109720f4422d8a9d2386496c6b19179167a176c42683ba805b048c0168aaa810f21ac3d68065111e219442e853f202e068c33d86f90c12177c2ed85e502261c1a016c02d010e2a8a04cc069256d021e04380991425026e20a80670195026654f811d0b62028c043944f005a2cbc2bb886510ba479420887c5004221ac3d688432362123411d88f3245202645508a9d148e1ccc1d883bf153602dc95b4099a4b64d646b19179082a02643c74087813605bc016811d0b62028c3bb823b018216bc2ce84eb06960c5438f857310d221944358851108621744478087016a037422d84910ca210542098675130e176c073826101c2038c20181390f9a46243d480a1038238fa09cc48b0965038e1fe843708021a1c7378e151fc2028401381de81c3)))) (q (q (ReplayFast.packedGroup 6 0x206406e95a300ca042c37e80330062044c22d83e08227467c9fb81f92b3e0a42085c02101721dac271857b10d61eb405f80e510d2227c16986a502160864365410b81724e3a083c1050d8615c42408107004200bc05f8baf020a02e497f8f8710ca21ac85987ad01ca084c8cf813b07c1041e01081050ed600bc05c82fd020e0f8408592ff26b221948598843233e4fdc906821705220ec499f928f05a5042e08281b0820f0414010802f017e2ebc09d41058bc600bc32980b923aa2344b2540e38626038a081c2a9123606dc19b40ef80b2058c07381eb0dbe02c2076c27d005d038e144959e81c34da407d40bb8d12387202ac0a903da436c419827d04a21e0485481ad041600bc0d48055014f0a2c50f8a25254a008202ac1a9005e022c05d805515ce0a642a480a7085e3d7a053c78101ea029a05dc021254606cc9018448814f256c09e407da63e1baa03bc83d0041019e1a3918e805f029c0548a5901ce029c0208a530f02038c526802f09c61394ab08a4e805f00bc0348a490042019c1fd80e7014e01045298a4d0a8645fc43587ad10ca217442180b901c2189c3b188e501fe02a412180f50176292c92d81bd1ac645e404a841100fa098c3d0881d262a22640b7811f037229141288d150abe01dc7d440bb805e01a405d402f87f6008407380a70082294c526854322fe21ac3d6886910a202e405480e306f6332c8518a4b01da00bc17e88331416047c522808b1bf205d425a848308b6292429985e50abe3872017c0e706f6029c0208a5301720fec0108a4d0a8645fc43587ad2146292c0768965034a332c04a88651002077418c8389062e00c4521829f148a00bc08d9171181503b6a5680bb88b62922017c0a703ba039c18c80ef062e290c0208a5301720fec010854322fe21ac3d690a31496259405d8ccb10d221443fc80e10c4e188c3b188e713ea12d4017848301da293c96a8487091207fa077c01b000103b61fd80a701c630748d18a490bca385a070c0e7014e010407f8a530172038450588332a7e163418b803101d629449608a4481c300841fd80e7014e010452980b90a8e469c8d485e50ca2038452440eb84b609440858f7c814f029c52b40e3814e033c52b40cdaa7e00c2053c0a7019a294c034846f1491038622d8a4a814f029c52980cd8d86302406683fa806f00dc22140a7814e0fea06ec6c3014a1bfa053c6c30bc611bc05340d98aa223f2040c06b01024a6c3a940d780d611f206ac0c301a7370c10c82131e0902e60e98020813f13c404d409d88b611149f88a78811f02fc84f8a8480af194c85988890f2a261c572404980920944a414049a30e04bc1e2802b0b9e0f445fd808b0b66198c45d909708ea0b5432c86850b8a171c04e90db03b24de403d8611005a3d5402b911529f601242768bc1295e3f3c013862700a6091c7974057a26a0f0402b921c80f73e1c9e488f7226a0f0402bc51b221100ae237804301ce00ac13a808f00f6078c1b480ee8057010c20395b7296a02dc5fd840b011e02a41e28057013e11bc01540b781ce03ec8af8104805703ec05b87131e0637ac830802a816f01948cd8e73244e456a04fc057080e023c2378043015203ec07395b7296a14d404f919b01ce03ec0548a3528a63d9204fc0651172486451a80c880af023c02180e701f601ec2f685f10d6a015c2de822f12f20ab409a408f811e01ec0218407296a02760739099230e30d40a2408f80f60fcc02180e701f602a42f685f1078a09d4309826f016a461c01f89b5160e101c237808f0d6a3934075842f2045023e5fd95530c661a540478f871e0605f2047c06501924184281407ba13201ec1e28bfb008602b407d806501ce07ac20395b707e611bc047942b159a027c222809d0a6a0ab4aa588b8813f0194054842f033201e2047d5832c1a2e640a48f9e80f7101c0568bfb0bae0fcc22d846f12c650ac047810280f32b3456992271431018e1af8549116501165438a81244e283a001c43f000500b61e383090521000e00d802d00f601140f6803f00c611bc00180b70e52414405c809f008a11bc03c8506818737ac77082171f1d02e6022803f000604cc083905108de03d40548cbd1e6900b6022846f000600e42718a09077200b42af80a908b6028e3668a39147a44b4519402d808a1544031846f000602dc01f8abf0e524144016809fa28607a2016c0ff01f611bc01c84e30a0e41c411b802c80f7011423780f50006094407d803f157e01ec2af95751dd604ca03dd04f16cd01e61f8905109fe413c07a8379127a1d343aa82a4805b09f43c2850a8007006c001807901ce011422d82610ab21c9c271802d0aa615740c2818b02de02dc01c882f0a6a070455f8337013e017c03d409f803603ec0f68abf038204b409780e7121613fc4ad91431a520514114848f0d62516c5a192750852169203dcdeb19f62b9c3b38387101e00841c18a9315822b7440080c3068e232c05191f680f315640c2818b003604bc096816f016e011401c83d1105e54fc2838063157e41c403d80ff046e07cc874890b0b22169c35b854d00f2299c67a80e880f705bc00d953f0a0e2afc838818b21521d1c3a1818504fa09440f684a70a0e02dc0228d0f01ea00e41e8882f00360b0c53383fd085e2cfc30f85a50d1a01ec14c8db31b82181c2dc809e80f7) (ReplayFast.packedGroup 6 0xb0c01f801b00220f941c492b9160a4abc7be838b00f2424c2c4870505ce165445181f104fa0954a3a945f0a0d02060028151058600fc00d801107ca06440b08199255e0e2c1c487c101be15f44518507010209dc31e82d707d90206a1f845b022100fe1f28011000a0544161838900d600f4207894f0102021201ec03f2a6a04dc3c8827d007902161c482c31efa4ae403c82b90cfa50ac0d4408180d60e2c1c482c30f82459c85f85d317ae11ec17482eb038e00fc40580d7035100460088775000900460a882c30022006c271800505fa01ac0e092af160a0664556806501ce0c6c29a8cfb08de1f6c3708acd010248b424c839c8103039c035870b01be080c25f8917015d00460028775000a054416180110fb6020401f80ca81034abc24f8144802301ac22d815105860014237840f21764b7c032944505fa066429a892516ba22e409f8acc800b01ac04081510586001400d801100f2021418b81a903360e72042c151002202041618005003601e401c84e3063e0224283808501fe09447bf81768113054400880810586001400d807900d613ec24c839d035102161618389063e09f4504808d0112185c051408182a20b0c002801b09c60bf4032846f0fb602a491a808116220132040c1970c8a1af448f932a80e70b0c039403da5361eda002c03d071200140a882c30101003e0a08365072100160358151007a00440028317058621d403c400582a20044002803d00d60b0c1c5838900f2003c07f8251010a02dc9de8ccd0eb24a6c12a40b7816e3454af2411395ce0d9450f40b78586044c2318254810b00446fc81291f6d003e0a882c3007a0e2418f806b081e004413e81f103de02342c8800f0c2e0b9203cc2c9039a04a46fc403d8022039c07d806b04d607042078079219200fc2c887db093e00f481a407980ca001429a82fd117200440a882c30fb60c6c35a80a90586127caaa93ed016e065c0ad400582a20b0c002838900f20206a9a827d010101e6002806b10f10016008815105860014191831b0d6a4ac201ec7f30b9900163bb80fb00ca00441e8815105860bf419180a90ea201ac135840f076200141ac83570bd218fc2678b44800b3edc02693cd1be6396c77185a9000900460a882c300f2047c00d857f02460e2c01e82c90f820c5c2be8085024233344af86d90b2207d400880130fae116c3af41218586048c3e082e9062e02142cc82eb071604842af851d1e69048622d8648810b021413e81210d99048e2bf82c30e16039c18d827508de09bc1748203038e1f6c054866d0abe1484254411f82a20b0c09a808502a201ac06f840f20664eb408f831704fa1b3416481218bc628f208fc06b081e4eb4130916722a2037c36b815105861d4403c853505fa019445c87db01520b249f694c91bf2013401494991f7224945ae83b7103a39749e28f1a80f3047c0a882c30f820c5c17482eb0dae01ac03c801b010a1cc4349827d08de3cd434b8113108e06a208fc0df0dae01ac0a882c300f2006c271806508de047c05492d3108e04aa08fc46f058601ac00d84e305fa0b0c39882c925a6211c8fd85e30df9044e7b88033164900f6118827504ee00f203cc08502a20b0c3a8806b081e40cc9d6807920f60c5c13e95350b7d01e63ed8d2100ca01ac23780a9074a01e2083c3830bc62b92038c3d100e20f2207bd16705e9039645c8acc81c71e043734097812e0e1a06ec6791bf10236138808c817f039c0ec883321b603fc00185072186058407140b58b9e00ac2f7409d9536486455a409588920d1c0d9402d85fa12bc016827d005e00dc572823d0759020e073802f00aa194c3b780330ae203d405c80212a4e02fc914917f0a6a020c44988890f5e212485995cf01ca22b484f8095042e01ac05a8317013902d6222844101b9020e0198055005e008404180e706f62a7c95292a315da147c511408381ce0154010802f0ede42842eb80b9245245fc29a857101ea54cc2718171016a1fa43d795cf017e039404a884900d6111420891c301ee020c4f840f7804200bc05c876f245245fc29a857101ea54cc271817108b62b1c95281a8813b027453b40b580aa0084017876f21424bbc05c922922fe14d405f952701ce194c019857101ea22b484f821701ca03fc3d58843016a022c0358df90e2e111420891c301ba02a418b8a8681bb03dc55c40b58066039c06e8055004200bc05c876f245245fc29a953309c615c407a80b5150a041c1268d6929f502d60548317150e4a6405a8a0e820f02d493d40dd86320c4c542405581ce03740178055020e0c640898030820f041c06e93da80ab041c06e85710a0e03fc419811f03ba01a437f802b00aa1a4208fc10726ba010c14c80ff106602a40d9828b06ca047602a8030820f00cc07383c7023a0bf4083803106020a44aa2802b0121041e17e810701fd047601983c701ce03742b8811d00620c642388f86823b039c01983c7015206cc3c080dd005e044c0ee883300d20a2c37f83650056551487c94471db1044e05481b305a615c418b82912bf21ff4436847101724f7c37e410b8062041e021805481bb041c06e86fe820f00bc01080bf00660f1c05c806901ca1eb443580e706f602a40d994ad257d037601983c70d6613fc073878100861b92019c02f01721dac082810709c615ec43288712166)) (q (ReplayFast.packedGroup 6 0x2a7a00cc01501da4f4400290db06f6097412880f3017e0064207850700a257fc06c81f90062194c0108a9f115a015c05392a3020d01469e8805f16ea26cc02d930480330ff412e8015000a436c076825101e602240418019017e4f4421b80f1112e1cc424c816500a1006605f93d100be2dd44d9801900b6166c2e884e10582141c666853300a100de3b18055042a084c01b8057011d002e1e88279000203a40058ed880ab194c1b892c7115a1c543558564806301541c1401d81da0052002c25d0009005600e825d00220054018801b0dd500c6128801d04ba00440388059003a097412d8251002a00c4038806b0a02138c0cc853501520044032873700660372038c01504a20074054809309c614040388d150abe2b8409882cb1f6501c607b812f015e525c096401584a2096c045801d04ba02a4008808300ca1cdc00a808d0dd6450c271800308de02644a8939507fa01c4064829880e30f4413c8079246a00a200ac73700ca0974008801d04a2096c04580a9002a01640cc853500e201ac27184ff08de037414c875701e6126487d40dd87a209e403c8cfb0051005639b806501060974008801d04a2096c04580a907a200c404984ff08de037408180a9002a2b842af8065024a3f7c53d80e481bb0374389829900f1024e00e825d00d70044375403184ba004400e83fd0dd5008e128808b053201aa00ec0230126094412d825d0022007413c802326d20f44237872708b6004403287371fd618b403c881506b2223c56381b323562bb2011c25d003a00cc09380650062138c23780228063097400e806500220f44128825b011637ac7f5873700f20d5c093808b081e0ec422d846f0c5a205c4248021051645e450b401d803a00c201ec2c3007902fe13080e2817700c413080be80ab098402a402f817600ba01bc261006d03be0778030816302c4017401b8586006a081c1030061031616180c4820b09840824137845e00ba09ac2c30d05033e13080ce82670b0c49a413185860a3a097c2c302b504b61618196802f005c017412b85860ffa094c26107b1049643b80308247079401841218586095a08fcbf5005d046e16187588233058c018411580623eb40174111805e134c018410f805e30d4018410185863dfa07fc02f05863dda07bc2c3051903ce16c803081e30984aac40eb85865902073c65f005d0386485802e81a3567c01840cba45a00ba061d375005d02de130860c815f0b0c99540ab928200c204ec261058645ba04cc8ab005d025e86f802e811b0b54018408983da00c2042c0d1005d020e0f58030810304bc018405f84c2082201fc22b005d0076045806504a2007402f803e803b0074237872709c60194011c0230c5900a68d08ae6804748d457287b10705007600880e704a2096c0f681eb0052017c011808100be3e1c6f5816f0586000400e80e9097618ba00ec25b160a30d40f581ed22ce45f400e894d28020812011c0110052017c7c3825b010604b40fe80230186167cb1f849b26d6408c0aa4083805201c612d8ba2805309440328029007f0dcc4538311007e0a62014c1eb03da096c008825100e200a4040c2d501860076207916722fa007407b40799c92009c040402980e200446f581eb03da096c073825104c201941e8800100520204041861700f2299a041c40f0022039c128827704ea459c8be85d308ce1c4c03a894703c602aca08810f01ed02067248f0b1f6e3d8c7ac937b0b521f52038c01100e2035203cc00102ea0084511828b2a16285a038c1f90022049c03284371e061cc404b88130fa2086c0388dcb15d901c633085e3219d01ae0088deb000200a412d82431c923c2c7b184370c0e05ec113403f868a433ca718a9680670c2c0324011800a113c01f803300220e240a882c307ca01a46fc806b03e254d42ca80f325720afc0e6406b802200cc05280691bf20c5c03583e5007e0e2c1c4800502a20b0c13e80eb062e0b0c038801b05760732038c31700820b0c03882830dca11a415d845509ae19ac1f1403f806600fc05480a4807f00cc008800502a20b0c17e806f014a010418b80691bf2003c2f28e2104420f943e087d11b3a36fc446803f2a6a2efc6d7403f84fa00bc0fd8c1b1501003e00786cd04fa0152019c00500de00cc01f807501524da43208667013100fe019800500de00440a882c3157600fca9a864101e637e41a68b72807f0014008827d007e00440a8800500660e2c03c850d0dfe528c8a6900c80f30b0c092801b266500ce002806f00220e2c17e807900ea02a40198a090cce257c078403380f202a403a80050a1a05441618135002209f40a882c3071601e4054831f00d60014054807505861cac66687c9257a04645ae909318ea00cc6384079800a054455d820702a20b0c0028100807f01040418ab4802300140a882c3002200fc00d807907ca01ac0cc80fb07c6037c2be826b08d101e60a882c3007e006c2718011000a0bf41f2819900ca14d467d8ab50586006c3de403f802200140a882c305fa00fc1f2806b0fb6019407380fb063603840348d3100e211a429a88b9022900fe008800502a20bf437f87db052a2aec1f2806506b2354440987f51a620b3c08d81990a6a0272008c1510fb602a4032801100d237e41ab8359144900463ed80a9000a054416187e0800b022c040800502a2) (q (ReplayFast.packedGroup 6 0x22c016400189c6002c00080a9003e001405c80028003002c2718001003e004c003803d002a02e4896845b001d004e00f84e303a60014001c45b00890006010808b0016000401384e3019a00d401f803d2a66219440088690ff21dbc00b8019001a151c01784ff0352000c043845b004a19442268d6326b218ec822821725aa48940118047002500be01e802b000a179495b83b1005d000600081088093000405e40458002028a020c0010f0900fe00083b8807b000436640378002048201ac001141100ce00093fa80630004425402d80020172015c0010c8100a60008c84804f000407d4025800228ca011c001145500760008b888033000446f40178002238200ac00109b9004e0008a2c801f0004251400d800228fa005c0011471001e0008460800b00045184003946e00060458005000e37ac128825b04ba000c034800d0152002c55d8001106604ca000cfeb011637ac032873706d60d647248f631e1601e47ac85d7119e03e4000400d811637ac03486ff24ae2ae42f18fb71f1a3944788800d0252041455a400d811637ac013937b0fb21e9c41280531ede10dc6728f888017020c044808b000a001c6f5806904a2096c12e80030152004c55d80650e6e002c030811f001a39247b18f0b1eb6009c0f3937b072a012c3ec8211104a03f402980e11eb202c403e8022801b01a41af8347142a0034545400b80261cdc0328003011600140038deb00d202a455d808304a2096c12e8ab5001611fc79d80b11e061464087853502321f8a005c003011600140038deb00d2004c0328ab501522aec37f87630ee6205c436873704a2096c12e9299142a03bc277931900f1001e04580050006001c0058c2701d603140548091142a030455d400b8006001c0058abb00ea02a47cb800f01d9002e041800704a2022c00280030016436c09480651f2e443c35a81031516005c1a380ab05320214058400b800e0944001800b01da004c007cab50dfe041455c400b80ca3e5c235910f156a040c5458f2d00ce150c04d40078116001412180a500d202a46fc8007006620cc02080ed001e008408980770ede549a003c08b00d237e405280a904a2096c00280030026019439b80070016043c00680b116920322005c0a500261cdc0458069001637e2009c0050215001e04580691bf20294054825104b6001400180650e6e0c1400380ef021e032400981f90052027c48c88690fa208742f28094802702241288005026e0442006c1db2bce2afc8b8400b80ca0df418280a90e2600fc061810314fe39cc8ad806314f5001e0548713008a00fc0814005800606ec0088bfb009e024492b87370a224aa412d815101b6003412880b101524c942e38097037e4abca94942b00e610e46fc4003801600144678002800b0054002800721b6002c001802b0bae090c07680310cc602344608021002600b4109865300ae22b200ac007001603b41288005000e000c0158663011a230486d80310ca60dc445d84750106022412d85fb016a175c12e84070092006400a838f0ef61cc40e481af0bee182c29a91c10de22b94607815c8033101c2e385c5005601ec781401588f22b9c05c810524f61a2a005c007000a000c128800a802700c401080572b36110c047400b8056198c0568bfb080e2bdc9714007800e000c4678003000e001401580ad0b66198c05a906d08ea004c0a290cd037e0a4a003c003000a00ac003800b0112020c12885fb08ea22ec39b8111028a14642e388a7037e04345b8807e8017000c002802b0cc5001e001800500562fec2eb80ad04a2022404186630bf61cdc1358111022a229c98894bd0d5d001600280030086000c2038003000a05448368663071611d42d992a90bf60e24076846f08b602dc08d8b5d25a21db2002c0032552000c17e8bfb0bae0f44002825b02a216cc3ed92af160a4c9437185ed04a21cdc003826b0196039ca16942b0d5d001e0a887db0dc61b0c8368025000e0bf45fd85d703f2037c10d8b5d124a1f4c2d6813f0752205441180a110b613e2002c00305fa175c03281510fb61b8c12d906d000e094401280cf000a037c07f826b01ae1aba002c6e30d862fec1e88b5d124a4e4c2d6813f07520d0437e8823026a216c03684f88007022c00a801903b2002c001801b1fd600f2001c0150032076400580cd0102001486d80ed1aca1d1400e80030176141c12d90231dd220dc81083c30dde13843dd8b74803b005400c80cd000a002c86d80ed04a2022412d95bb04ba163406a808d010203c49e881fd2792538444b9009053200c44ea86dd006e3d5200cc00b006a002c5c0800501aa0014005801d01061ca48278b930246017a005c08b0032001400a800b1066436c07680ad00a24f4404e825b1fd6064420781612bfd006600a800b04b6020c4fd92af000a20cc86d80190dde015200cc005002a002c079825b032205840cc8d650e8a20cc86d80ed27a2519ca7087ef0a0d002e004800b00320146002825b14ce3fac128825d015a02cc0958279000203a4a5e8ed902ea3e446178f148033005400290db01da4f4400580ad017e09447f5809d081e0bb417781011e69002e04580150032001412d8a67023a094486d825d048603cc57b8051049e2cfc00580d100ab034c9e4400b8c22002a028c005002a006412880f315ee0dec1fe80d3022e) (ReplayFast.packedGroup 3 0xc00080050ab6002a002c027018e000e0018005037611bc0064005804e436c001c02101ea0004005800f0006001c2718004800f001c004400f800e03d4000800d0012495c01b400d80920042004c0a90019001e07a80010012001c001800b80520042003c4e3000e0012004c00701ea00f400080a524ae0074008830f0075001e01380f50002010c0088833006a0d940038003003600cc0264007804e000407a8043002220cc01a83650056468c6fc4005800200c4020400182a2009c86d800100de00e4001c009005900060008003185200b2001c001166e009c02180018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35227 : (runProg 6 (evenMask 217) (s35227,get4 s35227 0) p35227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h58 h76 h82 h84 h88 h94 h102 h104 h106 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7837,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z4900,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),Z5583,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2700,Z6845,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1212 88),(R (R Z4987 u12 12) u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 Z2081 104),(R Z5822 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2897 104),(R (R Z7036 u58 58) u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4108 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1396 20),Z5088,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2285,Z6288,Z2285,Z2285⟩,⟨(R u127 Z3153 127),(R (R Z7394 u58 58) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5375 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u104 Z2495 104),(R (R Z6706 u58 58) u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3297 127),(R (R Z7677 u58 58) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R Z4918 u12 12) u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u102 Z1900 102),Z5668,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2753,Z6881,Z2753,Z2753⟩⟩,⟨⟨(R Z271 u38 38),Z3861,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1242,(R (R Z5006 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2138,Z5856,Z2138,Z2138⟩,⟨(R u63 Z3019 63),(R Z7123 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4300,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5134,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2331,(R Z6406 u94 94),Z2331,Z2331⟩,⟨(R Z3202 u58 58),Z7450,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4745 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5407,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6735,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z7703 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),(R (R Z4952 u12 12) u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5714,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2793 102),Z6941,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3950,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R (R Z5032 u12 12) u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2210,Z6024,Z2210,Z2210⟩,⟨Z3068,Z7165,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R Z4444 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,(R Z5165 u106 106),Z1501,Z1501⟩,⟨Z2358,(R Z6498 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z7594,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4797,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,Z5486,Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6777,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z7739,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,⟨Z1129,(R (R Z4969 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5750,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2849 127),Z6996,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4059 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5050 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2241,(R (R Z6100 u58 58) u122 122),Z2241,Z2241⟩,⟨Z3116,(R (R Z7342 u58 58) u122 122),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),Z4580,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,Z5326,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6599 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7640 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4853,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1833,(R Z5544 u106 106),Z1833,Z1833⟩,⟨Z2664,Z6820,Z2664,Z2664⟩,⟨Z3536,Z7787,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7845 u58 58) u122 122),(R u1 Z9 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4905 u12 12) u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z1862 104),(R Z5610 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2717 49),Z6853,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1222 88),(R (R Z4991 u12 12) u76 76),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2087,Z5833,Z2087,Z2087⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7071 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z5105,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6298,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7422 u58 58) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨(R u88 Z1649 88),Z5380,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2510 49),(R (R Z6712 u58 58) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,Z7682,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R (R Z4938 u12 12) u76 76),Z1048,Z1048⟩,⟨(R u102 Z1907 102),(R Z5689 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2766,Z6889,Z2766,Z2766⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1262,(R (R Z5010 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨(R u63 Z3030 63),Z7128,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z484,Z4320,Z484,Z484⟩,⟨Z1454,Z5138,Z1454,Z1454⟩,⟨Z2341,Z6438,Z2341,Z2341⟩,⟨(R Z3224 u122 122),(R (R Z7478 u58 58) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4749 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1736,Z5412,Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z6739,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7723 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,(R (R Z4956 u12 12) u76 76),Z1086,Z1086⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨Z2801,(R Z6971 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1294,Z1294⟩,⟨Z2217,Z6042,Z2217,Z2217⟩,⟨Z3091,(R (R Z7171 u58 58) u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R Z5174 u106 106),Z1505,Z1505⟩,⟨Z2367,(R (R (R Z6529 u58 58) u94 94) u122 122),Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z7611 u58 58) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4814,Z758,Z758⟩,⟨Z1813,Z5522,Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6783,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R (R Z7758 u58 58) u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3760,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1153 u24 24),(R (R Z4974 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2064 104),Z5764,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,(R (R Z7008 u58 58) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4064 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1375,(R (R Z5054 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2245,(R Z6125 u94 94),Z2245,Z2245⟩,⟨(R Z3120 u122 122),(R Z7349 u94 94),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1526,Z5335,Z1526,Z1526⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6628 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7646,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4857,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u40 40),Z5550,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2668,Z6827,Z2668,Z2668⟩,⟨Z3542,Z7791,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z7850 u58 58) u122 122),(R u65 Z20 65)⟩,⟨(R Z969 u81 81),(R (R Z4909 u12 12) u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6871,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4996 u12 12) u76 76),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2107,(R Z5843 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z7107 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1412 20),Z5111,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨Z3177,Z7431,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4736 u12 12) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z6719,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7687 u58 58) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,(R (R Z4942 u12 12) u76 76),Z1057,Z1057⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5704,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2778 u38 38),Z6917,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1268,(R (R Z5015 u12 12) u76 76),Z1268,Z1268⟩,⟨Z2154,Z5872,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7136 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4348,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1491,Z5144,Z1491,Z1491⟩,⟨Z2345,(R (R Z6448 u58 58) u122 122),Z2345,Z2345⟩,⟨(R (R Z3228 u94 94) u122 122),Z7484,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4757,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R (R Z6747 u58 58) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R Z7727 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z4961 u12 12) u76 76),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 Z2004 104),(R Z5736 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),Z6979,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4000,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z1316 82),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨(R Z3095 u58 58),Z7304,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5183,Z1509,Z1509⟩,⟨(R u102 Z2382 102),Z6558,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),(R (R Z7629 u58 58) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4834,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u113 Z2635 113),Z6791,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z7763,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3764,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z4978 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5770 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2881 u24 24),Z7028,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4076 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1387,Z5076,Z1387,Z1387⟩,⟨Z2253,Z6132,Z2253,Z2253⟩,⟨Z3124,(R (R Z7361 u58 58) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z676,(R Z4656 u106 106),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5352,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R (R Z6687 u58 58) u122 122),Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7650,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z4879,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R u104 Z1849 104),Z5563,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2687,(R Z6834 u94 94),Z2687,Z2687⟩,⟨Z3561,(R (R Z7796 u58 58) u122 122),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1893 u38 38),Z5660,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6876,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3855,Z258,Z258⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5001 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5848 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z7117 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4256,Z455,Z455⟩,⟨Z1433,Z5127,Z1433,Z1433⟩,⟨Z2319,Z6342,Z2319,Z2319⟩,⟨(R Z3198 u58 58),(R Z7441 u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4740 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5400 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6726,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7695 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u81 81),(R (R Z4948 u12 12) u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5710 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2787 102),Z6929,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R Z1282 u81 81),(R (R Z5019 u12 12) u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R Z7151 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4417,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1495 u94 94),Z5153,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2351,Z6488,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R Z7488 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4788,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5454,Z1788,Z1788⟩,⟨Z2594,Z6770,Z2594,Z2594⟩,⟨Z3418,(R (R (R Z7732 u58 58) u94 94) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R (R Z4965 u12 12) u76 76),Z1112,Z1112⟩,⟨Z2029,Z5744,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z6988 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,(R Z4024 u106 106),Z349,Z349⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5045 u12 12) u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨Z3106,(R Z7332 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4560,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5190,Z1513,Z1513⟩,⟨(R u102 Z2389 102),(R (R Z6568 u58 58) u122 122),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3259 127),(R Z7633 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4848,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,Z5538,Z1826,Z1826⟩,⟨Z2652,Z6815,Z2652,Z2652⟩,⟨Z3524,(R (R Z7767 u58 58) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R u88 Z1165 88),(R (R Z4983 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5783,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7032,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4092 u12 12) u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1392,Z5083,Z1392,Z1392⟩,⟨(R Z2268 u12 12),Z6162,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u63 Z3136 63),Z7389,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5365,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2478 u40 40),(R (R Z6699 u58 58) u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z7658,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z917,(R Z4888 u106 106),Z917,Z917⟩,⟨Z1853,(R Z5571 u106 106),Z1853,Z1853⟩,⟨(R Z2696 u84 84),(R (R (R Z6838 u58 58) u94 94) u122 122),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3575,(R (R Z7816 u58 58) u122 122),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R (R Z7839 u58 58) u122 122),(R u1 Z5 1)⟩,⟨Z960,Z4901,Z960,Z960⟩,⟨Z1858,Z5585,Z1858,Z1858⟩,⟨(R u49 Z2705 49),Z6846,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R (R Z4988 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u88 Z2898 88),Z7055,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4112 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z5095 u106 106),Z1398,Z1398⟩,⟨(R Z2289 u106 106),(R (R Z6290 u58 58) u122 122),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3154 127),Z7395,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4700,Z702,Z702⟩,⟨Z1629,Z5377,Z1629,Z1629⟩,⟨(R u104 Z2497 104),(R (R Z6707 u58 58) u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3298 127),Z7679,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3637,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,(R (R Z4919 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u102 Z1901 102),Z5669,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2755,(R (R Z6882 u58 58) u122 122),Z2755,Z2755⟩⟩,⟨⟨(R Z272 u38 38),Z3862,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1248,(R (R Z5007 u12 12) u76 76),Z1248,Z1248⟩,⟨Z2140,Z5859,Z2140,Z2140⟩,⟨(R u63 Z3023 63),(R Z7125 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4304,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5135,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨(R Z3203 u58 58),(R (R Z7452 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4746 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6736,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R (R Z7704 u58 58) u94 94) u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3680,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1076,(R (R Z4953 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u102 Z1967 102),Z5715,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2796 102),Z6943,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3973 u12 12) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1288,(R (R Z5033 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2211,(R (R Z6026 u58 58) u122 122),Z2211,Z2211⟩,⟨Z3071,(R (R Z7166 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,Z5168,Z1502,Z1502⟩,⟨Z2360,(R Z6504 u94 94),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R Z7596 u58 58) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4798,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,Z5506,Z1800,Z1800⟩,⟨(R u113 Z2621 113),(R (R Z6778 u58 58) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7740 u58 58) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1141,(R (R Z4971 u12 12) u76 76),Z1141,Z1141⟩,⟨(R u104 Z2061 104),Z5751,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2850 127),Z6998,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4060 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5051 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3117,(R Z7343 u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z656 79),(R Z4624 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,Z5328,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6600 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7641 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4854,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u20 Z2665 20),Z6821,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3538,Z7788,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3604,Z7846,(R u1 Z12 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4906 u12 12) u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z1863 104),Z5613,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2719 49),Z6854,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1223 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2089,Z5834,Z2089,Z2089⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7081 u58 58) u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),Z5107,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2293 u76 76),Z6302,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3165 127),(R Z7423 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,Z4724,Z710,Z710⟩,⟨(R u88 Z1650 88),Z5381,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2511 49),Z6713,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7684 u58 58) u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R Z4939 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1923,(R Z5692 u106 106),Z1923,Z1923⟩,⟨Z2768,(R Z6890 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨Z1264,(R (R Z5011 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2147,Z5869,Z2147,Z2147⟩,⟨(R u63 Z3037 63),Z7133,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4332,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1470,Z5140,Z1470,Z1470⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,⟨(R (R Z3225 u94 94) u122 122),Z7480,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4750 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),Z5413,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6743,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7724 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R (R Z4958 u12 12) u76 76),Z1096,Z1096⟩,⟨(R Z1998 u40 40),Z5731,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,Z6972,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3988,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1300,Z1300⟩,⟨Z2218,Z6044,Z2218,Z2218⟩,⟨(R Z3092 u58 58),(R (R Z7172 u58 58) u122 122),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),Z4476,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z5175 u106 106),Z1506,Z1506⟩,⟨(R u102 Z2376 102),(R (R (R Z6531 u58 58) u94 94) u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),Z7618,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4815,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R Z5525 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6784,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7760,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1154 u24 24),(R (R Z4975 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2065 104),Z5767,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2860,(R (R Z7015 u58 58) u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4068 u12 12) u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1376,(R (R Z5055 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2247,(R Z6126 u94 94),Z2247,Z2247⟩,⟨(R Z3121 u122 122),(R Z7350 u94 94),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5339,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6672 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7647,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u82 Z907 82),Z4858,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1844 u40 40),(R Z5559 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2678,(R (R Z6828 u58 58) u122 122),Z2678,Z2678⟩,⟨Z3543,(R (R Z7793 u58 58) u122 122),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7851 u58 58) u122 122),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),(R (R Z4910 u12 12) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R (R Z6873 u58 58) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z4998 u12 12) u76 76),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2121,(R Z5845 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z7114,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4176,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z5114,Z1421,Z1421⟩,⟨Z2316,Z6318,Z2316,Z2316⟩,⟨Z3185,Z7432,Z3185,Z3185⟩⟩,⟨⟨Z719,(R (R Z4737 u12 12) u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5396,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6720 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R Z7688 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R (R Z4944 u12 12) u76 76),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5706,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2779 u38 38),Z6920,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1273,(R (R Z5016 u12 12) u76 76),Z1273,Z1273⟩,⟨(R Z2157 u58 58),Z5954,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3050 127),Z7141,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4356,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1492,Z5145,Z1492,Z1492⟩,⟨Z2347,(R Z6450 u94 94),Z2347,Z2347⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7485 u58 58) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4761 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,Z5423,Z1770,Z1770⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6764,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3412,(R (R (R Z7729 u58 58) u94 94) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1106 88),(R (R Z4962 u12 12) u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2009 104),(R Z5737 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),Z6980,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4005,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1317,Z1317⟩,⟨Z2229,(R Z6058 u94 94),Z2229,Z2229⟩,⟨Z3096,(R (R Z7306 u58 58) u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z4513,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨(R u102 Z2383 102),Z6564,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z7630,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4838,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨(R u113 Z2636 113),(R (R Z6792 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,Z7764,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3765,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z4979 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5771 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7029,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4077 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1388,Z5077,Z1388,Z1388⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨(R u63 Z3125 63),(R (R Z7369 u58 58) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z682,(R Z4660 u106 106),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5353,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),(R (R Z6688 u58 58) u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z7651 u58 58) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z4884 u106 106),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u104 Z1850 104),Z5565,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,(R Z6835 u94 94),Z2690,Z2690⟩,⟨Z3563,(R (R Z7811 u58 58) u122 122),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z4915 u12 12) u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R Z1894 u38 38),Z5662,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6877 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5002 u12 12) u76 76),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5849 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),(R Z7118 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4260,Z459,Z459⟩,⟨(R (R Z1441 u76 76) u84 84),Z5128,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2326,(R (R Z6346 u58 58) u122 122),Z2326,Z2326⟩,⟨(R Z3199 u58 58),(R (R (R Z7443 u58 58) u94 94) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4741 u12 12) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5401 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6727,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R (R (R Z7696 u58 58) u94 94) u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u81 81),(R (R Z4949 u12 12) u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5711,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2788,(R (R Z6931 u58 58) u122 122),Z2788,Z2788⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1283 u81 81),(R (R Z5020 u12 12) u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z7161,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4419,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5154,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2352,(R (R Z6491 u58 58) u122 122),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R (R Z7577 u58 58) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4789,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z5461,Z1789,Z1789⟩,⟨(R u49 Z2596 49),Z6774,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7736,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z4966 u12 12) u76 76),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5746,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6989 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,⟨Z1357,(R (R Z5046 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨Z3107,Z7333,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z645 79),Z4568,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,Z5191,Z1514,Z1514⟩,⟨Z2390,Z6590,Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7634 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4849,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1827,Z5539,Z1827,Z1827⟩,⟨(R u20 Z2654 20),(R (R Z6817 u58 58) u122 122),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3525,(R (R Z7768 u58 58) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z5784,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2886,(R (R Z7033 u58 58) u122 122),Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1393,Z5084,Z1393,Z1393⟩,⟨Z2273,Z6164,Z2273,Z2273⟩,⟨(R u63 Z3140 63),Z7390,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨Z1606,(R Z5366 u106 106),Z1606,Z1606⟩,⟨(R Z2479 u40 40),(R (R Z6700 u58 58) u122 122),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3294 127),(R (R Z7659 u58 58) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4894,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1854,Z5577,Z1854,Z1854⟩,⟨(R Z2697 u84 84),Z6839,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3577,(R (R Z7817 u58 58) u122 122),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R (R Z7841 u58 58) u122 122),(R u1 Z6 1)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨Z1860,Z5588,Z1860,Z1860⟩,⟨(R u49 Z2706 49),(R (R Z6847 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R Z4989 u12 12) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2084,Z5831,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7057 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4116 u12 12) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1399 20),Z5103,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6291 u58 58) u122 122),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7396 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4708,Z704,Z704⟩,⟨(R Z1630 u24 24),Z5378,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u104 Z2498 104),(R (R Z6708 u58 58) u122 122),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3299 127),Z7680,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z1025,(R (R Z4920 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u102 Z1905 102),Z5671,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2757,(R (R Z6883 u58 58) u122 122),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u38 38),Z3863,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1254,(R (R Z5008 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2141,Z5865,Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z7126 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4312,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2339,Z6414,Z2339,Z2339⟩,⟨Z3211,Z7458,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u38 38),Z5410,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6737 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3376,(R (R (R Z7711 u58 58) u94 94) u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z1084,(R (R Z4954 u12 12) u76 76),Z1084,Z1084⟩,⟨(R u102 Z1975 102),Z5716,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2797,(R (R Z6945 u58 58) u122 122),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3975 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1289,(R (R Z5034 u12 12) u76 76),Z1289,Z1289⟩,⟨Z2212,(R (R Z6027 u58 58) u122 122),Z2212,Z2212⟩,⟨Z3079,Z7167,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨Z2361,(R Z6522 u94 94),Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z7602,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4799,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5518,Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6781,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R Z7747 u58 58) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3758,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1150 u24 24),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2062 104),(R Z5761 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2852 127),(R (R Z7000 u58 58) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4061 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5052 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2243,Z6112,Z2243,Z2243⟩,⟨(R Z3118 u122 122),(R Z7344 u94 94),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6624,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R (R (R Z7642 u58 58) u94 94) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4855,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1838,Z5547,Z1838,Z1838⟩,⟨(R u20 Z2666 20),Z6824,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3539,Z7789,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R Z7847 u58 58) u122 122),(R u1 Z18 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1864,(R Z5636 u106 106),Z1864,Z1864⟩,⟨(R u113 Z2727 113),(R (R Z6855 u58 58) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1224 88),(R (R Z4994 u12 12) u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2090,(R Z5838 u106 106),Z2090,Z2090⟩,⟨Z2912,Z7104,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z5108 u106 106),Z1407,Z1407⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6306 u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),Z7426,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R (R Z4733 u12 12) u76 76),Z712,Z712⟩,⟨(R u88 Z1652 88),(R Z5390 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2522 49),Z6715,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,Z7685,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,(R (R Z4940 u12 12) u76 76),Z1052,Z1052⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5698,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2776 u38 38),Z6896,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1265,(R (R Z5013 u12 12) u76 76),Z1265,Z1265⟩,⟨Z2149,Z5870,Z2149,Z2149⟩,⟨Z3042,Z7134,Z3042,Z3042⟩⟩,⟨⟨Z491,Z4340,Z491,Z491⟩,⟨Z1471,(R Z5141 u106 106),Z1471,Z1471⟩,⟨Z2343,Z6444,Z2343,Z2343⟩,⟨(R (R Z3226 u94 94) u122 122),Z7481,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4754,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1750 102),Z5414,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2547 49),Z6744,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7725 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R Z4959 u12 12) u76 76) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5733 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),Z6977,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R (R Z5038 u12 12) u76 76) u106 106),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R Z3093 u58 58),Z7295,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),Z4484,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1507,(R Z5176 u106 106),Z1507,Z1507⟩,⟨Z2377,(R (R (R Z6532 u58 58) u94 94) u122 122),Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z7622 u58 58) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4819 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6788,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7761,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1155,(R (R Z4976 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u104 Z2066 104),(R Z5768 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,(R (R Z7026 u58 58) u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4072 u12 12) u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1381,(R (R Z5056 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2248,(R Z6127 u94 94),Z2248,Z2248⟩,⟨Z3122,(R Z7351 u94 94),Z3122,Z3122⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5342,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6685 u58 58) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7648,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u82 Z908 82),(R Z4861 u106 106),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u104 Z1845 104),Z5561,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,(R Z6829 u94 94),Z2681,Z2681⟩,⟨Z3553,Z7794,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R (R Z7852 u58 58) u122 122),(R u65 Z23 65)⟩,⟨(R u20 Z979 20),(R (R Z4911 u12 12) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1886,(R Z5656 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6874,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4999 u12 12) u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),Z7115,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4180,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R Z5120 u106 106),Z1424,Z1424⟩,⟨Z2317,Z6334,Z2317,Z2317⟩,⟨Z3186,(R (R Z7433 u58 58) u122 122),Z3186,Z3186⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4738 u12 12) u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6721,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z7692 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,(R (R (R Z4945 u12 12) u76 76) u106 106),Z1063,Z1063⟩,⟨(R u102 Z1955 102),Z5707,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,(R Z6921 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1274,(R (R Z5017 u12 12) u76 76),Z1274,Z1274⟩,⟨(R Z2159 u58 58),Z5960,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3051 127),Z7142,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4360,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1493,Z5147,Z1493,Z1493⟩,⟨Z2348,Z6482,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7486,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4767,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z5428,Z1786,Z1786⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6768 u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3415,(R Z7730 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1108 82),(R (R Z4963 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2010 104),Z5742,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),(R (R Z6981 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4007,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1322 82),(R (R Z5043 u12 12) u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2230,(R Z6060 u94 94),Z2230,Z2230⟩,⟨(R Z3097 u58 58),(R Z7321 u94 94),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z630 15),Z4533,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1511,Z5187,Z1511,Z1511⟩,⟨Z2384,(R (R Z6566 u58 58) u122 122),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R (R Z7631 u58 58) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4839,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,Z5534,Z1821,Z1821⟩,⟨Z2645,Z6808,Z2645,Z2645⟩,⟨Z3517,(R (R Z7765 u58 58) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3769,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z4980 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5772 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7030 u58 58) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4080 u12 12) u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1389,Z5078,Z1389,Z1389⟩,⟨Z2256,Z6140,Z2256,Z2256⟩,⟨(R u63 Z3127 63),(R (R Z7376 u58 58) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R Z4664 u106 106),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5362,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),Z6690,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3291 127),Z7655,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4885 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z1851 104),(R Z5567 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2694,(R Z6836 u94 94),Z2694,Z2694⟩,⟨Z3566,Z7813,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R Z4916 u12 12) u76 76),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨(R Z1896 u38 38),Z5664,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6878,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨Z1235,(R (R Z5004 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2135,(R Z5850 u106 106),Z2135,Z2135⟩,⟨(R Z2961 u122 122),(R Z7119 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z466,Z4276,Z466,Z466⟩,⟨(R Z1443 u76 76),Z5130,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2327,(R (R Z6348 u58 58) u122 122),Z2327,Z2327⟩,⟨(R Z3200 u58 58),Z7444,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4743 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5402 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6728,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z7697 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1072 u81 81),(R (R Z4950 u12 12) u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5712,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2790,Z6934,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1285 u81 81),(R (R (R Z5029 u12 12) u76 76) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z7162 u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R Z1497 u94 94),Z5155,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2354,(R (R Z6492 u58 58) u122 122),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R (R (R Z7587 u58 58) u94 94) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4791,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z6775,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7737,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z4967 u12 12) u76 76),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5747,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z6991 u58 58) u94 94) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,(R (R Z4052 u12 12) u76 76),Z354,Z354⟩,⟨Z1363,(R (R Z5047 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2238,(R (R Z6098 u58 58) u122 122),Z2238,Z2238⟩,⟨Z3114,Z7338,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),Z4572,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,Z5192,Z1515,Z1515⟩,⟨(R u102 Z2394 102),Z6594,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),(R Z7638 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4851,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,Z5541,Z1828,Z1828⟩,⟨Z2658,(R Z6818 u94 94),Z2658,Z2658⟩,⟨Z3528,Z7783,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1210 88),(R (R Z4985 u12 12) u76 76),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u104 Z2074 104),Z5785,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2892 88),Z7034,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z406,(R (R Z4100 u12 12) u76 76),Z406,Z406⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨Z2274,(R (R Z6166 u58 58) u122 122),Z2274,Z2274⟩,⟨(R u127 Z3151 127),(R (R Z7391 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨Z1618,Z5369,Z1618,Z1618⟩,⟨(R u104 Z2491 104),Z6702,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3295 127),Z7674,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u20 Z924 20),Z4897,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z1855 104),Z5580,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2698 u84 84),Z6843,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7842 u58 58) u122 122),(R u1 Z8 1)⟩,⟨Z963,Z4903,Z963,Z963⟩,⟨(R u104 Z1861 104),(R Z5601 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2707 49),Z6851,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2086,Z5832,Z2086,Z2086⟩,⟨(R u104 Z2902 104),(R (R Z7067 u58 58) u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4120 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5104,Z1401,Z1401⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6292 u58 58) u122 122),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z7397 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,Z4712,Z706,Z706⟩,⟨(R Z1631 u24 24),Z5379,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2503,(R (R Z6711 u58 58) u122 122),Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R (R Z7681 u58 58) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z4937 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u102 Z1906 102),(R Z5688 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,Z6886,Z2764,Z2764⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1260,(R (R Z5009 u12 12) u76 76),Z1260,Z1260⟩,⟨Z2143,Z5866,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R (R (R Z7127 u58 58) u94 94) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4316,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1452,Z5137,Z1452,Z1452⟩,⟨Z2340,Z6434,Z2340,Z2340⟩,⟨Z3217,(R (R Z7467 u58 58) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4748 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),Z5411,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2541,Z6738,Z2541,Z2541⟩,⟨Z3378,(R (R (R Z7722 u58 58) u94 94) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1085,(R (R Z4955 u12 12) u76 76),Z1085,Z1085⟩,⟨Z1977,(R Z5725 u106 106),Z1977,Z1977⟩,⟨(R u102 Z2799 102),(R (R Z6970 u58 58) u122 122),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3976 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5035 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨Z3080,(R (R Z7169 u58 58) u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R Z5173 u106 106),Z1504,Z1504⟩,⟨Z2364,(R Z6526 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R Z7604 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4802,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z5521,Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6782 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z7757,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3759,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1151 u24 24),(R (R Z4973 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2063 104),Z5763,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2855,Z7006,Z2855,Z2855⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4063 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R (R Z5053 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2244,Z6118,Z2244,Z2244⟩,⟨(R Z3119 u122 122),(R Z7348 u94 94),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,Z5330,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6627 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7643,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4856,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1840 u40 40),Z5548,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u20 Z2667 20),Z6826,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3540,(R (R Z7790 u58 58) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7848 u58 58) u122 122),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4908 u12 12) u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1868,Z5639,Z1868,Z1868⟩,⟨(R u113 Z2731 113),(R (R Z6862 u58 58) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2099,(R Z5842 u106 106),Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R (R Z7106 u58 58) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1409 20),Z5110,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨Z3175,Z7429,Z3175,Z3175⟩⟩,⟨⟨Z715,(R (R Z4735 u12 12) u76 76),Z715,Z715⟩,⟨(R Z1655 u94 94),Z5393,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2524 49),Z6716,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z7686 u58 58) u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z4941 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5701,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2777 u38 38),(R (R Z6900 u58 58) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3877,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1267,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1267,Z1267⟩,⟨Z2151,Z5871,Z2151,Z2151⟩,⟨(R u127 Z3045 127),Z7135,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z502,(R Z4344 u106 106),Z502,Z502⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨Z2344,(R (R Z6446 u58 58) u122 122),Z2344,Z2344⟩,⟨(R Z3227 u94 94),(R (R Z7482 u58 58) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4756,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),Z5415,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2568 113),Z6745,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R (R (R Z7726 u58 58) u94 94) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4960 u12 12) u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),(R Z5734 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6978,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3996,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R (R Z5039 u12 12) u76 76) u106 106),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R Z3094 u58 58),(R Z7296 u94 94),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨Z1508,(R Z5177 u106 106),Z1508,Z1508⟩,⟨Z2378,Z6534,Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R Z7626 u58 58) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4825,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5528,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3508,(R (R Z7762 u58 58) u122 122),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),(R (R Z4977 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5769 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2880 u40 40),Z7027,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4073 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,Z5074,Z1382,Z1382⟩,⟨Z2250,(R Z6128 u94 94),Z2250,Z2250⟩,⟨(R Z3123 u122 122),(R (R (R Z7352 u58 58) u94 94) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5351,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6686 u58 58) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7649,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z4864,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1847,Z5562,Z1847,Z1847⟩,⟨Z2684,(R Z6830 u94 94),Z2684,Z2684⟩,⟨Z3557,(R (R Z7795 u58 58) u122 122),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R Z4913 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1892 u38 38),Z5659,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6875,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨(R u88 Z1232 88),(R (R Z5000 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2131 u106 106),(R Z5847 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),Z7116,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,Z5126,Z1427,Z1427⟩,⟨Z2318,Z6338,Z2318,Z2318⟩,⟨Z3197,(R Z7439 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4739 u12 12) u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5399 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6722,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z7694 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3660,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1064,(R (R Z4946 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5709,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2782 102),Z6927,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z1277,(R (R Z5018 u12 12) u76 76),Z1277,Z1277⟩,⟨(R Z2162 u58 58),Z5970,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3056 127),(R (R Z7144 u58 58) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4384,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R Z5150 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2349,Z6486,Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R (R Z7487 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4785,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5444,Z1787,Z1787⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6769,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3417,(R (R (R Z7731 u58 58) u94 94) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1109 82),(R (R Z4964 u12 12) u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 Z2013 104),Z5743,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2834 127),(R Z6987 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4012,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1328 82),(R (R Z5044 u12 12) u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2235,Z6062,Z2235,Z2235⟩,⟨Z3105,(R (R Z7331 u58 58) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z631 15),Z4535,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1512,Z5189,Z1512,Z1512⟩,⟨(R u102 Z2388 102),(R (R Z6567 u58 58) u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3258 127),(R (R Z7632 u58 58) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4841,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z5535 u106 106),Z1822,Z1822⟩,⟨Z2647,Z6809,Z2647,Z2647⟩,⟨Z3521,Z7766,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3771,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5773 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7031,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4084 u12 12) u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1390,(R Z5081 u106 106),Z1390,Z1390⟩,⟨Z2259,Z6156,Z2259,Z2259⟩,⟨(R u63 Z3128 63),(R (R Z7387 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5363,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R (R Z6697 u58 58) u122 122),Z2477,Z2477⟩,⟨(R u127 Z3292 127),Z7657,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u82 (R Z915 u81 81) 82),(R Z4887 u106 106),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1852,(R Z5568 u106 106),Z1852,Z1852⟩,⟨(R Z2695 u84 84),(R Z6837 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R (R Z7814 u58 58) u122 122),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4917 u12 12) u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1899 102),(R Z5665 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2750,(R (R Z6880 u58 58) u122 122),Z2750,Z2750⟩⟩,⟨⟨(R Z270 u38 38),Z3860,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1236,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1236,Z1236⟩,⟨Z2137,(R Z5852 u106 106),Z2137,Z2137⟩,⟨Z3018,(R Z7120 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4284,Z478,Z478⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5131 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2328,Z6402,Z2328,Z2328⟩,⟨Z3201,Z7448,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5404,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6730 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R Z7702 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3668,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1074 u81 81),(R (R Z4951 u12 12) u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5713,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2791 102),Z6936,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3914,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u81 81),(R (R Z5030 u12 12) u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2205,Z6018,Z2205,Z2205⟩,⟨(R u127 Z3063 127),Z7163,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4440,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨Z2355,(R Z6496 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z7588,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4795,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨(R u49 Z2598 49),Z6776,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7738,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1121 82),(R (R Z4968 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5749,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2847 127),Z6992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,(R (R Z4057 u12 12) u76 76),Z364,Z364⟩,⟨Z1364,(R (R Z5048 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2240,(R (R Z6099 u58 58) u122 122),Z2240,Z2240⟩,⟨Z3115,Z7341,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4576,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z5317,Z1516,Z1516⟩,⟨(R Z2397 u106 106),Z6596,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3263 127),(R Z7639 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4852 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1832,Z5543,Z1832,Z1832⟩,⟨(R u20 Z2660 20),Z6819,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3534,Z7784,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1211 88),(R (R Z4986 u12 12) u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 Z2076 104),(R Z5819 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7035 u58 58) u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4104 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z5087,Z1395,Z1395⟩,⟨Z2276,(R (R Z6168 u58 58) u122 122),Z2276,Z2276⟩,⟨(R u127 Z3152 127),Z7392,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨(R Z1627 u24 24),Z5372,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2493,(R (R Z6705 u58 58) u122 122),Z2493,Z2493⟩,⟨(R u127 Z3296 127),Z7675,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u20 Z925 20),Z4899,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 Z1856 104),Z5581,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2699 u84 84),Z6844,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3579,(R (R Z7836 u58 58) u122 122),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35227 ok35227)
