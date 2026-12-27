import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30110 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 945846087204864036) (lf 90117)) (node (lf 103914386186389) (lf 7600761199080276983824) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 95665833639982) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 1044957722250641476) (lf 2007269) (lf 2007269))) (node (node (lf 22541666230281) (lf 3449251) (lf 1044938479991849020) (lf 22541666230281)) (node (lf 1351717) (lf 1080947480969183256) (lf 1351717) (lf 1351717)) (node (lf 7046995977) (lf 122608834625599) (lf 7046995977) (lf 7046995977)) (node (lf 16175194287) (lf 7305649318299359805448) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 878300893853155356) (lf 13892706439) (lf 13892706439)) (node (lf 11745452199) (lf 1080949679992602652) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 860285395295158292) (lf 7583965261) (lf 7583965261)) (node (lf 1693423836756623476) (lf 8560280116893024223240) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5838659603) (lf 95668451377198) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759956) (lf 1080983764853276712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191345281055680184474) (lf 860285396771553322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 8560090972305744085012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3391821) (lf 1098979475289178150) (lf 1335435)) (node (lf 8117414157133615939724) (lf 927820693310373904) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 9150503893848021368884) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 115461539381328) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 107212852977692) (lf 1099005864776204392) (lf 5033287691)) (node (lf 56628540153895) (lf 83571205734424) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456770) (lf 1004406080123928584) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 6567806576947399835656) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 107212853706780) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 100059182366760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 1044957719029415956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 8560036924712169029644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261025489527685140) (lf 981891933365026870) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 918833285130780716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 1004410480989077554) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 891794095449096212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 891813892698193962) (lf 10000343173)) (node (lf 1269911) (lf 963849490866372624) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 918836583665762362) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 1099005867393450088) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217707533) (lf 89619862355984) (lf 7748524331441874059332) (lf 42334217707533)) (node (lf 57727112241189) (lf 981870486713860124) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458444) (lf 860268902083624972) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867123) (lf 891813890416492552) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 131952334995496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 837768490630152232) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 1004413778584485924) (lf 16443285653) (lf 16443285653)) (node (lf 14020102025499227422780) (lf 7305793435686459179020) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12416458905) (lf 119857706909760) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 1080966172666970156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827459) (lf 122609103994954) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 6936741473815424745508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 1098979476094484530) (lf 4764917767)) (node (lf 270361) (lf 8043483061248158040088) (lf 270361) (lf 270361)) (node (lf 118211393151111) (lf 131949717749824) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957100675276) (lf 6272559592575707807752) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918813498284261508) (lf 927848735823216664) (lf 9003056051943247773766) (lf 918813498284261508)) (node (lf 1053937981793255562) (lf 6862999529118679597084) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813078204559) (lf 1004413776973873164) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 9002893888271801679880) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 112161125400620) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460787) (lf 113254932676648) (lf 134702859460787) (lf 134702859460787)) (node (lf 16644751512) (lf 1004406082137194534) (lf 16644751512) (lf 16644751512)) (node (lf 2023663) (lf 6567779561946705330196) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 963883575726948396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 990896933999181884) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 990893084097871908) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8560280132286187012132) (lf 286739)) (node (lf 88521223348365) (lf 810727101253877776) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 819754092523339828) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369543845) (lf 122608834707526) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 3219847) (lf 1044942878038360132) (lf 84122371432583)) (node (lf 88255274414891845003001860) (lf 810731500105793560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477237857751449608) (lf 860268901815189512) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040911023) (lf 8117306057544056471560) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 878304192388087836) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040452263) (lf 8855355975473992138780) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 1004406080929234964) (lf 7583965201) (lf 7583965201)) (node (lf 16712130805) (lf 828743704692031500) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893319) (lf 927840490224205876) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 131949717749800) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 891817740988891178) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8560136018197622521894) (lf 7158066364012550996100)) (node (lf 270359) (lf 783705504295010320) (lf 270359) (lf 270359)) (node (lf 1441187619047702560) (lf 927840487606960180) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9076870068535266164902) (lf 127558314950736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 734172510832263184) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 88859811084653856798556166) (lf 8855364980474223640600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1004411577682149384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 7305676339897124077576) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 95668450738216) (lf 5570207763) (lf 5570207763)) (node (lf 133602945179827) (lf 113254932512808) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728661) (lf 1004393987374891044) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 765688907835981836) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 107214598537270) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 1080962874132037676) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510666272924) (lf 945860937054306354) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375385) (lf 1044916484390387732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 846770193803214890) (lf 11074117765)) (node (lf 1237135) (lf 7600977371862391160848) (lf 1237135) (lf 1237135)) (node (lf 15369609413) (lf 102262903406650) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 6272523563778688778248) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136398098442) (lf 89620398538776) (lf 8117477227315245695044) (lf 81000834017453136398098442)) (node (lf 1333122667058085896) (lf 810733698323677212) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 121509793849485) (lf 860278797688422412) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724918087124272316468) (lf 1044936277747367944) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182728842672787832836) (lf 95668450738220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64324987412517) (lf 963869282075574312) (lf 64324987412517) (lf 64324987412517)) (node (lf 1540295949585793046) (lf 990896932388569124) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1007735) (lf 8117450174931155845132) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 136352529055808) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 113254932676652) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 122609640865874) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 8560054952304818077732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 882803388868755506) (lf 11208302727)) (node (lf 10805813401) (lf 83567179005976) (lf 10805813401) (lf 10805813401)) (node (lf 963883583311200390) (lf 8855365009061525962828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15705342156) (lf 7231790284410349322248) (lf 15705342156) (lf 15705342156))) (node (node (lf 1171471) (lf 981891931351760920) (lf 1044956066809086032) (lf 1171471)) (node (lf 24741897609229) (lf 6863008536317934354460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 1004418175020449804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130791) (lf 8117459179931387346952) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 119857706909740) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 136347495432232) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191309338) (lf 1004411579695415334) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445859000902036996286) (lf 7305649324896429572116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 131954482577520) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1080981565829988396) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1098983325056270396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227955) (lf 846766895268331556) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8560054953404329705510) (lf 1204357)) (node (lf 121508719763613) (lf 927820693310341136) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916332548252) (lf 8043618184630142189620) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047274567) (lf 1044957722384859206) (lf 7047274567) (lf 7047274567))) (node (node (lf 79174032212100) (lf 3441021) (lf 111063023091786) (lf 79174032212100)) (node (lf 125356406513826) (lf 810731504132325400) (lf 125356406513826) (lf 125356406513826)) (node (lf 58829979623499) (lf 860278797419986952) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723024) (lf 828753600028393480) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512728584) (lf 927848736091652124) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1966254) (lf 927827293467426844) (lf 1966254) (lf 1966254)) (node (lf 12470512453668972421186) (lf 909832138022010900) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17249018101) (lf 828752500785184780) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 837765192095219756) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1004423674591936554) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178765) (lf 1098979474081218580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 8560172046994641551398) (lf 2483101701)) (node (lf 188431) (lf 9150395787665754980368) (lf 188431) (lf 188431)) (node (lf 1441222253865320480) (lf 1116991671956865076) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 1004423677276291154) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 878301992559493136) (lf 945859281344397372) (lf 13624369291)) (node (lf 127005338427527) (lf 981868289972715544) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921869) (lf 945860934235734024) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846332147) (lf 8560054936911655288840) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 107214597963816) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 136347495268392) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 105015709827108) (lf 16443400389) (lf 16443400389)) (node (lf 16846250171) (lf 882806691430170636) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393367) (lf 981886984287633466) (lf 12416393367) (lf 12416393367)) (node (lf 101717040857240) (lf 100059853537324) (lf 101717040857240) (lf 101717040857240)) (node (lf 193522637176912) (lf 1044957721042681906) (lf 193522637176912) (lf 193522637176912)) (node (lf 3522841) (lf 6567788577942053109796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 882798990822244394) (lf 13221798021)) (node (lf 1826959) (lf 8855364976076177129488) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 981896874993221696) (lf 1630279) (lf 1630279)) (node (lf 1925291) (lf 7305541231908302716936) (lf 1925291) (lf 1925291))) (node (node (lf 112709673787531) (lf 878297595049787416) (lf 8560280149878373056580) (lf 112709673787531)) (node (lf 32438613270539) (lf 918820090991181852) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832738445) (lf 1004400582834143244) (lf 14832738445) (lf 14832738445)) (node (lf 136905641320629) (lf 846751502105542664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931263069331460) (lf 107214463729708) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 100059853537320) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430036119) (lf 1098983323445657636) (lf 14430036119) (lf 14430036119)) (node (lf 2105591) (lf 909804095912099852) (lf 2105591) (lf 2105591))) (node (node (lf 6107127819) (lf 1117004870861127756) (lf 6107127819) (lf 6107127819)) (node (lf 102816351084699) (lf 136347495432236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 127558315606120) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 7305712384087305895972) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 9002902918560800620594) (lf 11208417415)) (node (lf 303139) (lf 783709901133545496) (lf 303139) (lf 303139)) (node (lf 5436399685) (lf 981896877275037772) (lf 5436399685) (lf 5436399685)) (node (lf 7584211047) (lf 8117233999950018412552) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 89620399226904) (lf 5301985295) (lf 5301985295)) (node (lf 1351112876580225036) (lf 7527109337371195686940) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535523155985) (lf 1044957718492545036) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 8117477194329896861704) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925125) (lf 136352529055788) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025317) (lf 981896874993221672) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139083) (lf 945860936248999974) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 828753600833699860) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 684626312492679184) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 1117024657037197356) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 1004413780731969604) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 7305793448880598712356) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 891813892429758502) (lf 1204359)) (node (lf 121508719730829) (lf 810727101253910544) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 1080962874132135988) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3383707) (lf 127555697705040) (lf 1138699)) (node (lf 1368103) (lf 837753101896597528) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1004400582565707784) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 747672310303211528) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 981891931620196380) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1080949680798302236) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1004418175557320724) (lf 14698602707) (lf 14698602707)) (node (lf 16712114361) (lf 8560027917512914272268) (lf 16712114361) (lf 16712114361))) (node (node (lf 7896026202252887867526) (lf 927848737836482614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 95665833492524) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1099000916034355242) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 8560280133385698639910) (lf 2483200005)) (node (lf 1319063) (lf 837748699823554576) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 100063880151094) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1044957723861254236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957888523) (lf 107212047908880) (lf 8560280145480326545468) (lf 24740957888523)) (node (lf 1035923583015338118) (lf 85766202261532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1044957718224109576) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315731) (lf 8560090965708674318344) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 113262784528424) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 837765192095219752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007237) (lf 1004410480049553444) (lf 2007237) (lf 2007237)) (node (lf 68727329235005) (lf 1098979473544347660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268876937) (lf 112163272884288) (lf 10268876937) (lf 10268876937)) (node (lf 136351858475160) (lf 100063880069164) (lf 136351858475160) (lf 136351858475160)) (node (lf 193522637078560) (lf 122608164470844) (lf 193522637078560) (lf 193522637078560)) (node (lf 3359007) (lf 8117315080136474017828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 990885382684540970) (lf 2617319431)) (node (lf 4362346525) (lf 702645107438092312) (lf 4362346525) (lf 4362346525)) (node (lf 6912925767) (lf 113258019799104) (lf 6912925767) (lf 6912925767)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479126669) (lf 89620398735384) (lf 990900775847329862) (lf 112710479126669)) (node (lf 90068884532266470469812234) (lf 1080949679992438812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806791) (lf 882810539720867852) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712114357) (lf 7305793433487435923464) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339626131) (lf 102265520603180) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 102258876825640) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040023) (lf 1004400584578973734) (lf 2040023) (lf 2040023)) (node (lf 2056439) (lf 1044912086343876620) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 113262784905294) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 981896874993221676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1004410481660166204) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 846777896021753892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3252619) (lf 9003056040948131495986) (lf 1122313)) (node (lf 1351843) (lf 918817891967926296) (lf 1351843) (lf 1351843)) (node (lf 5436399625) (lf 1080977168588996686) (lf 5436399625) (lf 5436399625)) (node (lf 7449731119) (lf 6567779555349635563528) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 89620667007004) (lf 13892722831) (lf 13892722831)) (node (lf 61026049777679) (lf 837755300919853084) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 1004392886789505044) (lf 7583965263) (lf 7583965263)) (node (lf 9150697582724241866934) (lf 1044909887320621064) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910023) (lf 95668450885678) (lf 1677910023) (lf 1677910023)) (node (lf 134702859460757) (lf 1080977167783411752) (lf 134702859460757) (lf 134702859460757)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 6936777493816350752788) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 702640709660016656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 810743594733699118) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908965) (lf 1004418178778546244) (lf 1908965) (lf 1908965)) (node (lf 3506491) (lf 891802891542118436) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 990882084149657636) (lf 155653)) (node (lf 103914386186381) (lf 8043483056850111528976) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 8043708253324154880046) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876165) (lf 1098986074036666436) (lf 1876165) (lf 1876165))) (node (node (lf 1677860873) (lf 3506553) (lf 1098981675520393276) (lf 1677860873)) (node (lf 29140078370853) (lf 1116976278525018136) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094281) (lf 122610311200831) (lf 7047094281) (lf 7047094281)) (node (lf 16040943823) (lf 7453223270889304653832) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 13892968591) (lf 13892968591)) (node (lf 11745452175) (lf 1116978477548437532) (lf 11745452175) (lf 11745452175)) (node (lf 5436448785) (lf 1004400583371014164) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264583272) (lf 9003001974662858768392) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5838659591) (lf 107214061666350) (lf 5838659591) (lf 5838659591)) (node (lf 9002839869819446395028) (lf 1117012562409111592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 860290894329774122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3359055) (lf 7231970444888118886438) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1080943082922672144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 918833288352202804) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 122609640030288) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 107214597963811) (lf 7305793462074738245692) (lf 5033517067)) (node (lf 56627600613383) (lf 7600977376260437671960) (lf 56627600613383) (lf 56627600613383)) (node (lf 8043708269824413548682) (lf 882810539452432392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 828755799051681800) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 10939105320) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 102258474057768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 1098983322371915796) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 6936741460621285212172) (lf 2056315) (lf 2056315))) (node (node (lf 1261021641035644936) (lf 1116992774085738550) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 927840484519739436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 7748524305053594992660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 101166478917674) (lf 11074084997)) (node (lf 1269903) (lf 981863889644290064) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 927843783054721082) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 5460866824533992112136) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42334217805837) (lf 107212048400400) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 57727112241161) (lf 1080949679992406044) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980293) (lf 1004384090159480844) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867109) (lf 101164197216264) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 131954482479144) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 98960341893160) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269451923604) (lf 105014366961700) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020102025498824769596) (lf 7453367388276404027404) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12416393353) (lf 119859854393408) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 1116994970222805036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 12819300432) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7231889378995314442276) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 846774591849726002) (lf 4765048839)) (node (lf 4362346513) (lf 702645113075236888) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 136347764326464) (lf 127007486173319) (lf 127007486173319)) (node (lf 16108044516) (lf 6567707497755597504520) (lf 16108044516) (lf 16108044516))) (node (node (lf 918820095555379338) (lf 963859940656201752) (lf 990902974870585418) (lf 918820095555379338)) (node (lf 1053944578863022218) (lf 810733699129049116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 105012756348940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 113260637044780) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 117653516058664) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 828752501322055700) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 119857707188314) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1080977167783411756) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1004423675799896124) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 1044936279626416164) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9003056033251550101540) (lf 77978150488493595035746308)) (node (lf 103914654638229) (lf 819734300642836496) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665309) (lf 837768491032854580) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3375485) (lf 108863999836230) (lf 84122371432581)) (node (lf 88255274414894044026257412) (lf 7527082313574408159256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1477237857751433224) (lf 1004384089891045384) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040714415) (lf 8560027915313891016712) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 89620667170844) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 918820094212669468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 882810540257738772) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554745) (lf 7231790286609372577804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282175639) (lf 981891933230809140) (lf 12282175639) (lf 12282175639)) (node (lf 65424633258023) (lf 136347764326440) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869901) (lf 1004411579963850794) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 101165002522644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3162451) (lf 9002857875967457067046) (lf 1089541)) (node (lf 270351) (lf 7527082309176361648144) (lf 270351) (lf 270351)) (node (lf 1441222253865320508) (lf 9150566944242804670516) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1908841) (lf 134153237332048) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 89619861667856) (lf 891816085681651772) (lf 13624254603)) (node (lf 88859811120682653817520134) (lf 927825094444171288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1004413776705437704) (lf 1679437) (lf 1679437)) (node (lf 8255332403) (lf 7453250292487068925960) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570256915) (lf 107214061027368) (lf 5570256915) (lf 5570256915)) (node (lf 102816485367955) (lf 117653515894824) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832787653) (lf 860280998322323492) (lf 14832787653) (lf 14832787653)) (node (lf 16846315739) (lf 8560054939110678544396) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893333) (lf 102265520652346) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297269) (lf 1116991671687872556) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 990896933328093234) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 1098959680724140052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 8117414162626811232298) (lf 13221601413)) (node (lf 1564823) (lf 8855355968876922372112) (lf 1564823) (lf 1564823)) (node (lf 13758931077) (lf 918836586887086138) (lf 13758931077) (lf 13758931077)) (node (lf 1958123) (lf 828739306377019400) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136196747268) (lf 107212584583192) (lf 990899676335702084) (lf 81000834017453136196747268)) (node (lf 1333122667058069512) (lf 819740897712635932) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 13758980237) (lf 1004393985764278284) (lf 13758980237) (lf 13758980237)) (node (lf 13724936101522781798452) (lf 1098979473275912200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931263069331474) (lf 95662008287276) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64324987412501) (lf 981883680853491752) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134471) (lf 1004423674189283364) (lf 14430134471) (lf 14430134471)) (node (lf 974959) (lf 8560172032700990390284) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 10939760704) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 117653516058668) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 120959098355804) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 828760198977306660) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8560172053591711318066) (lf 13355786375)) (node (lf 10805813393) (lf 918817891967893528) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 927853681746493516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16107995340) (lf 7305577260705321746440) (lf 16107995340) (lf 16107995340))) (node (node (lf 3154255887) (lf 1080971123154092056) (lf 1098999263142838352) (lf 3154255887)) (node (lf 33538124898317) (lf 8043600157037493141532) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 990896930777956364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 8560181037701221892104) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 119859854393388) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 8322023464) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733439179) (lf 1004413778718703654) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 738671708118220820) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 136352529088632) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 117656066375724) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 891820491177246788) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 8117414159328276348964) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 6936777503711955402790) (lf 1335429)) (node (lf 103914386137229) (lf 1080943082922639376) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685099164) (lf 837768495059386420) (lf 12685099164) (lf 12685099164)) (node (lf 7047274535) (lf 1099000917913403462) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572078723204) (lf 3506557) (lf 1044946176573243466) (lf 83572078723204)) (node (lf 125355399856260) (lf 819738699360550936) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1004393985495842824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323209296) (lf 6936723444023752441864) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 963877533110681628) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16107552912) (lf 8043744272225569259548) (lf 16107552912) (lf 16107552912)) (node (lf 12470404365078690807826) (lf 1004413777510744084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283577) (lf 7231862344203410636812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 100066497396790) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 95661806960684) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 1044940128319766570) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244301) (lf 846758099175309332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 516119) (lf 6863008529720864587792) (lf 516119) (lf 516119)) (node (lf 1597507) (lf 927841584031465526) (lf 1597507) (lf 1597507)) (node (lf 7584161833) (lf 1044950575089516626) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624500363) (lf 837759150552727568) (lf 990895278289190972) (lf 13624500363)) (node (lf 127005875298439) (lf 85764860084252) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688581) (lf 1004418174752014344) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 9002776794681489833992) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 102265520603176) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 8321859624) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810629) (lf 122607895871524) (lf 1810629) (lf 1810629)) (node (lf 16846119099) (lf 891813890684928012) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 1080966176089964602) (lf 101715631349909) (lf 101715631349909)) (node (lf 136351858475188) (lf 918834384642424876) (lf 136351858475188) (lf 136351858475188)) (node (lf 193520221159456) (lf 1098983324385181746) (lf 193520221159456) (lf 193520221159456)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7748515309948968140842) (lf 7231862348606289805445)) (node (lf 8191210140627507527822) (lf 9150512881256066826256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5839118407) (lf 112158508154944) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 630578719991365640) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 878300893584719896) (lf 9003056050843736145988) (lf 112710479093899)) (node (lf 58827831877675) (lf 927827290380140572) (lf 58827831877675) (lf 58827831877675)) (node (lf 990904631520952460) (lf 105015709630476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662517) (lf 8117414143935113560072) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 100066497314860) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 918834384642424872) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650839) (lf 1099000915631702052) (lf 16577650839) (lf 16577650839)) (node (lf 2105583) (lf 8117477196528920117260) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 112163273277516) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 8322023468) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 134153237889140) (lf 1876131) (lf 1876131)) (node (lf 3522857) (lf 801730898994544676) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 945853783786258482) (lf 13355901063)) (node (lf 319523) (lf 819738698689380376) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 8855401038958056620110) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 8559955857719852957704) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 83571205759000) (lf 9731956875) (lf 9731956875)) (node (lf 1351112876580175884) (lf 7600896313666168111132) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 663631) (lf 1098983321835044876) (lf 663631) (lf 663631)) (node (lf 16577781975) (lf 9002920909869565952008) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641530511650192507012) (lf 10939760684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 1080976068271767592) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 747678907372978196) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 7600743184681767469072) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 131949717749804) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 107764957970500) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 882795692287361060) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 101166210482214) (lf 1335431)) (node (lf 6936696433977169445004) (lf 819734300642869264) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 1116991671687970868) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1044957722653294666) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3441023) (lf 134152767570000) (lf 2885787659)) (node (lf 30239724216359) (lf 918817891968090136) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 105015709597704) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974505) (lf 8117315064743311228936) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 1080953531236483100) (lf 10805715085) (lf 10805715085)) (node (lf 32439284441139) (lf 1116978477817331740) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134419) (lf 990896931314827284) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 6272640659568023879692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 963870386754863158) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 819754091852234796) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 105015709941810) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 7748515297854340235284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 801734197529428010) (lf 4630683653)) (node (lf 1319055) (lf 837748703850086416) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8043708257722201391158) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 1098999268176199772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217674763) (lf 927831143100301328) (lf 9003002003250161090620) (lf 42334217674763)) (node (lf 1035927981061849222) (lf 918820090991149084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1098953083654234120) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 117658683621416) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 95661806960680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1613973) (lf 891817740586237988) (lf 1613973) (lf 1613973)) (node (lf 14020102025499227619420) (lf 846753701128798220) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12416393365) (lf 113260637044800) (lf 12416393365) (lf 12416393365)) (node (lf 136351858458776) (lf 102258876825644) (lf 136351858458776) (lf 136351858458776)) (node (lf 843877) (lf 107764958822468) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8560036937906308562980) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 1044928579018293290) (lf 4764803079)) (node (lf 270365) (lf 702645107706527768) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 117656066375744) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 9002641686692668473352) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093893) (lf 107212584779800) (lf 1044943972181082182) (lf 112710479093893)) (node (lf 102816082649227) (lf 1116978477548273692) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322785372643846045710) (lf 1004410478438940684) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1117027414004498612) (lf 882780299124572168) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537312403) (lf 102259078152236) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 1080966172666970152) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761433) (lf 105015709843494) (lf 1761433) (lf 1761433)) (node (lf 2056431) (lf 1098955282677628940) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1117010366271782998) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 1080976068271767596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1004411581171810364) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 882806693040783396) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1677795335) (lf 3375481) (lf 882808893406216252) (lf 1677795335)) (node (lf 1368227) (lf 927825091356885016) (lf 1368227) (lf 1368227)) (node (lf 7047012361) (lf 1080983765658763354) (lf 7047012361) (lf 7047012361)) (node (lf 16175194347) (lf 828752500516749320) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 107212853051420) (lf 11745222795) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 918820090991345692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436465169) (lf 860278798225293332) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 1098953083654373384) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 107214061174830) (lf 3691192343) (lf 3691192343)) (node (lf 134702322458773) (lf 1117005965339246632) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407855771) (lf 1044957720237375526) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056833) (lf 7231925398996240449556) (lf 1056833) (lf 1056833))) (node (node (lf 85837127663780156267462668) (lf 6862891436130552741904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 819750793988456494) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 990899682979577924) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 8560181053094384680996) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 1044925280483409956) (lf 155655)) (node (lf 121506572230797) (lf 702640715028725776) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 927837189072076846) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876133) (lf 1099000917779185732) (lf 1876133) (lf 1876133))) (node (node (lf 2751602697) (lf 3539321) (lf 891820490707484740) (lf 2751602697)) (node (lf 88253503491431971867082756) (lf 83571205570584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477224662940811272) (lf 127558314950719) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943791) (lf 738665111048454152) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040452267) (lf 85770228989980) (lf 16040452267) (lf 16040452267)) (node (lf 925777) (lf 122607895740436) (lf 925777) (lf 925777)) (node (lf 1693423836756623464) (lf 9003056017858387312648) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5838921751) (lf 837768497676632116) (lf 5838921751) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 119855089664040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 846777894948012052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3408207) (lf 846767994779959334) (lf 1335443)) (node (lf 8117414157133615890572) (lf 1116971880478507024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 8855364995867386429492) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122610311200848) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 136352529055779) (lf 882808886426894396) (lf 9597722763)) (node (lf 30239724199943) (lf 8043699234030272217112) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 1004410478170505224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 6936741458422261956616) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 4496654376) (lf 1812111379) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 4295327784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728709) (lf 1099000914557960212) (lf 1728709) (lf 1728709)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261025489527685128) (lf 1116999922186387510) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 963869282075574316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 1004413779524010034) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293461) (lf 9002902902068126203924) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 1044936280029069354) (lf 13221568645)) (node (lf 1564827) (lf 1116971880478670864) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1080966172667019322) (lf 1613893) (lf 1613893)) (node (lf 136355549880548) (lf 6051162634893771505672) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 81000833945388945089052676) (lf 734172511369134104) (lf 9002902928456405270596) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 1116978477548240924) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 860277698176778252) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 945857085945036808) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 136350381572136) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299827) (lf 918833285130780712) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 122606553006116) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 882782498147827724) (lf 1056887) (lf 1056887))) (node (node (lf 6789122479188201341064) (lf 131952334995520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 102262903357484) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 14966784080) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 7305676355290286866468) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8117414167024857743410) (lf 9597689991)) (node (lf 270353) (lf 83565836828696) (lf 270353) (lf 270353)) (node (lf 127008023044231) (lf 7896134317226884448332) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957100675276) (lf 828743704423596040) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 1044946171204337738) (lf 918820095354028164)) (node (lf 8633913991695749628042) (lf 9150395794262824747036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 122604942393356) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 891787498379329544) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190661) (lf 113262784528428) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 119852807749672) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 6936714443421567451156) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 119859854671962) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 1117005965339246636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 1044940129527726140) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 1098979475154960420) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 828755801064947750) (lf 1106053)) (node (lf 103914654638221) (lf 79169132494864) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916332548252) (lf 7527109350565335220276) (lf 103916332548252) (lf 103916332548252)) (node (lf 7449944167) (lf 1004423676470984774) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3391869) (lf 945864785747656774) (lf 684626317392527492)) (node (lf 125906229436549) (lf 7600869289869380583448) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 860277697908342792) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 107212853215260) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16174669969) (lf 8043708243428550230044) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 666609716033650700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429659287) (lf 1080962877555081268) (lf 14429659287) (lf 14429659287)) (node (lf 11437512784544503578646) (lf 810743593928343596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369947) (lf 105014769614890) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 990893083024130068) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3227987) (lf 7305793449980110340134) (lf 872488965)) (node (lf 221207) (lf 7600869285471334072336) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 981883683135504436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032805) (lf 134155384815696) (lf 8121032805) (lf 8121032805))) (node (node (lf 11476787339) (lf 107212047712272) (lf 8560181066288524214332) (lf 11476787339)) (node (lf 100617059360903) (lf 8043744270026546003992) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 105012487913480) (lf 44535388921925) (lf 44535388921925)) (node (lf 7718199347) (lf 765686708812726280) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 98966985670696) (lf 5570453523) (lf 5570453523)) (node (lf 133603213615283) (lf 119852807585832) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443482323) (lf 860285396368900132) (lf 16443482323) (lf 16443482323)) (node (lf 16846315707) (lf 801717704855011340) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462601) (lf 107214866481210) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 98964368425004) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 1004423675128807474) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 9003056024455457079316) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8560136020396645777450) (lf 11074183301)) (node (lf 1826967) (lf 7896134284241535614992) (lf 1826967) (lf 1826967)) (node (lf 15369543813) (lf 927843786141843514) (lf 15369543813) (lf 15369543813)) (node (lf 2056427) (lf 6936606350433440595976) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017453136398098436) (lf 89620398571544) (lf 1044942872669454404) (lf 81000834017453136398098436)) (node (lf 1400875) (lf 837755296490553372) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 860280996711710732) (lf 14832738501) (lf 14832738501)) (node (lf 13724936103172250566708) (lf 7231970428395444469768) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836929063844724740) (lf 98966985670700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1080962874132037672) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134423) (lf 1044940127917113380) (lf 14430134423) (lf 14430134423)) (node (lf 14093889000144529899582) (lf 891789697402585100) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107127827) (lf 13087244352) (lf 6107127827) (lf 6107127827)) (node (lf 138001394393259) (lf 119852807749676) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 122610311954524) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 6936777502612443775012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 9002893911361545863218) (lf 11208351879)) (node (lf 10805780625) (lf 981868287690604568) (lf 10805780625) (lf 10805780625)) (node (lf 1035945575395639430) (lf 8043744298613848326220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7453151213295266594824) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 1116999920173121560) (lf 1099005860212703312) (lf 5301739535)) (node (lf 33538124849165) (lf 819740902410338332) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465229) (lf 1004423672578670604) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 9002902895471056437256) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 131952334995500) (lf 10537312389) (lf 10537312389)) (node (lf 134702859493557) (lf 927853678659469352) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139091) (lf 105014501179430) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 8560027921910960783380) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 684626311150501904) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 1080983764853276716) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 8560136017098110894116) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 846777896155971622) (lf 1597573)) (node (lf 121506572181645) (lf 1116971880478474256) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916332548252) (lf 918833285130879028) (lf 103916332548252) (lf 103916332548252)) (node (lf 6912794663) (lf 122609103142986) (lf 6912794663) (lf 6912794663))) (node (node (lf 83572548509830) (lf 3539325) (lf 115461069619280) (lf 83572548509830)) (node (lf 1026919682161262724) (lf 837753097870065688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 1004396184519131144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 7231871349203642138632) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 981870486713819164) (lf 9731956877) (lf 9731956877)) (node (lf 16107552912) (lf 8855419025868775440412) (lf 16107552912) (lf 16107552912)) (node (lf 12470512451469747699730) (lf 105013293219860) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114409) (lf 7305649320498383061004) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 107214598045750) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669491) (lf 918829986595848236) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1044957720505810986) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260685) (lf 8560136008302017871892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 990883183661285414) (lf 2483134469)) (node (lf 10551816850932691550222) (lf 819734301314039824) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 565315) (lf 963870381587300406) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 1044957723190165586) (lf 8121032745) (lf 8121032745))) (node (node (lf 7453250302387237781643) (lf 89619861864464) (lf 1044938474622943292) (lf 7453250302387237781643)) (node (lf 819750800901554310) (lf 810733698323644444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1004423672310235144) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 10939269160) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 810743593928343592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007261) (lf 860290893927120932) (lf 2007261) (lf 2007261)) (node (lf 1130536563082215610) (lf 101164465651724) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10805780629) (lf 102265521143866) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740248) (lf 963870381587218476) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 193522637176864) (lf 1099000916571226162) (lf 193522637176864) (lf 193522637176864)) (node (lf 3490077) (lf 6936723459416915230756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473761) (lf 8560172049193664806954) (lf 1105927)) (node (lf 2214830105) (lf 927820696397660176) (lf 2214830105) (lf 2214830105)) (node (lf 6912860231) (lf 1080977167783411776) (lf 6912860231) (lf 6912860231)) (node (lf 16040943787) (lf 7748263089678137262088) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 878301993096364056) (lf 8560199086184591867974) (lf 86321394720901)) (node (lf 90068884532267570048622626) (lf 963856087935975452) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 122607895674892) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 8560136001704948105224) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 100060054863916) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447603) (lf 963870381587218472) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 860280998456541222) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105567) (lf 945832893065330700) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 1080977173353726030) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 927853678659469356) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 134155385372788) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 8560090981101837107236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 990889780731052082) (lf 13356032135)) (node (lf 352291) (lf 837753097467297816) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 981897976786665550) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 107212585271320) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 1099000914021089292) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 945830694042075144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 13087244332) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1117004865827602472) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003542139035) (lf 990896932522786854) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034753) (lf 828755799856988180) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 684626316519211024) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 136347764326444) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 122608700489796) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 8560172045895129923620) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 990893084232089638) (lf 1597575)) (node (lf 8117288054694580748428) (lf 837748699420786704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 98964368523316) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1098989372571549770) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3506559) (lf 1044950574619754578) (lf 5033271307)) (node (lf 25841275035655) (lf 927825091357048856) (lf 25841275035655) (lf 25841275035655)) (node (lf 113813212455051) (lf 122607895642120) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105585) (lf 8560036922513145774088) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 1116999920441557020) (lf 10805715081) (lf 10805715081)) (node (lf 32439284424723) (lf 95660598984744) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698569875) (lf 1004423673115541524) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 828753600296828940) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 963877534855512118) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 837768490630152236) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 860290894866645042) (lf 68725718491165) (lf 68725718491165)) (node (lf 3457297) (lf 8560172037099036901396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 846777896424407082) (lf 4630814725)) (node (lf 1564833) (lf 918813493921579024) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 8855364996966898057270) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 1099000919389798492) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 9003056046445689634876) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 927827290380107804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 1098983321566609416) (lf 51132727140365) (lf 51132727140365)) (node (lf 16309182643) (lf 846777894142705672) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 117660831105064) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 918829986595848232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007189) (lf 1004411579561197604) (lf 2007189) (lf 2007189)) (node (lf 14020102025499227619388) (lf 8117414146134136815628) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 101715631349897) (lf 113262784528448) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 918836583665713196) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 122608701341764) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 9002758795676143108132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 846777896961278002) (lf 2617368583)) (node (lf 2214797329) (lf 6862891440528599253016) (lf 2214797329) (lf 2214797329)) (node (lf 56630687883271) (lf 119855089664064) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175161549) (lf 6051198663690790535176) (lf 16175161549) (lf 16175161549))) (node (node (lf 702640716170477700) (lf 918823944382414872) (lf 1098987168514834502) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 85770228826140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920481182758551566) (lf 891817738975625228) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 8117450172732132589576) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 10939269164) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 102262903357480) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711868569) (lf 122607895887910) (lf 16711868569) (lf 16711868569)) (node (lf 2056415) (lf 8560280119092047478796) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1117004865827602476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 122608163618876) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 891813892295540772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751537159) (lf 3408249) (lf 891816092660973628) (lf 2751537159)) (node (lf 1400995) (lf 963853888912719896) (lf 1400995) (lf 1400995)) (node (lf 7047094341) (lf 1117012562677792858) (lf 7047094341) (lf 7047094341)) (node (lf 16175194343) (lf 6936714436824497684488) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 927827290380304412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 663629) (lf 860280997248581652) (lf 663629) (lf 663629)) (node (lf 66528440393833) (lf 8560235080896750436360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 927837191689322542) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 113258019799080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 138003407790235) (lf 1098983323579875366) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018097) (lf 7305712375291212873748) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 702640711002193936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 927837185984954414) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 1004423676336767044) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 1098968476817162276) (lf 155659)) (node (lf 121508719730843) (lf 79167790317584) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 6863008549512073887796) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 1004413780866187334) (lf 16443547813) (lf 16443547813))) (node (node (lf 2751668233) (lf 3187075) (lf 107764488208452) (lf 2751668233)) (node (lf 88255274378863047984037892) (lf 783709902341521432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237857080344584) (lf 1004379691844468744) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040911055) (lf 7748371176069194350600) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 11745419407) (lf 8043699236229295472668) (lf 11745419407) (lf 11745419407)) (node (lf 663569) (lf 860290892853379092) (lf 663569) (lf 663569)) (node (lf 1693423836756607080) (lf 6051198665889813790732) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10268893331) (lf 107214463828020) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424645268) (lf 1117024657037197352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956382669815962) (lf 1004410480452206634) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 882806691967041556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3440975) (lf 8117414160427787976742) (lf 1597587)) (node (lf 270363) (lf 6715398548333900709904) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 9150512901047276126260) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 127556167467088) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 56628540203047) (lf 918817895189413912) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 891817738707189768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 13086588968) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 112155286667304) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007251) (lf 860278799299035172) (lf 2007251) (lf 2007251)) (node (lf 8389615675) (lf 7305676342096147333132) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527668744) (lf 100066497888310) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 981883680853491756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 105015306485810) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 990873288056635412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 7231970447087142141994) (lf 10000375941)) (node (lf 1826971) (lf 79173159223312) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 1116994970222854202) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 6124949611188743929864) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 878287699444989976) (lf 909834882237677636) (lf 81000834017446539126980612)) (node (lf 1333088032240467976) (lf 85770228793372) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832738507) (lf 1004392886252634124) (lf 14832738507) (lf 14832738507)) (node (lf 13724936103172250681444) (lf 990893082218823688) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83417800140907063963435012) (lf 10939760680) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 927840484519739432) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540278906820018198) (lf 945860936114782244) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1056879) (lf 7748515293456293724172) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 131954482479168) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 112155286831148) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 115461540216914) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 765702101975515172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 9002857882564526833714) (lf 10134560903)) (node (lf 532513) (lf 810731499300388888) (lf 532513) (lf 532513)) (node (lf 1035945575865442498) (lf 8043708269816829296716) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108044492) (lf 6936642379230459625480) (lf 16108044492) (lf 16108044492))) (node (node (lf 918820095555379332) (lf 981874339165716504) (lf 1044950569250865232) (lf 918820095555379332)) (node (lf 33538124898341) (lf 810733703155580956) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 945860934504169484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 7748524298456525225992) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 117660831105068) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573461) (lf 131948912050216) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696388745191374874) (lf 891817740720455718) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1958111) (lf 7231862348601457147924) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 1117024662070427760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 113258019799084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 1044957721713770556) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 7231970443788607258660) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 6936741474914936373286) (lf 1138821)) (node (lf 121506840682637) (lf 918813493921382416) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685099188) (lf 7600896326860307644468) (lf 12685099188) (lf 12685099188)) (node (lf 7986815079) (lf 1044943978019749958) (lf 7986815079) (lf 7986815079))) (node (node (lf 684626317392527492) (lf 3416479) (lf 1044943977549987910) (lf 684626317392527492)) (node (lf 98967120789636) (lf 8043591147639215128600) (lf 98967120789636) (lf 98967120789636)) (node (lf 50033081294923) (lf 1004392885984198664) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 6272640657369000624136) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035389081661512728588) (lf 927831143905607708) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1425552) (lf 8855364982673246896156) (lf 1425552) (lf 1425552)) (node (lf 50033618214931) (lf 1004411578487455764) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130745) (lf 6125057699778824273932) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 107214464319540) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 819750793317302316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869853) (lf 990896932791222314) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 1044936278552674324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 882796791798988838) (lf 1409359877)) (node (lf 221199) (lf 8855247882485865283600) (lf 221199) (lf 221199)) (node (lf 11806492703664705601568) (lf 9150666023434607001652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121098345) (lf 990907379560972370) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476885643) (lf 783715955024183312) (lf 909830484191166524) (lf 11476885643)) (node (lf 127005875364007) (lf 963853891463200792) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 122604673957896) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577896691) (lf 8117333079141820743688) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 100066497314856) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 131948911886376) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 1004400584444756004) (lf 14832787605) (lf 14832787605)) (node (lf 16846250203) (lf 846777894411141132) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893321) (lf 927843788759089210) (lf 10268893321) (lf 10268893321)) (node (lf 136901614280857) (lf 837769590141796396) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827023) (lf 1044940128856637490) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 6272640672762163413028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 1564815) (lf 8043708236831480463376) (lf 1564815) (lf 1564815)) (node (lf 1026932878448541828) (lf 927853678659469376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925323) (lf 7231754255613330292744) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720907) (lf 107212584615960) (lf 1098986069003206724) (lf 86321394720907)) (node (lf 32438747504683) (lf 85766202294300) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 860285394758287372) (lf 13758931085) (lf 13758931085)) (node (lf 16712114419) (lf 7305757404690416893960) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 98960543219756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 98964368425000) (lf 64325524299813) (lf 64325524299813)) (node (lf 16577650887) (lf 1044957720103157796) (lf 16577650887) (lf 16577650887)) (node (lf 2105595) (lf 8560181039900245147660) (lf 2105595) (lf 2105595))) (node (node (lf 3959644171) (lf 927853686511222860) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393243) (lf 131948912050220) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 127556168122472) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7231925407792333471780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 8560181060790966075442) (lf 13355835527)) (node (lf 88521156264080) (lf 83571205537816) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486466157489704943750) (lf 963882478765523020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 666607517010395144) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239495) (lf 83571205496856) (lf 3154239495) (lf 3154239495)) (node (lf 1351112876580225060) (lf 837755296893321244) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5436465229) (lf 1044940126306500620) (lf 5436465229) (lf 5436465229)) (node (lf 16577880279) (lf 7748542312855034740744) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147990677) (lf 136350381572140) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 963882476215304232) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439131) (lf 122606687223846) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9002749779680795328532) (lf 1056893) (lf 1056893))) (node (node (lf 33537050976269) (lf 6641512492847125954576) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 119855089664044) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 909834889686761540) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9002857874867945439268) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 882806693175001126) (lf 1138823)) (node (lf 121508719730837) (lf 79173159026704) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685050012) (lf 927840484519837748) (lf 12685050012) (lf 12685050012)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572548509828) (lf 3359103) (lf 120958627840080) (lf 83572548509828)) (node (lf 1026919682161262724) (lf 7600896311467144855576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 860285394489851912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 7305658325498614562824) (lf 1974511) (lf 1974511))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9731956873) (lf 9731956873)) (node (lf 1966224) (lf 9150566931048665137180) (lf 1966224) (lf 1966224)) (node (lf 12470512453668770955282) (lf 122605479264276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641238713) (lf 738667310071709708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 918841538581725238) (lf 14429905047) (lf 14429905047)) (node (lf 101717107859607) (lf 1116988373152940076) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1098983323848310826) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 9002857866071852417044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 1044926379995037734) (lf 4630618117)) (node (lf 1319067) (lf 7600878292670588829712) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 1116992771199598646) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1098993770618060882) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 79169334018064) (lf 1098981670956695612) (lf 1155085)) (node (lf 1035927981531652258) (lf 837755296490520604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 1044940126038065160) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 801715505831755784) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 113260637044776) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 819750793317302312) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810581) (lf 882810541331480612) (lf 1810581) (lf 1810581)) (node (lf 70926889558109) (lf 1044936278015803404) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 101715094446217) (lf 107214866972730) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116994424628740248) (lf 1116992771199516716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585337443753263136) (lf 105015978426428) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3522845) (lf 747687703466000420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 8560181056392919564330) (lf 1006706695)) (node (lf 2214830097) (lf 981863891926204432) (lf 2214830097) (lf 2214830097)) (node (lf 5302181895) (lf 1117005965339246656) (lf 5302181895) (lf 5302181895)) (node (lf 16846250187) (lf 8117197971152999383048) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787525) (lf 837759151089598488) (lf 945864778902536262) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 981870486713892892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 860290892316508172) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641205941) (lf 9002857859474782650376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876947) (lf 107214597963820) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 100063880069160) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 860285396503117862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 990868890010124300) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 963882476215304236) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 882810542942093372) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9002812838871671652388) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 1098976173398556722) (lf 7305658333200028598407)) (node (lf 417827) (lf 83567179038744) (lf 417827) (lf 417827)) (node (lf 7047094343) (lf 9150666037728258162766) (lf 7047094343) (lf 7047094343)) (node (lf 7449960495) (lf 6272631650169745866760) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 89620666974236) (lf 11745239183) (lf 11745239183)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 860277698713649172) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 990866690986868744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 837765199141748782) (lf 1677910035) (lf 1677910035)) (node (lf 134702859460773) (lf 112158508154920) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 828760197903564820) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280084) (lf 702640709391581200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 6862999539014284247086) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778560549) (lf 945863686705791044) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 9002893903664964468772) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1044936279760633894) (lf 1204363)) (node (lf 8117414157133615939732) (lf 79169132527632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 8043699249423435006004) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3539327) (lf 1044956072177893468) (lf 2885804043)) (node (lf 30239321546759) (lf 963853888912883736) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410282221707) (lf 860290892048072712) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 9002758780282980319240) (lf 17248952553) (lf 17248952553))) (node (node (lf 720655664502898824) (lf 89620667662364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225878470707) (lf 98959536521256) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 1044940126843371540) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712016057) (lf 6936723446222775697420) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330320810210796666888) (lf 981884785264377910) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 98960341893164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788972978204) (lf 882810542271004722) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 882806693443436586) (lf 9463472261)) (node (lf 1826977) (lf 927820693310537744) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 927841587118587958) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 1099005865245966440) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42333143965709) (lf 1116999919636250640) (lf 891820483728162884) (lf 42333143965709)) (node (lf 22542605918217) (lf 963856087935942684) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458639373) (lf 1099000913752653832) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 882806691161735176) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 119857706909736) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 819754091852234792) (lf 1482805) (lf 1482805)) (node (lf 16443482309) (lf 909832139095752740) (lf 16443482309) (lf 16443482309)) (node (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805780617) (lf 117660831105088) (lf 10805780617) (lf 10805780617)) (node (lf 33539064487979) (lf 927843783054671916) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 122608835559494) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 828755800930730020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 1044936280565940274) (lf 4764852231)) (node (lf 4362346521) (lf 702645109048705048) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 1117024657037197376) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112397) (lf 6124985639985762959368) (lf 16175112397) (lf 16175112397))) (node (node (lf 7526974222789667537028) (lf 918841536568459288) (lf 8560235114981610897478) (lf 7526974222789667537028)) (node (lf 1053944579064422562) (lf 6715425576528734748700) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920481182758518798) (lf 1004411577950584844) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147507) (lf 8560172030501967134728) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 13086752812) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996995733) (lf 112155286831144) (lf 103915996995733) (lf 103915996995733)) (node (lf 2039961) (lf 860290894061338662) (lf 2039961) (lf 2039961)) (node (lf 2056383) (lf 6125057704176870785044) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 117660831416406) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 112158508154924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 945860937725395004) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 101166076264484) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677795333) (lf 3424633) (lf 103366441697340) (lf 1677795333)) (node (lf 1466531) (lf 981868287690637336) (lf 1466531) (lf 1466531)) (node (lf 5436383241) (lf 122606687084582) (lf 5436383241) (lf 5436383241)) (node (lf 16175194319) (lf 7231862342004387381256) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 981870486714056732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436448785) (lf 1004396185324437524) (lf 5436448785) (lf 5436448785)) (node (lf 70926621122665) (lf 9002956938666584981512) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175955) (lf 981880387217866798) (lf 3691175955) (lf 3691175955)) (node (lf 9002857885867424759972) (lf 117656066375720) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675210) (lf 1099000915765919782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249009904) (lf 801722102901522452) (lf 17249009904) (lf 17249009904))) (node (node (lf 86322065875085) (lf 7526974222785304559632) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 1116988373153087534) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241445) (lf 1044942878508122180) (lf 15638241445) (lf 15638241445)) (node (lf 3375425) (lf 909817290051633188) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p30110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2196432887290972194425484990f2212240fc879103d1e4e43c879290bb221c42e4781910e1e02415c88710551d3644f874c90c722743a6486191361d3242fc8970e99172642f85c890bb21742e447bf90c617223dec8610b9108d63de82348f771efc11a47b98f7608d23c6c7b90469002e3c6800a8f171e2c00547878f0e002a3c2c78500151e0e3c1800a8f031e0400543c1883a0f021e1c41d0785124e21c8492892f10e424b45178876145a181c27d0605466e13391b6a32b09ec8cd518b84fa4652147c279051d45163bd9144a2db19248c540ff81fe45b2251c4410945459e35e9166a2af11048ab512d886a44b288bc279222d456e220915aa27f10f489f511f887a447a8e7c04d22190c2e213830a852309e414844eb8b5e13aa16ec27d05b90b8613e82e085bf09f416f444f887a113a2bfc5ab0afd12a622084a88943110425050f784fe43da272c5af09c9138e2d784e289d316bc27443a1884a0e821d2c42507490e9e21283a687c3108c1f043db88460f6a1ecc42307b10aee13d82ba856f09ec15b42bd84f60af2171c27d05c50cd613f8334867309fc19c45218886148215ac27b056911b621f846c8aaf16b42ab439f884a0e7a1d1c42507450cf613f833c866f09fc19b433b84fe0cea172c27d05c911be21f846e88d710fc2354467887e119a234c43f08d1129622084a4894f110425351cd8cfe43f22c3c5ab0b0d160e2d585828b0316ac2c045858b561612878c44121e1470621f91c0a3730eb48dc51a58c0a4522344c27d0d11179e2f391a486f7181c1bd429584f20a52112c27f044944be212912ea397133433451c98342471e42987ab91021eaa15cc62705711f4644087d090771fc442c883a8fdf22043f751c58d92204c43a4303860602b417051c38f4a21d28e0c0750c4e11ba8dfc0ff01f600a28dec0150ba20a4a8ddc5d9003a45728dcc4250dda062c1d151b78ef616d28b1c50122c546d62fc86408f6f202c3db514d84ce45328d9c26d038946c630e8640a35f19f433d85e8a35b10940c5839ea357214c43fc88110fd3b4e76991ab03e607d472151ab9ce207bc72b51a98c3a18f2769ce671c9a07c476951a780d20104046517f86020b7a5e1c60922fd2bde5e18b0315ee0f9c56d514d8ef616d48a690f8a32b110432d85e8978746545e883e9178546962ec801d05750f7621183dca34708dc12081c48fb71ff43ed51a1847e09340e2519f802a0074046519da332466e03482baa33318943108768864709dc191519784d207128cac3f107fa311a8c9c6050525464602081b90125463e13d861d056d0f7e21183dea31b076411046898cb602cc17146858d121a142f442d984ea026c16c50c9897a12ec25890c8a31709d405182d8852f09e414b4813909a204a14ac60900a20a528c4c12900720d4c8949187a24205323d2c84d0f490a3e024828e852f012414b51858c021b6a8c1c435097e07c4896913d230320543d3c7fd0f4d45fe0288292a2fb17542eb8734a2f717342e78734a1ff189c87f51798ebe1d6c3ac82af074e0924185516d8ebe1d6c158830a885f1dbc20d826707fe10ba216c77108590dee13c837b22d945de3ea87c0a2eb1f9c3d05173887e16bc2d6846e8e371c3438d8768a2e3028c16b47e7910e1f9a8b7c27906de45b60268294a2d709b48b4c0f9023d459e09f8520871b107c1c651458836451215cc27b00ea0c2415c44a38156128a8b2c5ad032200a40ea8252a2c7142c27c8a48a2c31ffc3f0c8990fc1457e11e824f023d1ece42880e7911e1eca071c0e3001e039a8aec27b0571456e05584a4a1ff09ec87f5159839615a2273c5af0206139a8abc0ab094d45562fc91538c9e19928a8c267228a453e2db914d900e215e42c8856a29717fc8a4c0490525451e20f914584ce10c28a1c4230e6219ec3b451418b56108c3998768a27f013c22742258d7a04fc19c4223844608dc112513d8696049c0a7513b8be20a2289cc83511321ea289bc2c5050d44d601f811901c144ce0f4814ea26309c41a782e70515111e21a8446a25f1bdc0cb83a2903b2074443880ca25b17cc01d8446a25704a40a751298bea0d4c145512784b608d42da87b91132213a892c43b0d4604a428b5123829e44863e287a390ca1e8a88fc04b089d44760be86e1034a1c1488dc7af10b2220a88cc41f02f61b8c1c787050fda226443d51178bfe0a4204bc0a901b9025604b800d012904c6054830105c104be098812f04a5139e34584e6a22b16bc34584eaa1eb09fc1b390f4a227062c1d481c490cf16bc27346938e9a1a4c44b889910cd4446443881ca21f181c88347d5910e1f52417c18d04a51e263c4882ea21b09e41b7828ea217207c43c882c911317fc14947cd91121f32884c279051d0a4e13c82928f97221c3e547d790f21f5a883c279052d1e7642a866b90d61e720c8c191032a00a2333c66b0b9a199a882c193031e00a20c3c189030e00a2881c0eb0221440606084c0a1ff01d415d50fd8b56126427350fb8fe6226444550f9883610ba3c7c8550f1e21a434850f786b204cc19c50f582661acc19c50f38472090411050f183ae076c253428784e20a1a877d0ef21e20d141a78fcaa1e33f941a09060a1df3f6482e834921053c1e87790f1005a00c478350f1a1de397401a8e42a1df00bc01980391c89) (ReplayFast.packedGroup 6 0x48fa95bc59b03f14ad635f838498ef141463b4b0f8a0a13cc58752b384b6072c2c787b38f6616d2958c25b0b3630aa957c17b0dc60e3a956cad717de163c56e4ad78b1a166c56b52ab832e155a954c58d14c54a9e3928c2aa54b09840d252a384c2482a950c6e10e012ed60bd817d176904e609e813904a54a7e0b7821aa53b08848c681d705c54a6e3b9922984c248a294cc1d90816086a94bc25f07f610b294ac7710e4a164491b529388460764129529183b20f7a913c08324b9460e2d39227230600a263bc4f318ed49d6170868324e94a3e345810309d1477e1f382cf23bd0d8e1b1924ca51b082c097528b878643e43fa8800a51302a4943c65105c145868b082fca50b099c2144a538a0e13cc52946438c86172c322527fa4821e7408747f1830a1b9411a87f10719478e0ab81670051044613291e3022149ee01f80dca45f48bc0ef8334a45f08949178336a4db1964171522f8d76160a8f5c82910a9460e0ea815b0439451e0998334986316d48eb873e985f14842a14c2b8ede451a613c44308821602610c1d9043d306e1188110904f48bc4134baba3d607e2572c04701b928c61218584900b2eac6188c1b04ce10a44038857100a30842cb919a900b28c49368c2701f230bc33f8867091a2b9493f88051836099c2148807103609ac06c91cd0442460c61581c723cd49b6279926c946349ec51852838b1a466a93dc50724d930be93d8c2ea50301ac8c8527fa4fe2eae5d58c30a4ff30c460d8ae50b121dc413392370e4a168c6154bab98360ffc5d552538846494a93ec04122e200a293dc50524d949e62cd914ca4ef1eac4018430a4eb196c43352738c4611b2938c58922992b966188ae5183649be12c9247100e215c2cd919aa4db30c460d8bab2497099c925526b81b2199a934cf5721660bb48014e999df23a141608e98a4cf131c273484190822142932c81b0ad1498e87c81f90f6a201a930c0ed021d1ade35b86f8a2cb03548b2525f83aa075c014525d82f6069292dc25307360c2a92cc1d502b6087a925c77b2495495e3778768a4ab123c33c84dca4a71cb41ee92518d6e1da2927c67905f949360269106a49747d42175183900a16242c69183044149263c087c10515491e200842ca48b1d841855243809a0712920c59b0ede16da91fc1c9247b1c9c1e1523b8ca20b7a417c5ad105d48e63b89237a1f21d044398800a46b057c0a98028a4670b3c1e15231a39a126408080fd0b021474014486190c248be41b8548a45b020c088486983b621a28a7c267229d48ae1328083245316e48e381a4a44f036c0b6821ca44b1f2440a522384920712910d0f90f5e069290fc0f109bd48763998586a437114c90cc6e5242f06142a4521583160e8a8f8d0f923e2043a8f5c7b71129477e0e98729078520161f18c310ede306c13391f71862201490a8c2123d628c427d8c2723be163461591cd02060c3a8f5d215184230c48ef858d23d630aa8efc3e323bd485660d8c3107c6484e2cb914ca423062c1d2520f80d24572906c1c30129482e0be81a4a41319cc26e52078c4e11b2902c21d2403090c08f51e78e4a15a2434c4990b0920163338c2f07c630c43b684171836099c87c880510d248048a785890b1a30ac0ed91e6a40709a40b1821ca3cf30c43b6840f0e661a442c2867323cd48062828c2ea3ff1264273486d90da1a428fec1e50e6616128fdc89310ae16d28fcc7b1108d47de21491f5900e215c2dc51f38ef243e28f8c79f100d1f7e3ef8804a3df139c18951ed8086441a3d9c7b303f1453e3bd914f21f147ae28284f3185e309c8f4c0f92399479e24c8c26a3cb19cc22984de90df202443751e38cd621542dc486d90da16e23d7c7af100d451e8a385b6a3c345c404851dfa29a306a8eec7270e81476e2db886d90ae21b217fc67905fd47663928566a3af21cc42851d58f3a04428e9c80710ae466a8e8c0d9043946de39287408fb71f6c3df519d809a17fc88351898c0a0a428c1c1db185545fe05680b310cd45c6032806704a545463b785b5228f214443987408f7b1e2c3de513d8bf218f289dc67f09d144c600b808ca25303b4088489f8086442244ec76f1137166c2da489982fa449a44bc13f0d7a0cea448c8910f560692447c27b2339106e20d9150911b09ec8bf442d883610b2443c2712311220601d918290f319248b8486b807244a242cc5f522612136138913a908b1dec8a3480b807644f2098c27d02610a1613882848863106c21842fd88420bf216ac27505a90b5e13a82d6871f107c1c742ab84e60aaa154c27305510bfe21082fe85f7108417d449588721252144c27105110a2e138828a864b09dc192432184ee0c82215c41b085510a620d84288a2b10ec28a451188761442289c43b0a251eee40587ba9013202c40447fb90161fea3e9c80b0fa51ec640587b0846b216411a47b590b21ed240dc85910891e7e42c879e8ffb216440d47af90b21eba005c7fd00151f263fe87c88f331ff43cc478b909a1e2a3cbc84d0f2d20c6426883090d321ac434482990d620a240cc86b10311f9643587e48fbf21ac3ef4837910220da40bc881102d21ce447888c9083223c4204821911e20823fac88f0fe91f7644787dc90bf226442f478d91321e3241fc899107d20d644c88349047226441147f391321fca3f6c8990fd9)) (q (ReplayFast.packedGroup 6 0xcfc98685cf0bba1a842eb90f5195a1bec6ab8e0f0d9621646c187390a6e363a42ccdb7007a21643e388131c4f111c2558e1d8b9e17743344e0f8c8238fa6abc423084e4c2267dccbd08fe38aa656c4250846451c1ac833f261a1a8418c86c919f5324629f82bf1935037e21184251aae037c8a3835908fa370a06fcd5701be213623e8d1481bf355c01e84350a7e184c160931d04e6383c42687c10f8e1f143d2881310ca037c896848108fa388441581290d4644ac0a6885d0a2a145c365825502fa1244392859322b247e40d240df81be11f467140df81be4bec23e8d8c81bf00f429f82c1109a1f1c40987a5192238dc090814f088e12040f484ab08fa037a648c7c710261e9429f861308461094094814f088e12040f484ab08fa324419e80df8022007c06f81191959324635086b31921383e2118425067e0d4c1a683370d66103c6f44c91886a14fc13987c10f8e20ac42e88130a2e192422385631c3a12ac6484df3899632426abccd91aae328c6bec4272621355e2418df2994f159424b453f994e355c267853f25be457c6f54d6399b20ba46c24d579afa14fc6ab8e0f00f24c7c6b14e0f9afa14fc6ab930b25c614fa6bec53f25be35f465b8d7d0a7e355c70784791c4d4cf62138310a63f35f498f853e9b371bec1dc4cfb884a374c87a8d9a994f14fc67d8ca68c771c5431d533b825238de2118425263a0cf43598e36a673049c0948d2d263a351a99bc5610d464cd637d86c8a31f026c04e8d85231e37ba999c5230b091f6e32487db22d94cc62ea8668a64b00341495323a64617c42f78d36a64737fc2fb8d4c9bd7109c1874d639bd611ec6514ca78a7e358c65353218b961754332530d88461094099833ca2b7193c8ad4ca7a61a329c98fc4751aae12047074ca79aae4c8498f8ca6a6434b7c65b531f88e64c366ab8deb261a37fa98bc5dd0db51d5e2128756a607108c2128e032606367a986c47b25c54c2e2398481194d4c2605482e4a5db026c06352e3a5be328a653d2df194d463e21184270cb602cc1724d5f9abe1452890c031069221326b1c53f1ac6109c21285cb056d35f667d853e9af300342274d639ac614fa6bac6fb076a366a6b1c425084e358c2274d7182521a8c28a4d6d81e208d26b3c127068e44826b1c00d0569357e41887c69ab71e2c3e34d57884a109c15ec62700ea0af267dc425084e463a648c64f22ad14fe29f8cfb192214ec6b14c919ada14fc67d847108fe359c9408c909aab1e5c0654d278a963326035846c8a7f35c46bc8d7519921f043f387c510ca4b8c19f930d1a4e00e43e387a5029e053429f8d571aaa35f26abd30b04b24b8c19f93170d961b2420087711abe43e46ad880306aa1fbc6ab92af064535566bc85351ae914fe9868d271af235d42fb85f51ac614fc6be4cc999924c34693827110d64bb46be4cc9a61a349c2119309260e357c6aa82e9199208642094d79a61a349c01c827125c60cfc21393211afa17d498f886b05124c1c6aa82e9061e0c44664869b02324c946bc531fa61a349c6b8803925c60cfc98f87c6a64335c49868d2700724b8c19f92ed0f8e1e940a781f326414bb69868d2700724bb4991532f8e2e4cb634d8642a6474c3469392e3067e0a2c98493219abe0db46ad531f8f4a4c7a8c3d18705154c2e9918d75261a349c98a8d790be24b8c19f9321261600e414587c70f4a35c498fd31f029d4cae10c842308254c8e98a8d790a664c8c6b1532983d2104a993c3f517754c2e67d92e31ab60d646ab836b2616357a992c2c519214c8e23e8d6ca6434b8c9848d5f264233ec1b58d5aa6434c3469393071aaa0ba46648427262235c49868d2700724c1c6aa93091abe4c546bc85f125c60cfc2138c91058a0a243e087e71ab60db41aa8d7d1aae4c5c19282cf16754c7e0f4842303e6104c6af53178d4a4c5c6ab4d718252049c6b88d57263b108c212931b827e1af419e5319808a113a98bc423084a1a84351833d027e35c298ac42725d14c4e267844ea6174c24211930b17754c269868d2705ce4c22988c119061d4bee211842725f54c369868d5aa61f003c149530da5c60da41b8835706de357c6be8d5719f64694664930d1786358a986c1ef0d4a049c971833f10161e843f3832526170efc984cd55260f108c213923aa60b084c20653038d660cda980c09b01951f0e3c987c2a5ff10940dd871907694bf6211840ea5f702a416e5121829a448442652f980724bde0a6912105114bd629c87209523186c2364a8f951e163454852f385161b24978c8650f894bbe2118425066e0cd42e78011220d1d5e3ab83b2a5db17dc29c8d62a5d71a9436452e98d360c4241dc83b0a914b9e3ce92bca5c74b8c2128d5b25cb157c1d852e3884a0ecc6ad47578eae10943b2872125c306ec1d8510f8086443a96fc425084e4b7603482b4a5b71074393885ea5b31fb43ff51f184c647c296bc50709e62932928c6bb24a14b567c5909b06a63f7a969c03905094b463c485c8a59f1b840be8548a59b036413582208e8f03b441c88351052213c26f874725794b2e0f287330b0530c63b78c30a59303cc07a8028a58f075c0ea808b011200a2962c1c90e4e0f02961c6f5074d4b063b7858d0b6d4afe2c5848f09de438a930c26509f6498295ec2650a0e16e295dc6e5030a0e3a95cc409059e) (ReplayFast.packedGroup 6 0x335c6568cf3024e0a2c35287d78f821f1c3e287e70f4a2194192880b0f7b0fd436545c185aa027c05085c10f7a0e0c97e47bd8846334c3de833f081d1ef62fb803d0fae1f1c40984470f7a4cac68d84b3109b323468847bd807a1f5c3e387a508461ef499487e9829e04a42938da88faf17dc01e8bf68f7b049c2fb803d0f821f1c41587a51026053c22385270a6a371c6e585938b2633122e0c09f01421ef46678cc10b8216f467945c1868e049c29f84270b820b049748cee8f7b027c16a85f7007a028429f85bd062a1f5c99587bd1b5633ec6d790f5192e0afc14487c71026111c25c8da68f7b16f43de87e89063028c38047e9a65638ec2fb803d0a7e38ac25c8447102a1f2414482bf1a551ef609387bc8faf109c42692e91a3d1ef629f84271682170218acccd1a020d4c6d942d5813e02846cf8cd91a1636ec16a8127068e14fc2de8e030b820b0415f8dff1946046418a45bd88460db420742d59b3e14fc68587bd1b76049c1a380391bae20c45fb85bd0b7e4bec6c282e7077e4b4c192829b0fd21f5c16a48319b3e342c093834700721f1c3d2814d033610941d883b90db20e123dec53f084e1ef415f931119451ef601c8347024e0b4c70185270a6a37dc6fd86ad06461fac4188cc50aca32346f742d38bea1a9414483230fce1f02168c2d305a21ef22e0c0390bea170414447bd84e60a7c15087bc9a5735f465e4d1584b2498a2e0c4230b821f1a67dc47d1b4d33de34d9154999b0d241a38d22998b04b43568516996335b44314bf9877e33340938435084a109c1fa83e91872300418f82a78a7e09cc2118427054d0b9629f82730846109c18f83e917f20a9e15382a50f7e1e04323809905c932b617393071999324617392fb1b01323630084cb1813193c3344bf78a7e109c1448b4185823244187456b87d62e7a051c8091109027e0508d2d1a6e331404f80a30ad633dc69a83430a7e108c212842725f634ac10ac3bf17ee0854603456b814234dc662809f014634c4696856b1a6a0d1497f8d508ad7108c04f8d35014234b469b8cc501464bec69583bf084a301c29f842717ee085614d8b40814734b46048cf7196234c41b98d510be60cfc69a80a3077e1a9419287eb0fd21f9c41887d710e21b2c39c8d49042a32348b68d3f1be6158c2b585171a8d3026696823d048a050c1c28c090a6a087a64dc7750e0222144048430981334d497d8d2b077e3024646c423191a2be41ff8aee991b108c1fe8409189130262118acd17762b7e2008bc4813f02846968d371a624bf4662833f06d60db467b8d51024e027a2e0c7a52652053a04fc5f30076108c20981e90432053c6a487a31022111c25c8d4280bb09cc04f805d00150d9e2118425180e30241f48ade81bf159428b40a3825a14a46a340a18846109405085c1193634dc6628cad067e028c6a883670d660d8467b833d01be004400f8cfb1a86037408c847f191933ee3008cf7007608f412281e9043e053c26887a31022111c3348d430c9e12b469f40a38142326c66280a319634bec69540a38142326c69b85c1198a32b46588423084a0cf4090931d1a8e1a8c05180a1263a326c6a386a30b823314656833f1a6e32c49868cf70846109419e80110242007c01d8d151be6158c28b88330f4e33ea68acd3f1a2a204489684ad1a85345601d87a319f7053c0f480e4996332c498e8d470d4617746ab8d2b1c3a028e25584d10996352469f80a30c92159428b910b092d32c698e8d470d460cfc001933919ee0d7c69a8e271022219436587391a92134470e4cada63a108c2129147066e1acc6568423081a08642a14cad9aa233dc11e82451a6a0d4470e84d11a92087c39c81f315cd326e8d28cd315230d5c97745c1814217042f685f31bfe34dc8a58cd88b83028498e8423084a326c2f78a910d660cf419b836506ce04846a385c119ed2a466a88cf3229638fa2e0c03b0bde16fc2e0853f04e6108c21286b3067a0cdc00c833f06c20d9469a8d4d198a4bec6958cad0f4220ac28a85170a8a158c6f98d3f01461e040318a911a7532b60a781f30a6a352264dc3191a6e4c0c1b28e0281430c6405085f70bea383a050c0a11bd52166008801f01c1106600b80e081bf048499d40a1883200f442c80df263a38dc64d8ce71982334c0508cad19e5326e01e931d1a2a374c64d8cfb014232c423f8e2099f732b467d4c9b993611fc6e14dd39a2a00f498e8423084a38cc6e381290142374c3598337067e0d841448db70f8e1e940a781f30a6a372a719c03d263a32b487a8e331c7e02861a980a1051143d621281c30e3e0ee268ac119191211fc68a4e3799224c546774cad88461094359835b066d324629f82bf084e0464188869b196d106642c80df263a0c6429f8cd91bee342c01c8c911bd638dc0508289057e32b2050c6a3025210ec29f827308321f043e387c510561e9443285150a2e44ac0a686c90d961b840be87250b2a072c12a876b0e0a44744418059103608d43c080a10ad138de18c8e0fa606380c1ad8dba995b04646514c91867e21de1a9930290b3037c2118425228e0d6442c8dba862b109c34d831490b31094211914706b20cfc213803d10b221dc3e4828919224c446694859884a108c8a3835f067e4c3435090f510b233cc66b86cb0e7214dc6754859884a108c8a3835f06b2))) (q (q (ReplayFast.packedGroup 6 0x119c23485d5002e12a265ec53b1c0132ee25f8446996f470c3654cad8b5a15820c1c1830b1e166c5584ca79c722a3e2d58a8e992329fc2c68a84991b1c842b0482d905a3742644c5131c3531be078924e98db16b42d58c6d0b1a31ba639c7d90a85319601e803b1a9e473c6904bf98b5a16ac2c6859b16252abe1b48416955b46040a4482d905a38a42d785ad25ad20b6556882d04a208fc7148aaf1683070c08f4aaf8232133c65c847f1c012ab62d685af155a31942798e28955b13f47144a95895a38a2530c7930f09224628284f318e520b62d68a7d0b5a16ac5568aaf0b1a2a7c13383ff046d04d609a852088bb1174678481f8b5a16ac0908129024e33a466886bd0a411f6622191668f7f01a48c847438c0a0da4148471b8086464a355c35305111aa666f91c119951726302924c86eb18141ba924c8a2716ac2d784d58c9e128222ec5ad0b5e12042398c8719be11660358468889b1dbc3a143b58dc205f43ba843110061eac41b887f034a152423d870485b31ccc0f283de854710041fa8a94846f1dc43929236846b1aac393832483db01d49034183a55229820bcc1270d4a0d2c0a69175064903be11b920081730cec19e83a507520eac2b0404f877a0b8a005c00b08961134334400b81de11340228051009e00ac00886470c9e002c09681291cc6397473680b90f82444432285331ce102e62fa8c8b191217742ea80b9067e0d3c19d83391cce39941e283c90722398472f82e9050e0b0473986410c7e1a6438d400b81de193c2ee86470d460114028804f00560044006843b0016397473682710bea02740bc87c101720cfc0c1834f06760ce47338e65077a0f141c88e611cbe0ba416c82870fb61f64151878a82f31754323843b105621743c085150a8a11745a040b985160ba43288e60801703bc32785d50c8e1a8c0228051001a002c741809d0a2620b440f8e850962135424a400b81de17d4005834b04ee191c351802b087605e443588870f821f1c3e2882b10ba1e94432851522561b2c36480b903da1dac308911c82f303bc005834b05d2193c022802b0ca23aac24b85331d5d002e00582350bea014402283b50c8e1a8c21d88330f7e145422c80b9801a17542a2846d06a6193c022802b1dc6125c354400b805608d42fa878306a6014402283b50c8e1a8c21d87a70f9244ac0a6886b051207b40f882e90172002c0bc8bf90b9221943c486cb0d92145c392876b11221d025fcc5d508961134022800d05462fe43288ea10b263a3a5fcc7cd1d451aa62998ee8846b0144022864f0c8e1a8c7418513105a207c11a8645813a12dc6534513808a014428b856504690ed613882750ca239da11ac5331d11060e0c18349069639720c1ce6306a639e2077c04519223bcc0288e8d04e2013c73a81291976112c226802b00260044007800d087a10ec32784a70ac619143ea882b0a2e331428985c70b7e1a8475d87830bd23b5c3e68bf91d66026c16c82d70f020ef40778c8d03060cec782833f076a1f1c3d2814f03da07ac11a87f90d511916007804500a23a340278e75025211340158011001a1f046568347069a3aec76b8bf90c8932b63d0814f03e232b2648c045009e39d40158c91092e32b62998f02892f027409481f1096e15940a787a1222220ac24b8c978b8e145a354c6a90d5a0f02648c045192212c477d4c91801a00440158045089a013c73a80511d1a003c1a38ebb069a3b5c5fc844b067e191404e87c10f8e1f543cb80cb03d21f34759864905b20ef420846459d960d3476b83471d760cfc65e8cbf076a3c1434d8644991b187430d8e9f00c63bb2322c63f0c8a175c30b833b07921c6a5fcc2e91d661fa632887e897ef186c235478385da1e0a26ac4d509ae11ac7404b4188da39aa426c34f05da0a2a3f4c3c505c51f5e1a881ef22551f3632886688f7b0c0494343b58be20a2c143834705823aec7658e9f07220ed42eb82ba8f070d340f791230515129632784a48e2f196c25345c1838206c4129459387220aea296c7cd0f050ed619f833907223b2a1b3c39106710c563d3814c85cb1bdc95542d5807a0a2a153c53f084a0b0415f83b1076606dc38b8cb6842b027c05082d5007a17dc2e08215054e333c6608cd7195a0d1c093828b0f821f1c3e487e70f4a053c0f98bf919d60c9429686ad19cd0a9e17282a706820d1c68342a785ca17dc01e82a71a0e2fdc09387c10f8e20ac3d28813029e111c29385351bbe164c6f042a7807a17dc5fb87c70f4a1f043ea87c905ca0a9c97d8cfd05ce0efc8b6884c854f1f9c21a8427024e053c0f985350a4e38bc356832506460efc1fa83e91b1e0a9c60042e58bee00f46808d9d069a2fdc3e387a50fd207cc29a8daa842b17dc01e8385062a2d0410a8d9d192236cc5fb87c70f8a1e944328d9d1a020d9c1728da922561a8c3de42e59b3a340417281f30a4636aa172cd9d1a0208f4122815105ca2b8c291821e85cb066c21283eb05c90d9e2118b9c85cb35d436642158bee00f421a8423042a348c6f4812717ee1f043e387c90f4a053c1728c0b0802304a172c1e906ce0efc1728d96842b14fc2118425084e0ed468392fb042a33f21dac6a50bee00f421281270fae2fdc3e387c50f4a21940a686c903361bec1da8db68faf049c35285f7007a1f5c5fb4b41862a17dc01e8ccf1982) (ReplayFast.packedGroup 6 0x38e42928e35099e38a42d585af0946386c2b285ab0b5e13cc633423580ba380411a81491c2233c42d6823f048e16ac2d785330a4a14ec71c8e351a4208740f887891c361594586845316251e262d585af098612842e693188b9316ac2d784d70aca2c3211ac05d1c0232e42998e3919e2094411f82470b5e14ec690821d03e238a408f810b09e62802084c7890f0d017602e8c651ba1017672085f3088e2044432805d0d46042411a87950d9116fe13087730b6a159e8d5870486eb131c2894109821208d637d8009033632b2084cd211c82017435181090be6111c4088865102a1e6436385bf0b5616bc2b285951c36143c28984cb0c9e12a46ca8cf101320dd4065405d821239042f984471022219440687e7102a002464285ad0b5638d422191671b62298435287a70be610d41a5880b024e1b2c3648255039608d419283230b2a159c1fa817b1086211c3f787fb0f764abc02e923e821339042f984471022219440a87a70b5a16ac0848e350886459c6d886a50a4638e42948d210696202c2cd86ca821339042f98447101a20ac35185170252348408485371c7116fe71c85371a4104ae0be82610ede47242da4109801239042f9844710222194351880d1056144428b81291a4204ac090800702fa212c40a8799033632142df80790082172419f8173034607a43d4859f0e6e1ce413092291bce1e341098cf1021203122e4c0090d961b2439b8261223916fe65c85f3088e203441586a30a2e04a4004851102fa20442df8737001209840d087ab10a611fc2dc45bf90ca17cc0cd85ad0d8e125e37d856088b701ac8b9429780b21e020a4c5ad0b5e1162004c149001214e4700400982920024678845b1c36149c29e85351c6a348471c8129007612cc2b28297088e16fc2fb85171a9e20cc14787a7067e053214bc1490a4e38d422d8e1b0a6a38e42b2853d1a4200ec09482970abe203440a882b0f4e145c0a686a1067e46120a4c1491c7214cc700845b1c362a5424b452f8b964cc224bc1491c72002467884d10b5617240f485a882930024678849702923804301911e8293162422d8e1b052e11142598148892f16240048cf1052e12ac2678149997a380472085ad0b5634842a1803b225a110c8b388151b621e9c093834b0299002600481490a4e38d20a4c5350a7214f471c845b1c36159414b80b7048e480c7008037013a10e441685ad0b5616bc69081f10252245458681490f42114c3c08e1100aa11a2004c009092e38e2295c4b5088d125e29b8e410b5a16ac6908033092e2aac22191670a5614bc6d88e01024e0c548964aab9c82348424b80331c6a04a42998e01225a20543d3814d0f2b0cfc1a991891a9d125e22d8e1b096238a2004ce4108b6386c04e84b7194e125c5588d2103e2032c3ca87990f2e1e8c40a87c7029200245554ab1994e2ac265ec1bb1ba1329e0198037197a348224bce41092e2ac629d8ab10a5238d2558ce411c0217cc65d880d1056444422d8e1b096e027414b882d0d4615942498517198a04846d8816903762ac42298e10956309342d687630b5e470423383a50bae0ce224bc589016e116c70d85ad047e091c2d58d21043a2ac4700843d1786353c17683531bce125c71a91671b6205e41de8412956307c422d8e1b096e22048968db1102a332c3d38e3502520522556c107061d2aae22d8e1b096e00cc0f8912d02a221ac700833f052a353a547c447244a0b52530c5291a4123ce2ee8520862b0c5440a450f8b5616bc059865b09510dd617582e91bce0dd46a7445b8a26130c7148e0108e233047084297852e14dc69085351c82148c71a81290a66380401d850f095644b440a87a7029a0d4c6a78dd108b6172420387431bcd23be00b80dc8a5f16b42d591670a5e36c41a58d208a1f0a5c2d585a903d2143c2e4c5370a66148c29a8d211c0238d4720803b225a04a4556450f8b560a5c2d481e90b5a14dc29985230a6a34847008e351c8200ec28985f302521a8c0a48e1b0f4a12d443a8cf10432379c2b083512669116e71485af09e62aaa14bc23f048e16ac2d78e3903060a5c5588aab0b162a9c2e4821d01b227d427d8e28852f38e428782971c7216ac0c18dd1047e091c22d8de7043e10141b98ca688b738e42d58183047e091c22d821d0b9314f414b445b9c7216ac0c18dd1052e0db422d8d4f0c022a3c1098d21068e36c435987190db5116e11f82470b920a3c10e42979c7216ac0c18e41052e34846668a8f199e084c67885c91a9e0d246d8845b05d236541e2840e88b738e422d850f8b1a16ac53f445b852e348471c85ab0306333c1098cf1199a2a3c72081e9105a16bc55888ef11e62aac2c5815b19a2353c1a480351b62332c71a850f0aca386c669833b0bae17742548099002e02cc8b98d951c220ba4980845b14c1334e71c8ccd151e39046688d4f069236c414b8d210b56060c667821319e20f1454282e91b29334614b8d21239e3742667ce39199a2a3c14b8d211c8237446f3834f239e353a666c2971a4238e42d5816f03050a5e7208e390b56060c0f48dd1047e091c0a1821f052e0cfc1aa83691b62353c09386a5007217d40a387a10f4a1f9c43a83230d920e246cd4297847e38e42d58183048e050c10e8e41151e0d4c1a58d4f1b620a5c66586090a85332e2d685ab0fb133062d685ab0b5e)) (q (ReplayFast.packedGroup 6 0x1bfe308861318f618ac307860b190a184430986ff0a72210a37fc5bb0c220d441a98cef0b8516ee30886130c1618ac65e86c7021232146b485c5192616ec307c53b019517160e18045108d16ee3088613195a210c363810918fe183c30685bb0b8a00bc3ca85c319ce1f043e387c510561e9443286ff0a4a32ea37fc1290a2a053428b86c90d9605f437f872510c11e5630886130d8e04242928cbb0c26184465e86c70212182c6428cef195a210c2dd8ceb0a661e52677cddb06d20a52675c1f30e7208d2673c2c50511334e1c483911b46049c1914c819ad2070c021884698ff16b42d78c81238231fa668d2f10511333e6b48ccd80d2164a662cddb23823582661cda32382356265ec6130c2231ea65dc5ad0b5e35cc8e08e0a997318ac5304cb7807e024a656c5390d8e0422653c60b194e06e46498c8509063822649c5ad0b5e32a48e08c92994f14f43158c8d8eaa16b43b18c8c9913032c19f8c7b190a35a41c892e0990b16b42d7846698f716b42d78dbf23823572632c2c522411aa62d685af0d512c6626885a896270b041628c928b8716b42d785c2961b02a41704ab18ca204c2555c21302592a5608c808c88bb117466d4a618a7a032a48ac1b70232469a436c1190f7f070c046404b8c06012c98947b78b5616bc05584a88f2306843d790f88e6f1e4458c46fd805a1bf48d28cc2805b16ac2d7802d0132193c254800f0f6e144c26187368f6f464c67c474d8f6e1d323c8c58f18f50266004802d0a1e144c261809905d21b1c6c34099805a144c26180090d8e37d42d5802d0b5e193c25480990a26130c01a80090be2343443687970f8e0a1c3c882c1194a1efc6b2486d895600d428380c6905b04cc0b9481d829234f2408c61300b20b0c15447918be244da096c36b082d00b6016853702591e2632882e28e6f00243638d390dfb01348c946c7890211cc23e8e09029232ba2e1c6130c22144669491c11a791256133877b23a610c2096c02d001204b429984731a19124e0e18560825b00b4687812d1a1a180c26683638b5a16bc6bc8468825b04b4004418181ce21442da402d805a032a096cd0f0292120464540cb8012345c23b8d0f0292120c645402d8a7620b406580090a5200b421a85ef006e12fc09681811c2e387c3518447101a124c42e827104ee35041b18da4892716b42d786130c2235ac8e08e06830312fc01b80090bde027424984810301124e25f80370c8a20742234181801217bc2948cb30292111c705880d2222125426b8e22825b20b4065802d001214a40968481196605242398e0a825b20b4065802d001204b40c0848119550606065812d105a00b4004814908e6381a096c82d019600b425f8037001217bc223880d10561f2c2e385c3016e1d542d6823f048e1d8c32485650f12145c0028121025a36646da83631aa6120465f8041037215843908359109605cc6bf822105820aac1e28389066904b62e380cb105a00b425f8037001217bc223880d1056159428b851103020484888809d09261e24324881110ca20543cc86470dfa04b436387390f22120464c8ca1192a1cdc1e2800f05c51e463c88008825b04b43c8c1bb0902327237ec09d016e16ac03c804103721cdc37e84d3154a4a6c0d184d70f5220d42a447378d8e1b2439b833f02e607a4062849789f603b4088412d8b5a125a016c02d1be104262d685af0c26184405ccd65238237b2016ce050a5237e435180090bda12dc04e87550ec62454390802d1bda11ec3088ca510963594139806301723684084803510da34e205cc84b1aca09cc02081bb013a02dc11f824702660d640b981e9044202e42e7812d066a1e448f680351a7104b621c83bd078a49340964791871202548f681071a72031416087910f960aaa05cc13306b235941398439049a16b43b180b9077a0f14884812d9b0e34e417487da805b06ec2948df90aca027405b824d0b5a08fc12387630b5616bc8e0846708d235942e585d7001a015400c806b04e6329401682c3021236841ac80b902e608848b783c5165a34e41748d86821310e43c4812d021124562d68561037636f2436c0412219212e02081b7108f01a404948438b5a16bc6bf91c11c2504d62d685ab026920ce099833a905b002429d8dfd08fa38923fdccb5029238321b1c60506c51e562d685af0c261844251cd77238238321bbc6510cc50d963bb886c819702dc004823f048e14f468e8d13043a12dc04e879506ca0ddc2988d0d0bde00dc65d880d102a1e6406581f5094634221bbcd1d016e08fc123821d1a3215942d58ad717dd0d9604e84b7067e0ddc415836519f217c401a87fb0f8e1e5c40980cb088e07d46868d090a620d8468c87891a050d961bb882b06ca340c3c485271a310dde19f809d096e1e443e087fb19f20ddc68481f5019600dc29c8d0c8ff717c401a828a8f2b14f43ca87fb06da34123fdc0b7047e091c10e84170f2b180468482eb05da33fc67c82910ca218043ae824706ca0f7498782e28f13159466244a39056444420a85271a3215943228cc50c92340c1e28cfe85ab17dc16a405d8c9e12a2004c05d0012066c2d685610e32374211ac6a3196e44aa02ec2351c0201742558513152a386a11ace2900ba12ac11a8cf10962322211ac05d095616ac2d784a31c3612bc2998e3880bb017470082350a66) (ReplayFast.packedGroup 6 0x2d62408c2f510213566035846a9aaf1a9409383249aa32dac2048ab89a9f07c45594d4996662acc2008b249a8f005c1704d41815e0b822c8c7710b211f6e21c87da8a5700ec29542d386920b4a69fc58d254d1d1e27b87469a7700e46b34d2d84b64ada695c25d244d34a6283922a911f4b7c4474c6588fe3192547c13b151d218612d886099cf17c46734d23823249ea1b9c0370a550a9e1b982a68faf00cc3eb4d21884235b268fc0f124a9346e27a91e486f70dbc1bd486d8dee21b268cc3f52589344612c92469a13096c92048698b4a21a2435c27110d5341e02188889a03050c37e4cff81f244ea67ec2d71af52626279898899f733ec67e89b507d2247a67ec3eb0802241a67dc9ab13960fd44854cf388ee11f47f84cf184fe09f4677c40f082e33ae0ec83e0907717dc41d4cd38bf61c548d8438d8dc60e322c1c1db0b05293e28384f3149d333e04392a4999b333424184771dcd333686f84791df9147e395851e998b01cc2344cc3848208e410e451f83b6147c2d28582997b141c28284f314a132ee30f846a997301bc1294a4989fa141c2798a48994f141c28284fd149531ee13580f504a52a9e65c8aa718f611ec6534aa799722a9c76d84771dbd32e665d8c7b1972329a65dcaa71db132e663d8483217d32b680284791ff5329e63290cc98f711fc63d4c9788e611f47fc4c93992611cc23890ec9927438423e90dc9913184c1544c85990a0d1c1a99076990b3eac1a48f7e990332041a483471f4932067be835320e131fe63f907906a63e0263fc349068e3eb263dc48108ea436a632c48308f2430a553caa71df211cc7724aa788fa11c47754a95890211d481947578a7e0b046e7437b86f645bc2ff8756951f091c12288e5a4a20cea471c5af01f2094a43cc25f034121b629392aa90c3163c2da484391c623942f446838d0617a220dc77b083515ce0588573094d20ee01e8a8e8fab02a417145918b221c948db92951126089c93247b784d603648b44795830e07123c1c25b03ed1bfe13284fb25811af63b992a0846b00e41a982348d5b0d4c1a58d2e8d53163455340df8252037a324c03922460a22322c6450a72023423b8df48c8b11cc0464611998e07c46a546078c0e0dc414845e78bba198a250c03f0941171e3038371220d145e3b992b28a230db41dd44a180d22a521b1c30105b90c8e2b28c970c890b5e04684771add06762618512826b007c00880dc824309c4435917710f10266303845a811b02342f688430bde14e405c408d811a324c3158121026a1bf401785ad0b5e0674304805105ae210c2998525197631ec1b191c11aee0c8c04c8369220d0d8e7068cef06470d4467542d78a72067605c808d0902324a09ac5ad0b5e1442090c62b0242032c09a8529197504d63158121005a1aa4065808d192600c42f88271021210ec09a88430d4606746b482d710ba1f046738c650f2a1bfc2eb8c8885af191c3db86491c0d0676090862b005a1aa40468c93090202e430184cf06c504d60908cb8817316b42d780b8824304840468c9300620b142f885ad0b5e04d414487c10f8e1f143f3882b0f4a219497b814f05ae31ec0ce91c109421bfc1918cbb090214946f643238d5a0c8c28a92bb0dca20ea250c5af0b5a47040468c9319960e4465d85e7090237b429c884309421b2c28b85950a663832090c129024e048465d86bd0dfd0b5e6b4843f011a324c16280310be20a243e288650b5a4bdc63d819b0ac21bec38c884309421b2209ac33f06a60d1c4218c7b0dfe1acc38c9184813316b42d78cc4811b05246b48069011a16ec354408d813218ac0168143016e05240468ddb05ae17542e5823f048e19a420b85a7043902660a48135011a376c1b68c7a811b052416b85cb011a1aa404c845b1a79026616b85d70c5617c404c408d829235a4034813505ae175c2ea85cb0c5600fc8a481191a7a02342f8819b1ad22984098803902420d346c582e7230d026604c812100721e0a090c5ad0b5604840948521197504d616b85d9108612840a48134894316b42d586a30d4a32ec8b386fe826b171c69e82711ad2210c2f682d70bae1754084862b0c22128401680cb0d5204d43db8cbb1c0e10ec42e86498c9204c46c544a198f635a403488430b8e34f430887e706a6334c15a85ed05ae175408483011b1612842e28dec894300e413885ab0b5e10d442e86491c0e1edc25086a909560ba4223922510d518462f687c110e2184401c8353051218d4364479586921bfc63d839121ed1846315802d0d52032c6b4891518f5171e16b85cb08b7010c14942d785ae1bfc4308c7a85af116c6b48069049a1d8c18c82d707460aea027c7e704ee21741928647009d0b5e22d8d69232a483c16b8c811a79170e0e180928b7700fc08c809085af16ec01c83470be20bd46b485c30d520c046c582e901360a2c3e087d50fce0b5c2e38cd28b8700fc6b4806910d916ee6b4862b005a032c48a86a8821318ac30586130c2216ec0848c9308b61e5437e80cb0b86321437f834918fd3216315860b0c2618440848c9308b61e540658861194d31fe29e884290c3116c66747958c2618440848c930b760cfc3058d6910c2170c8f6910f0b9e210c1a58c7b0f2a1bfa430c3470dfe333463d47959ad20e4419c80190b251bfe2d685af1985042637f84810211)))) (q (q (q (ReplayFast.packedGroup 6 0x3914932c2eb1ced402672382e91d1d391e72382c11cb13c3e78c82c31e1d3ee680482c31f71498e0c391b2a44f489c1dc500b8be6402a92ac387244f0e441c24e91a03e39ec7488ec8a03f407c7d982c31fc5407e16282bf203d1886310915c9d631884184915c9d230b047484e8f9d620b0474750298d461b2a749d0291daa39f41608e92a05340a47f682c31f6940a615f82c52051185e30b90378bf218fa808d14d1649401680d8fdf057e3b0a753c3b906aa39aa74ccea71d313ede8438ec3090242627cecf9d08fe39ca7d7cfb705860b147d74fb79f920afc8084ea79d4e0b0c1628fb69d4f401415f90369cf339e47538eb108fa3ab273cce790906489a927d24f1daa3b3423e8ed0a49f493c24184812149493e854847f21693aae7558560a49b3abc23e8477210947e61f483fd177931063ba91f908612f061f88c4095eb2f0456c83e715e94906009802101c931562828c54a47f1de42185237824e0b4a03fc07f034948ae3bc8690a3eb47d48a2522788fe4152910c4d1023d487e24c84e48d1f1de4347886f23e52f061fe83e91781481e06880d722091f0e17487c2847308e4124811e8a37146c2b0520193f6291a8fdc4f3145947e60518702a3ef05bc11149fd82de436a44dc76b113527ee4fd89fd07ea28e24fdc3eb080227ea8f6c34d1f552bfe2c68afea0bb3e1482e83471fb147ae439873aa3cb1dcc37080cca3a705848cb51c784ca1dcc28380cc94ab13cc52a51c3844214dc10d49cf89e613f44e751ab88e63202771c59b1dc531361f48c4ca34f41dc1a09006a30f3fa48318349216d45de9998586a2e703e42724db18eea36c28b6c0f500ed459e133825b04c2297a622c61f08cd2c066308b0107ea311262ecb050b1e31728acc0a7014a094a082c00d001e0412508c4f31421455609d83c706694526037846aa277104c1be46558caa0b8289bc0af04a505560c3815500512ff62798bfca26307fc0725127801a005c0724c4f89fa13cc6275123937213bc4de45998b324532890d2b921f6477260fc5970b1a307a88dc58f0396449a696c443259627920c0c59b030234b26d4c17b0dc636a2887c5890a85398e27984530b7247ac90f4a218a0e2882413c0f109e6209a649cc931cc505560aa81c4959b099427d85b883ef05141fc825521f2200c40387ab0f6a07da4b3c443087e0b944b343e587ca2b241f48b9c87cb0fe41f28acca21b0e8c1d0819322b935061ed8d4107b938061f58bae8f7338043dc510ba52e1b1441850f5a38e16d286fc64b0cc5436e2d3822283ef07dc0d050c58c961992341c6870d05430e56c840117e5067e8e3819ea17f101c567503383ca104a4abc443087e259c17289569bd337a443d4ffd919a233c2f4497192de25c42f44fd586520e8a7e8cffb08ea3fd2383c62f0c6a2cba381c7070e8a1c0a7c0c0d91efb076c10e4f6d8dc6032418d80cd10f608a43f6838c944313cc5104f69815a0b82635c4fd09e631aa667c17b199d3bae0788827830a209a774c17d1bc12a8e27e84f315453b9e1ff842c9dc747ec8ee4ed990fe21cc362873c904f114c37288269d433a842b04ed7952a40c2759c76f24512f5627e84f317a93abe84c908b08e6421a755c5250aad324e64990d308ee4312245c63509153a8628c82e49d3f1dcc2dc4e8d864e44ba73cd05b09024142735c197074d377e12a876b0b3647ec2264c7f98fe377c735900a990b32148038f6b06963f4a39ec73d0e921c02738ce531eb212047a24e6b86960d4c7ea4e6788e23fd2413c82709bd346e64b9004907b44e40d2483988024532414c50d0286150a3d8c17b08a61b942a48839107a20a43d88d1b04560692731cc93219d325e64b8ff29cc305ec9144e5f84820e9a720c17b071938fe1fb8d8e9c771ddc2d84ddf98fe3db2640cc811bbd38e6240847b1fe138de7428ff30902401271ac4f31b1d38ce01e8446825f04bc0cc4e2f8ef648a2715c7770a0a48a2714c5190ac11e562e985d10f29389e3b981a522361c02711c1970749388601e82889c3713dc6124e17a10e3b0c23a908a9c231fb41c74dab827636aa707c5a724051f0e01a87c325d9381e01a80010f871f0c1434bab83962eac8db474d8e3e190a0fec3c5070507ee0fd822703f9069e3a68d2c8347069c11481a283ef08b40fb4e018fde0e326fdc3c5082537be2b085230aad37a63f692ba9bcf1dd46f0c25f2441377e7fe8f6906963f426edc0670aad374e1b4889e9ba31dcc0664dcb83ca0f826e3c07522b931562798c549b670db438c83ba9b2b01c46ca4d7d8eea097c6be4a5194a213bc5254db19b6243e26bfce851afe3fca6d8c0a30e0910560f281db082936be039855108d936ae1e3833a9b531eac3f7887f071a06841a587009b4f1dac36287009b4b003c00b80929b47097c2798d6a9b3b01a403383a69b331dcc6cbc2610b7123be00688ee9ad3011c6b44d95872e0aea6c7c2671ad5362e053820301c9360600791309aff11d47fc4d7da55e4b6487c4d7b87960b8a6bac4530a9135ce09983389adf08640714d6d825e05ca6b5c77b23ed35a61098173003e03722b3c1390a4103362b385b881931b8c3824001819a00040644bf780d62fda1f7c3ef07f60f945e243ef97760fbc5e94d67964a2ccc1f58b229acb02a40704d6184d6086a6aecb6b07e6) (ReplayFast.packedGroup 6 0x1a6c31f40c7813a10e4251803500c609c4143860b0f821f1c6fe87810f2e0b5c68e802d0bfa191c06384ab227d0f161e284a38b5a16bc02c805b09450f1667683c50a1e38642588e248a1f12ac28943c599da1e1470c850f1b22026c3058dfd0a6238c421d83c48f0b33b421c809d0c1637f41e2c78505ae0f123c2c03500c609c43c28793018e191e0858e2480c7018c30ac5411bf9182e2d685af090211d400493531c1915062d78e250d8e11c423f80091c1a2fdc65a43c58a823472031c53900c63644174813119d90d8e01f811921f504c67128ed90b5a16bc238847f1c1a116465a40639c7a4d642fa850f1c32378c9ad82d700720d4c0988ced013a19440318dfd06e6203440a87e70f920d8c144888d1aee2454160800880c719441a9803905ae143c70c843926b217d4138824d0b5a1d8c2d780630f820a243058d772382223418087bd1c1a0f141b180170fd60ad43c583a300b6171465a460b858200243a68dcc80c7143c70c84390fce1e041b1888d1aee018c02c87fa86c70ef41e283251b5904c671e935b06a60b5c6f1850f1c3210e49ac85f50152191c6d681310fce013c192860b0c2a0ef41b18d76826302a41a980390bea1e843e082892266348c0988d76a26717d41a980390f820a243d08647015209343b185d50b9a348c6bb8301241e0adc65a83a3058a002438f91b09a4700e416b82bf196a44cc691464781520d4c01c850f1c3210e49ac85f504e2332c1e28e3105c60b7432385d5060235dc30a885d0f421f04895828903d20afc9ae46158b5a16bc30a84671c194d6e6f18d1d0ca24d6c00485f90d3619949af850f0a76134a668c5f519a240a29afc0a90426133c6918e251bfa11fc65a535b8c5600b49ad8ceca6bb348c65a4de39bc60bb46768651122a00249adc6c71db3012c6fe49158bf21a6c33142d78252049c76c415180120b141608dcd196a054416b8e3d26b224541a986350d69245668e802d122a33b29acc6a50d463b666d68ccb1c6110b63b8842d10063b6440051538c06454a0efc1df02814d5e6e381030c714d562cd825b18611b563bd8b5e8d9f1b5436785e88f67096c3d953538c36119a9a3c1e3268d4d3e34e934ea6a3174c334534f8c0219829a6c6010cd14d2e0f2873307b94cc6220860126614d2608c84d2a68f077c014534584d645a29a1c64f094d28c627184e50eb628c29a0c0d909a548760f2921ca67f1cac39785e8a67719fc433533981f213a299ac5590c814cce01b8446a663193c2f4532b86d20a3a994c6970ed14c7e0e18042a63b01ac04952d7808a4b5a71dc0471c754c5605580e086431a941a483208087010c04953138c064c62988c0a50156219a936c68d020e0c5a8bfc4cf01c538ee1098e3a8f7319fc8bf92868247049409181270f7143ee03480909fa3109437687688e2f02cc38b463980ea49b231bc6390c6e17a27bdc6eb0e413d9e7b3835306923dea71cd0fb1c723f42979ca090106299a936c62708d543ee7458e7f08e63a024f7c087010a27ba7e7c3cd24d93d9e7b3834b1f9d1ae62ea85cd0c811ad62fa92f28d631ae435a87688d5f43ec1e142578d621abc3b441f984ae102405e81f882db056c0b691be85ff03c417f47798ef2099c28291f4a61f1ba437385e88fab19443ea530d8dc21c12985c3af0c850eb61d692109c57020495287af8f5e4512683c0871c55203e683811e8b3f44b4407859ea613119c62293018c461da25a6c62f16994bfe13d830aa5ef1a241855245a48a0e9a037c06f08d1098e13190f8a5e3062c0e252b7a56e3ea2977c5df0ba2198a971c0a308554b860b1821ea5b3172c2ea86628ad72e742b58baca5af01ac048528b84ae102405e8baaa23318d488c47f58c9a198a3f1c26723e90bf61f382cf0ef219d43f182fd045608bc94547e38fc61f843fa87ff0786089c8f941518c8a00220a5c5f702524be2001c1510006052a67bc4c319ed1d3634d874ca5a7186c31f52c59ab60a1295dc3eb156d4ade7cc84731f412d6655c8b6b07ea2d62630c7770ede3182926c26d02c24b1c10d4eaf9d5e49348448471211d08d62fa82349fab1bc47ea4ce78062339a711c6f71c45371e3138dc6a4b7109c92d5231984e48c26edc06b1bb51a56345867f0621185e34a8616a037426480d82c11fbd427e3b985b4833f09840cf50219e6a410c1748fdea03b40841608fe49fc3407484f82c11fc14ace008801901254aae16487d1100547e65e38ad1a3f22b4291fc50509fa13cc63451db8026006c0494cbb80d632ea86bc77b16d143367f68f3f05d2413285ec68909a540e62ac83b8a05f3c6c7e382eb1e2d408e81290231fd140ae238847d2159408e16090b49fe706943d78428909301a4310480f9092203a7a8c4b31ea13c9617490489e370bb41738f1b05823caa789cf1305ce0bb47924fe7a17a40ac1608fee818b408c7f382c12151001e0f8814f000e03127dccff3205e0b048664e3b8156132c0724ccd999a439c86b847b1de91e3e3bb878f1c753a6e74d8fb9058a0afc81c46918eee476c348486f90de48fa20dc41b16bd4aa6136811ea54f21bc8f952a184ce096c55c522b810e06921dac25f07693f0e2ac846690df21bc9154f139f860bac7894f1b85da0b9c78d529585ce392274dce9b1d120b047804f219e320afc7905009a012)) (q (ReplayFast.packedGroup 6 0x257e2cd858d1231161e21f84430dc61b844ca82e5137d13c6278876f139913c645c8ced137a342c4dc84f10b0e1624132895f130e16da4afc8b91a1626e4060895e9a1734dc2c3c8b919da26f427d8586930f215433592608b0f099421e844312be27343b78d0b10a221cc2c3890d1946270c2c68725236e1cec20286bf130e05bc2a145878b36161a685cd092582342a69bcced137a22e427d858912be27342c38d238b4e24322c3c2650ede16dc42880e70882110c20481f925164ac40e389c30e46161a68ec3f523b933b63458cec9a2b26b4392921d1385342e4e18ca312191d1e2298747243533b621f8441020613aa66cc43f088219fc2754cb58cfe138a651c1db184d320e0819114989709a40b0821e980f0c9c14245018a021a420fec1fd070d2fde1349292977b09a47be4baf8022003c10381e697572eac1a7881297572eac7b783451ec12eae1a183511fad2e762638866882b10541e7917c97232ce41d24b8f957649bc5bb4b8d864e0eea59cc6230dee3322031c6e300c52cde1f591dc966b188c3758cc8960315dc2a14af58cfe32ea1e2cf670789192e325864d0ed12ba60bd92a4956f49bc4fb4a91964a2acc9378b3293db2bd4580483d8b9a4c5a372c6e502fa20f490b495b82fa069489c8546876f1bac37b83b692ab132c8ad494f8be617bc85043258d4a0c924a5c0f92675249679d88df9e4a3fa246ec2651d3d22364468a07010e27b2446c0850106299243bc6f71cd50f161e28ff68f0b18bc3c2484d8bfe45ba424c6570ae2129a32dc0b30cb60b82420c349069e0d4c7bc481390260d1c1a6906690273e5c1a08f82901f16545d547fb8cfe118427447bd8bae173c32047bb8b5a495a3c9d25106791e36183915c8f170f1c19e422b8bea2132089c26b043d0436086822b02251e163bb85051ed91db620f817b0f751b2e12083dc8c8f1dc40e585951a2918f62c5848f0c790ca637883a5074e0ca41dd463d8b6e21042b446158eda4772305c2b7056a17546a342dd85ba02b489b4609853644622c8c8df11ba00a22a0c1a304be49da298c76110920e92296d0a9214a11dc851412f825e094a287c5e126a110ee02e84d2886f10dc5ef83eb177910de1ff83e718950f161408f6720da0d1c7cf437b8bee17c484442d78bde402a153c48f0b210a962ea85cd0c790a7e2ed85d30c790a762ef85d10cc10a1e13e92fe850b1bb41d1424fa4be086a0f5c0510c12113a0cec52d055105461608d3a8143054469b842503d6067412780a1231e00d414f8d0b050e367c9818353050a2e6a143c53f084a0d1c143829d17350a7e0a88d37014200d48c7819d049e07ac29f8423084a451c6cf8287053a2e6c1a48e031b760a9c590429d84e60c7418d829b054a253c9624287884a109c5c6831b171d02860ce824f03d605442118cd90142085497d8d9f1b0a0efc9828dd6833b05441bd819d0429093e0f58151078a367c1438cd9042a4bec1278d84850f0cfc0a88d37084e00d4143828b25d24c8a143c3c51b3e0a740938d0b050e0f146cf81eb049f0efc1278dd6853b1f040a88d37006a463c212829f12aa109c5c7853f04e61e0414e8b20853f0f146cf81eb02a234dc29f8427063a36ec16b8dd706d60db468582151c0600e48c7886b0f820a7c4a5829b12490a7e29f8273084e1e04152829f16390b5e16b81ea878b0f1468583591b750f16212833f050a2c840a88d370a7e109c1e2428582a234dc29f8427050a0f1616083110d3637fa142c42508464c6c6fb843b02a234dc29f80a1006a463c0948273084e0a143e08781054a2c720f5c1511a6e14fc1398423084a109c0f583c51a16085401c918f06f62e444ad829b054a10dc19f82850f821e0409381291b3e4c6c6fb443782a20f1410a837b1a1634dc2118b9d068e21da1e2c1eb0a7e108c213819d17220a6c591419d884606741bd8dd719b2084c127840c83d705442118425175e0dec050821503d6367a1bdc1511a6e02dc9838d6283d710942118baf033a375c0f5824f86d636ea0f5c42508462ebc0ce8dd702a234dc60383491b7616f4701419d82a234dc173828682a336ec8d2819d1b3e0dec68581eb06d2375c0a8823d048a336410d81ef049e0b5e1df8287a60e3612127c53f0846109455b829b15d107ae213830f113e0a3c8af419d952236ea0a8cdbb02a22a446cf415182a214fc211824f047a109c0ce81eb167106761438dbb0a7e093c11e842706360c3c0ce8dff05862cec59a8b1d06d20f9c6eb42878a7e093c11e8425084e2cdc0f5c2c3061e37fc0ced14b101d054638d8ca28263108c2128359066903361ea8a8e818f19e477540638ee618d414d80c9019a21ec1148e1080c31c6c08f405f8a8237f402f8bc31a95017e09886150b5e031c65a8ced006a018c02f815117ee38340ce8e251c3216bc26b869b0a0a2f8a02fc3c51bfa017c0ce8e1880bf0f146fe805f0bea14e471e405f99da031c65a83c51bfa052470680610a72017c71e40618a76347202fd35900c600d414387c510ca1f1c3d2809d086e09c464182d706a61e2c97c814f0d961ad4030805f04aa07ac3c6884f11350f16676803500c617dc14387c710260dcc70c850f088d031e0638e190c1606746fe40c7878a38f42fa8ced006a018c0638151057e35dc30e85310c1637f2298c5fd0947) (ReplayFast.packedGroup 6 0x1582017c2610ede10cc21e843f0886015c2a185890b6a214c427887f005e20fc57481a5120a228c0ba822d046605f40bb85a70b4626744cb89a10aae1c948f391d90dba217c248812b0e021c1430685150d864b4202bc14302de06840bd8904805f09843b7833f086610f422187ef00ae04ac03d817b0dc6390406492af03421c0413b81270bda0b0c3098059028600bc89585430f4216243e587e710ba16d46448297109e19dc96d407b8ede015c0958837067e10f4221890502de150c2c485a70b46265c4d0807b025200bc0a787a110561454967847b261904ae35386c10e0101ee130876f0b6a213c41f843f0882110c0d0812b02ea08b44ce91e70aae123c3b08999010613ac07c88b080af1fbc130833f087a10fc2218057034205ec482816f1f3611d47d1405784c21dbc219843d0886050c01785430b1216d4427885b00ae04940a787a10fce073c28581d303a20a5c451807b0f010a5e3718e41064a1c020e7c4330882110c90e85a31212228448281cf052e4aba02bc83f0b1200bc220844323b2142c90e85a31212236c48292db0e0a39043b692af05f21834093805705860aa40a787a50f9d142e21e843f08862684064847b0902430220ec8f513d609843b9841d0b1216d442d880912d5107647a83ad13d60984278843d0886150c0a1816f1242472420e43ad887e110c0be817b075910763b98261087e110422188611b3227946968c270afe26dc51881c704821d64391841d13b2155c56684f913be230c4f4817d0dc20c3444c898289e310f422086bf0e7a23d44f582610ee613c42858ca313ca1af42da858b13a6134c06c92ef118635dc56689d889e31cf44f5877311ea098435f892109e216242da86bd90a621fc35e44f18ed613c44c1882511061af2412c77304c210fc220844310ae21844f28c270afe28c40e382410eb22764690855702fa277a35ec773087e110c35e476b8ee6098421f84430ed61af638086bd0dc60eb23b5c883110a215c404886121f234b41f489b68e7b1cf429a876b104a13c493788fa904b1cf429a876b0ede1afc2208443106215fc685818522ce466c429885110b621fc4398809117224744f08401104922e692388db0e0120c64188c271a161afc391897b117223ea47fc6e10dc6255a46dc43f08861b843718d3690631d6c39187590ede10fc2208443038e0904121855709d620c42cd88c7123a23fc489891104c210840be86e1113120c621f8759088609042ab87230d7e25ec0c2919b0802214c48e891310fe1af23b5c6bf0ed61dbc21f84410886166c4af88c7123a4874613857f04c224240e3824104861d64391875b083a13ac2ab8911122605f4370889911fe13c44188ee6913319e4658476b8ede1104221876b08122264463921d12191dae220844312f61c8c392857f13c224646ef88e88e7b1afc2e885df0ed61dbc65188db0b1a26a44f088e904c206141ff8ee71006200443f88730e79236e46d8995233606124cac76f10a2216c4398809132a09847738184932b328c4748725132a1cfa4b5d1450309236e651876f0bc617442ef85d91ffa236c4b549a9994616344b5499587fe06124bdd35518620984463490d9232236e13087250b6a47ac42848b98802061244cc40907e62422449c43d087e046455346478802191a431c7710855209639287710e7d142e2d3850a8f1f1344072476b8b4e19a239dc2470ed11b2e2fb8e208d2307641ec43738bee0dca2dbc271006a0274924458786720e24155450b8ba2177c33441818ede0602260c93d08a624e21d0c32707420e7c3ac86ca875b26a417289de830b06144e6429d84ca043a0c2c76f030a24342db829d0982328c4e1858d075a1cec2858892875b13c44bd84210b6e0eb414e84c1030a243465189c30b1a1a442c389c90ab226fc21e84430d7e150c0a181630256236a348c76f10c6142e42b85b08983142c260429d89820a744e38185121a10f42208d77137a13ec45c80d90b4e134a260c29d138e13046bb9122898326e414e89c7030a24342608ca3138611046bb92bf137913064dc8597053a271c278897b0d221dac05b8d77137a347c2478825104213023b5c5970ede16c42cb829d138e1dbc0c2890d0b6e13c44bd884f10a2208c4398d1f0e8226f41f18cd9048608ec8e14691830a24342d189c28a170614691429d853a1624285869109e225ec33a878e853b1a340c2890d1946270c2c6850b087a11049a0829c8d2310fc22084f91ac5142e278897b0cea22e4132850b0d2116de22084430e4e34520c2c3ad030a27243b5858709e225ec21084410886096c2cd85b5109e215c43192db1a290eb6278897b087e1104336867909c626f20c2c8990ede16dc4e18559137e13c44bd8421223605f40c288db132a1bb48dd83ac913313c44bd843f088203ac0788d63117116de2ac89bf0b361dbc2db84f112f6108421f8441088648742d089ad0afe309c0e4875b048613ac4de80f10abe226446d45b7853a10fc2208cb504b61dbc4dc859d09e225ec2208443137a448c2db884f10a2208c4398d1f1386487468e89ac9aef10fc2208cb49ac745cc4de44f1a5de0c342784d0b92be342c49048418b46328a409c8411025352e1cc82ba9a8f3c3c1628f209a771dcc2d84d37920a0b944894d0b8b1e27924c3ce4d252a3912339c67306c9))) (q (q (ReplayFast.packedGroup 6 0x272c1f989aa8c2725b44e283e71365183613f827d07b20f6c121875b050d178e13c827b0a2b351c7238e448a17040c345828689d7143c4c0860d12fe0eb4275840f0c2616940ed89790ee2142c2f190f9100e215c28a816f043a09ac95e88ae8c1b26042c6898112f2142c30646378b2a08da309c8fd130213ac20983ad12fe25e428585950c1b08dc2f1c26712f1145605b84eb0a1625e44c087710a2a23f42098259075a203c4bf451592f226043b885d30bc2198c26580b70a1603644578263100e1e7c930897d0cfe219c074850723e113ae4c0850b12f24a1440088730ef6145447e827f04fa166c17c84eb0e460f6a28ac50b129209e42e985e104f60c3c4c089150cc6143c34b80d912523a4c08b85d10a2a47345ce897f0b1a3faa28ac51509e625f22efc1db0875174613d85d91e3e0b0479f4515861e142c13c827b0ba23fa481281190a2a3b422ecc27b04fa0ba480782c120991746285894904f209f446f850b1e7516467928f3a8a2b0afc494450b929225e41ff89808a0309fc13c90bb1fd60d2483244f184fe09e4277c16907050eb60f283ac89d725dc47e898104b20fa4393923882bf0054136815f246a4b24067811e89bf0764207822289bb096c44d44db88a6208c41a84df0e9635d226cc01501de035492f44c18ee60322164c0ef00f20b22248c01502324932247c54b03d9115e3ae929288ab0f741ec86591619110e180831088831c243888768887f07b459c9210887b1ba43144433808a0242216c0150e5a1cc431b43c59e7642cc0f88f92875b09fc13e873307c10be62cd8740830b065c37b8dee80ff17e43304027804e3b3423d90a8804f11d42398ed4802b06143bc801480470aec74c401d878a46ac63f401580fe008c00e8015030a0be421f8cff004d0c96279841c804f10f4220841d092a273c2c49349004d01fe19288bd030a10fc220807f08390c960118015003a041c17cc091004f009c21e843f154e1c7c1924023804e157c011412b8cf2209a011c02302560be41d68433003a176415d830d085a115421f8cff088510b621e843f203211d480b42f98256009c38f801d0046176415d843d087e319417c8cff061a10b422a8939126224ac06385591279115604388d105362352221c0270ab21302216ced7152a11ec81642f991d6021c4a1412b885a115c4654023804e008c17c871f025510b60438083115910763bd87e280470be401183ad928623ac00e85d1087a176400a843f012618fc04383ad1d7d008e17c8023004e107415491bb19da467c21f844305ca10b422a808708af0214453441da33e10fc22182e50bc617442ef85d90492336421684571086229c47080850839115e0438455887a10fc192cebf064a3b02216d19f087e232c45684c10859008e17c8023087e33fc00e8015119e259c49389650126021c20e4023804e1bb43be843f08860b9417c80230d361c82219c43d087e421423f908a8047005400e8093237a10fc67f80270046177c21e8715061a0b848dd8e91098238e4449904105d23cca216c0831d8110762298ec0875b3b042398ec8864b11c4761407fa2e601fa17cc55f004d07de2cb81f685531bb41d242978ede16d213bc6e30e0107de59b91d72335074611386ae839f18d48e3412b803a10f400a843f0255073627c867280ff13cc28289d4805f20ac4389028804f009c4ba802f004e263c4f5807f11ea0eb42f185d10db610f422181850eea097c1fb90f90f22201c0a188570a8616248cd412b81262a9a013c02f025606140e7802711a6097c773880710ae466c2c6926f131621044804027805e04ac0c28771039a17442f186db03a223b494b880710ae009c48e884125062782013c027087a005422181e903ee05cc887423382fa21e20e8c77103a208cc9718da68467178c2e885df0bb210fc22186e10dc6210c17288d483a3097c21641cf8ee2178c2e885df0bb22544467897111fe442a095c02f025607360c283fb07fe2542095c12b030906760ec91c2825700bc2f185d10db6005488380270882110c095921d10820cec208819d21de49c421e84430376150a0ced279120104ae2f185d1005e1b6c21e8443229a162468581630a85043e33c8e62805f00bc03fc5d10bb2190421e843f00fe070c553407f887a10fc757407b8816308202bc4531dc900be20e802f0b361dbc12d85b510b620246888184805f10743b784f1004e0074011843d002a110c01788c702de150c2c485a70b461644474872500ae2384277848f0b62213c411883f1a3e479c468822f241223ac03d830d114d01ee3b785b110a2208488088ce80af33b4468842111da10fc22084430ac213f417285b111aa213c42a86e30cd6217c33684eb01d203e44538265021e0304467402f883a1dbc278843d087e11042218261005e24740b785430b12169c2d185b513a22784429884f0e4a1eac3f7882300ae277417289a500f6275c03f8cd909d6279c336850080ff10fc22182e5134a03e469588be80f713f4667817b114a0984219863d1a3e123c11781cd03a2136c26e845508ae1d2c1c7807f0339015e2a28560805f098420e876f09e210f421f8441088600bc3d487ab106a214c6cc85b50b12150c0b788db12be4874613857f14622424120875912224b6c2ab84d9259e244a017c41d09e210fc221802f05ca) (ReplayFast.packedGroup 6 0x238a2ecc5d303a607440fd863d0386115e0e981170ba609ac0d386410d86103c22b85d88d8709fc13c81610e2a0e0a320c1af03a518f613f91b90c8218f408b81af0d8519060d381ad075e103c2ec875d022e2fda31ec2790bb611dc2ae8cc91fb9174e0e981d101da09fc13c85d304f6176c320863d235a046408b81af0d7e1b0c31a89a305363eca361c0ed04f209ec13e80091f923eec5fb82cf0536264235fc27b04fa1a9c174900d05824112353cf1d05823cda31ec1c303a5185634b869d0c27091439d426384fe09ec1d982630bb1074e13585db046e074c077811f22d245242878aa7099a14ec10e43c384b60f0a0c0c25b0301073e37181ce8c1b03e45ce45e187c62eaa2ecccf1034d17461d58c068b8704043fd450182761e2a115c03504550b5e2fb82d689d7130c8a9448d89a235ba226c77b18c102a60548fce826304cc098441f802a0bd407691be800f00cc00343c38ede3b8a1c5c5a124610bf66798c9684eb09d43ed42f9883e1fc212ac25511350b263ba80c884c71d641d341fb83f608de2f0891483f709ec13c8e990d4e006c00985c283a7036428741d1834e0f8c0e8895d04ce4a14403885712e6256414b83ad0b1a25a20e8c95d077a069c1f1914d0b1209ac0d38973081e16342cb896912c205bc7c041cb81f2219a0e4c27f04f605ec0be892f10ee24ea0d3c0ed05ea0c3c0e581c9034e1b6c16480ed03a607ec16781d10cf107ee2cd890683a7166c48541d18db6072c0e482f70a1e069c31e82c901da1dc421587ff0fc21fcc63791e9135e4ae448741cb8392162431e86db059203b413c85e104fa072c16787271f82143c35792cd01b2071c79183c3122a17643f989350ffe10ba0e5c50f01da069c0e4858905ea1b0c0ed92cd061d072628782c903a6069c0e589ab039218f436d82790bc207447f582e9122a3cf485c84cf216611f485341d3834e072c4d581c90c7a1b6c13e904b0a1e07462d289b104ce08da0e5c63d059203b42f0827d059e412c28784cd208e412448a847d209907260d3863d0db60b2407681c91216241c16787270ee22cdc0e892388393072c0d3863d0db60b2407681d313560b3c0e492b90ff21fdc3f987b50fca222c0fc8615116a2714131838a83a70b2407686db1a221ffc3f088010fba1fcc95c81d310e6201c3da82f90c7a1b6c22686bf034e0b2413c8feb0a020ba40fd898485f3072c2d0850e84c703e48e6850e83a7072c0d3863d059203b42e985e118de26bc17886630a1e47a427541cb85921b6c31e81a7039603b44858917120e1c9416791df03a60bf43fc87f70fe6246c40d87e50ffe15a46378263091a252c48741cb834e18f436d82c901da072c4e089b10ee244820e5c1a70c7a1b6c16480ed0e4a072c17c89ab059e4ae43fc87f70fe61ed440d87e5111607e42b48615116a12344e2894b071731bc4dd42f98c7a184c36d42f78b360bda0d3c1a70db61dc413f827d07b20f6c39181d9075a18f417c8741112a202443142f98ee210ac400887305f20bde2c68916834f18344c985d104fe09f41ec81d9248202dc48586db075a27042ca860d1326071c1ed87230c7a03b4210827b09a24194825902707160bdc3b781a68ba318f416480ed04f2178413d8915126a0a6c2e88fb48c7b1b6c164827f04fa0ffc204863d0d22242a36dc2c904fe09f44e586db07ce0ff44da8691123d1b6e16480ed04f2178413e89470db60a6c4d3860d136a0b3c7e082c1122a413236dc9470db6230416482790bc209ec13e8fb5201e0ba478f8119122a3a4a36dc0ed05ea2ab235ecd5b19cd098e3b882631a2222a20fdc27f04f207ec226814325691abe07682f5061d0c6e99c843a85931af435780ed05ea179413f85d30bc209ec2ed895d12e6248c47c89590ee20fac133928510061ffc3d587d10fc219e4187826b0db614fc80982ff12c633fc07c90250dfe21dc4a9831b199e13f480a894d1ffa258441783af01b20b2431a896e8dff006c2ed846c8db71f84076827f003609ec2ed829b12a621dc36d8c6f12c611b467f46db84fe09ec076829b12a60bdc96d86dd074e05d40c5922b11991b0e4da858d13611b0613492e08d7b1abc0f48cfb12e609fc13c895d12b21dc468887270392166c40387ff10021ed43f988730f06346439f814306961afc1c2894c8d5f25cc13f827d07b2076447c86af08022572357c27f04fa0f640ec83ad12ba25a447c86738b2a184e12c82368c1b09fc13d827d07b60f643ac8e5e8a1705f43b786e11c4e4a9439c90f489d7241c05e88b2850f23248d6892e81db13ac35780ed050e1af427d88aa850f142c186893709f22502076c6af09d603b4455830d01ee0a1c4918935128219b43ad82670c1a24cc1f392a68c1b0eb43068673127e0f8c47b858f229d03b607686af126903b636084eb0d5e49b41de86bd01da1b0c30982651ad51b0e1de877b04f609f4340830b1246090c11d83e7229e47c42c480b7017a23dc110821d02de103a360c6af09d61b041f1860d12651b0627586af0d7a4a14403885712660eb449f86ff128d1af628589368d5f13ac33c830d0d5e1a6c353801b002609ec13c87bf1d311abe2758679061a142c28384f311751a9e13c827b203519e62e985e10cc519de0b7821c8ce709fc13e8cea8cc309fc13d827d0482090c922463d92ba)) (q (ReplayFast.packedGroup 6 0x114c55f4007890638b2002c0090582001430783530072207c14492f90f8a066c43285250b5a4cdc674400580120b0408484b30956162411f8247005a07c401a814306a608743248289000a049c09287c10f8e1f143e587a50f2e219464482ab0006001c21080eb04ba0be40918bf90d991ab600487fb0b121ef416086ad1c0a336c01681f102860d4c2a186491996208a356c7bd00121fec25984ab0b1216b42d58e33102a1f24365888119ea00b40a18c730d5922061a9802d08b91ef62c48d531a72331c01681431102150c6658d2e8c0f007c2904315940a163450140498c0e0124680824d0ec61ef41d3831506d221e218ac0491a021ef43ae824707ba162411f821f0dfa00242d683150ac2070c44988891bba120c650488983e622244f64893896616242d585af0cbe46945e18293001e10ea444c62f0c662b1218ac2470b1208fc680821f0ec609341d386fd19fa00242d5855f03062f0c18a8ddd08fa376218ac5af03e61b1c18a8e0509e61ce45884879a5ca0eca3dec5890b5a16ac3ec8357052a150a18acdd91c0a07cc39c8ac715da2c14161877b1cc1012638f8049109a0dc45e185890b5a16ac2a187bd0a420044444403ba25a00ec18a40498bfe12cc2c485ab0b5e0a54883800f009210ea431c6cb0bee4894719484185322c4c1618c8e9063120400446118c2233e22f9c5f3238a38ca412c65112291aa63e683e08967210435484b30b1208fc12385ab0b5e05bc10f887907c6218c6c746a9906212cc2d585af104a1aa42c68c6b1c7e21e2439c0870dc91aa62d584b310e61aa4636817d0b5e319c638876f09e648a40438b7090e7162411f824710e62102445c119083300fc20c809090e7058c10f83e3096616ac43c88731b1d21e6628858d18a521ce25985ab0b5e313c431cc6b0b1a38d4633485f96ee16345b8485b802e0242421c55f0c851aa63548aa4908312cc2d588411616163458348418b1e166c6384831896616ac413cc1f184520965ec858d17bd20863568d2519f20d2468146ad8d5a36d41a38d528a2717742e786648967144c41284af096637d42898825096e12bc4104825904a37c425c8e14904b385402584bd19c1016602c805b0119208e0938da09043012c6724809801a10623fdc5ed0be2354a2b8c57116011d5e3ab8d308ff314fc6f282c11a691b3e3b78d2885470a8c52e83eb14bd0e2e0ed838b08961b3a3fbc69d26511b5e32e865f07591b4636b86d107590d8619e833906c20b623f8c33d06720d5416c47ef817a49fa3f2c46d154d1f8e1a98f76850f07440fcc27f04f60a1a073c0e703f11f6e0e889228f2316940ed87908f9f17e433147bf80e632e23dac5e904391e7e38a821c8f2309ac8e8478f9fde0d2c7e6478b820200a23c1c2690482086c3c0c0cf01aa061a360c5a303b61b023b6cdc709ce18e23b5c1d112691d06053913082bf1d843a9872082a7054c0af473f8c3e4c02367c5a703b60e2c24c80db09a5005600a86ce8e7b005499f473b802a4d1a127c015049d05b600a816c8e4f00548b24715802a497a388c015261d1bfe00a924c8db7005493146c3802a481a0aac01502a91a0e00a86828d7f00549634685802a4b22339c01523c5191e00a91828c6f005434245e9802a49f22f1c015235d176600a9104830f00540c34191802a0642014c01500510eb600a85e885ef131c26a425982fa38ba11bc5a31779074607682f5061e006c12c81d1034e0f8c20583ad11f225cc4b4867312b907460d381d1082505e66568e8a81cb09fc13d83a92359006e35781a705ee07440bc825906da0dac00d85e5004a104c07283ad0ab614820bcc0ed05ee006c12c83a9046e05e414d8647038617620bcc1a705ee096411b836d06d6006c0cd81c301da09fc13c827b0bb2178c78382cf05d23ec47af81791f790bde076827904f60bdc14d8fb30d5e09e413d8637023208dc7484637846e1afa17bc01b04fe09ec8d682590c6e0bdc323c1a707c603b41678991134e102c1d68903133e19cc4c94637803609fc13d91ad04b2069c0768647059e0ba44c889a708160eb431b464784f609f4806827d058208dc822463d8ab61be200dc237003518de4c989030c8e267a0fdc0ed05ea09fc13d85db04fa07ea17bc27904fa3efa12cc0ed05ea0c3c0e882f6803703b417a801b00260c3c0e882f704b2024c2ecc27b04fa09e42e9cfaf1d1e39da17bc417034d096607682f5034e0c3c0e88413034e176412c836b1b66174c2f28025075a1484072c0ed05ea0c3c0e88021002603943c784cf0a85096600d801304b20ba404985e284b3176407682cf05ea0c3c18881d10ba609e413d91db0d2e08e407782590c7a0eb42878637099a3a6c17b891f0b1e278a31bc27b04fe09f41f08759074e09e428783ad01da006c2ed863713962704485859513263a6c14d860d1f7611bc17e463d8826069a31bc1a707c609fc13d827d07c21d641d383b90df618f4043864084b3069c1f188d7118a23641d6825911e218dc473464184be3fca31ec17b02fa276c1d5899a8bb3006c13c827b002617622e9c27b003609e400985d30bb3024c74845d384f609fc22bc877207107ee1cf910d04821d641f041d390ee0ee20e8c1d323b6074c08c85d303a607440fd85d9050618f422b86be8c7b09ac0d381ad075e103c4c4842303b2) (q (ReplayFast.packedGroup 6 0x239210bc00522b106de00286b0829b001412b4149800a4c2209cc00523c104960028fd08247001463d40bb800a494205cc005251902760029292811b001409c407d800a17a2030c00524b5017e002925280b300148b84049800a466201dc005111d00c60029142805f00143b4402d800a094a004c0050d62159a003c0050f7e11aa002c007005a00142d685af08e211f422c8009036e36fa016c02d000a06dc6e2402d824a001e2f38005029237b46fa8477001206dc6de4005805e001402f802d0b0e00bc0168c8f0902002400384751a7900b602480b900b202740468061088a10d40188271005a001402f85ad090211d42b080090a6a148c0cd80070556382c6878129110e052c0a6803b00fa1e8c05d8786811b016405c808d090211d4004800719bd027638f883080b301642f380611a19016605c803104e20234016800500be16ac2d782f70bce336c6f88439013a14d42918e051bf217d409481230012016435e4123800a017c2d785ab05ee37c421c802d000e37b402d85b705d220946c340cba29a2e7a05cc00500be02e42998ca481730234643802d04a208fc05c88150f921b2c16a82e9192a194448a800916260c0408f830e8173001402f837306ea32aa046c0b9011a32ba05cc08d000a017c29980b9001212046fa40b9800a017c2998df5000e11d4704408d800a017c299808d00121b1c05c408d8092001402f84d1011902e62418ca4811b17e438f869b054a1992024c24d047e327410b8143038a001402f8535017100be0178049011a327405cc00500be1d542d687630ac214cc3908dbd000e11d46df408d8092001402f85372341012602486fd00120234002805f0b5616bc17b8743234a14cc22e80b90a6a148c2408ca1197e32cc65587d7230208d205cc23f048e086c2d785ab000a017c17b800904a211746ec8ca51be207bc08f8df5021627dc50082c309ae02e2024d14b0e3e445c1b4875d048e0d5c1ee85ff0ece094411f91930d36003c15291a905c60c2c08f8312805b00b419f9188805b001402f8537005a159406580490e3e048a024c0cb0aca00b4002805f0b5a158429981c30091032e2b2802d0b920d4c06581b70bce14ac23a84b28b93001402f8533005e1594228802d0b9206dc15545c98966002423985658b9215940038149001214ac2f384810965179e002853300bd1726002805f1a7a001c0a48009191e12042c3c5331a7115960178d0f06a6384a295c02f197e0d4c64544b3805e38141a98d0c846b17bc295402d867e00bc6ea802d1b720d3c1a88d331a0a467437e402d805e37540168d3306a6085e0308d04805b08d419f8217005a0a44699402d805e3754002802d00bd0c8e00f82e2842f18140178dd5000a017c699802d86a63414016821719aa001402f85ab16310aae65f8e0508ea384a11ac33f222d0186002853700bd00be002853500bd00160028061029200bc6df4061800a018464e402f9b8a00bc23b800880c300bc03080cb0012001429d84811b79037e29e872080c308fc1268079000a050c0e2802f0012018424085391b7901860178005191900be11a8589048e0aac29d823f0966133c10e84c301be001c6878d130646345c0178060846b162412382ab0a7608fc25984cf043a130c06f8007000a36fc6e08cd51b8a07c42e440df855614940028dc880c315942c48247055614ec11f84b3099e087412885ab0b5e172452780610c2100be155853b000a34142c48247055614ec11f84b3099e08742618539000e00bc0f882351c26387c2e48e2c805f33d467086a30bea0d4c01780de8927157c9964323855614ec00384b31a1e130c6898d170b36172217cd11110560c8a155c2ab000a0be40028dbc85f311c46e242ab800e00146df41518b9e179a084c61d0c7d02364268d0080ab23cc2544005800a12cc2c485ab0b5e01542e280690386369465b843a80ab001414c80550012023423d80050532023423b8cae80ab001438f861d2369012664784751a7100162d6800500921c64249404980aa012464780050a721c6469c932d106101560028055265e002202ac0050a720aac2f880050c8a0b042d685ab0a4e1c642b0819b0386054402a8df9194a04a423d848325f237b41a68cc11be215946c78b6480ab17c432282c1021212cc25585ad0b5e11cc71982f90902203419f8ca919321f2c23486b300aa00642c342ab8c56298400242898b1a2b0213acba70b1a2eb20dbc1c30b5a1c7c2b040058e9a0012003c5ad0b5e4d4a002c2ab000e00e40a1800919fa0b0402480050ff612cc2558589049a1d8c267854319960e9c41082f9051238146d087c502a21a94432819b1b361b22003c04900121fec67e800505560b0413a80cb001212cc26786c71bea37642418213000e06dc65242758196002408484b3095616bc26784cb0c1e1ce41a782f91bea37c413a835909e630a213ac3e30eba091c6d083dd0d4a1f546c382e7077e09d2307c0090d8e381217cce33244a1b2a155c04919fa00140258d39024b1b1c004400786d6011c1268763105a0e9c1d8400580121fec2c4823f048e1ab40028cc7005a07c40a1821d000e210440e8123801211dc6a24007800e323c2418d44800f16b42d781231039001600485890b5a08fc12385af0582001467a802d03e2050c10e8007197e05247098123957a) (ReplayFast.packedGroup 6 0x3bc08f80070baa0c0a4d1c2e1015e20bc6d249a1830a15824cec241072e26724cfc5d9030e0ee24cec3b904da23e247fc35f11fd258e42389629337022435f89998bde104a4cbc4831d01265623b84791d1526464c882e0932711dc7284991815e1e1c6d2498f9d4e0eea4c5c41708260d5448649639b4a176447346578cae1cd24afc95f12c62bbc1f98b04931310941d688c701764432051d145014613024c2c6d91025260e1eb88aa9303351c723497f9a9a0ba46c9497d9b1e2daa4bdcb5316da2cf40958b6e92f30f4c45547b5800a1ed401649778dee065c1d2835710ed25d623384690b964c924b9ca591572368c55e4971856e0ad42e58d7892df08fc1c1496b9d221d5c02482b692d30f5c3094967832e1bdc19383a682ab09b40aa91b292cb0ab4014496387ce0ffc57c49618546298a4afc3fd08120fc4624495d87fe0ff458845c1881217024acc14d01760e124abc3f70806101458249538c9a19a24a8c17b0c81253646383a29293231c90a49438752103a49ec16302d2105a49dc0af1af524e61b58d689263231c1d3491d8ab61be4467c14d119d23de20b891d0825203e05782e284b7251447b8947127e1dcc12d880e92570e9c3ac88fe9253035c06886da82cb235c1f0415582ca05523a0c0470e81249e1938412924703cc323414186aa0dac0a047378e6e166c2c68b1491ab108c017803111a905760ae802884971d94211824b0aae14a498d8527070522b6456824692434a1c457930701e600b248fc3cf0aea2eba48ec35507c11f3633487cd0c9e02d248dcf8b212a3cd4848814f212d24662cd8afe922f3aac6f784d2922712b47a9491195262a7c543812b1539243e30088a28e4f033c39349018cb22402486c7331b95242e129873485fb0bf468d8e671ff5242675788cd120f370c6e7847d014120f6300883d0cc524160a691849167005c45949038a9e1582480c3cd05bd23fe1f0841291fb127443345558aaa138401648fb800a11b247cc375056923d6135821c91e71d641e483a691e3231c01748ed8eb20f241d148eb87561b4439048e99fca3f2c1a58f6291cf0e941d383550775239634082f501da109c3be8711005d23861d492148b332b1c5b5859916ed237e02482ba91b70e6401748d984de0ee41cb802c8a37150c28d802891af193446ac72d07591eee3dd86f30759234e30187cc91a309844f848cf836e150a466c2c308d5232e761909908f6422a463c6f50de20eb2461d1631185231632b802e9187140c528419f833e365a460c02d0f76066245fc70b0e2600ba45ec6d10c9a09c245dcfdb08fa3f8a45cc6f9005d22d632883ac9167007c0cc420b811a150a100c5530ac102e605c820b04021f5a458c0bb21ed22be1e580af0f1122b61e5802c91571c3c38e802e91531c3c37c447588ea22a476784711d9922a623c847f2145229e2a786f8914b13cc588455580e61552451c2530cc522867118560913709a410d48999e6a11f4798488f911e3cea44ace491e56120c794452d8142327c2408de488e714b481590b508e642aa449c1911989222681f904508fa410a440c8811daa22247684881910242b423c90b491032224440488fa16642bc7c9814f2161222623b84831d9d221e8408ebd090641fa3e2c7110e41009e01387c52145220623d90aa90cb219c31c8aa6909b28e41f98a469087094c3344841814e0372418c60506ed20b63128d4a904b0a6429f80bb073a094c1d6482385761c542ec802c904315640f6481f89e628fa40ec2430476087a409c7590e9e1c823fdce370ff639fc2418ff48ff711f423f8e8a841f083c102802c8fef489c1dd47d99aa20ff41ff8ac68faf066401647c5a15a120476747bf84d220ba3ded08306a63e1233bc677216d11d68558ed108ea42923dac55108d106f60de81ad042d1e8e0d6802c8f273fa42418e7c8f1f14bc8ae4787835e06fc016476981760eb23b3c21701c11d8e08d811500591d7613581d904391d56121824902811d1e36c84168e7f1cf436440c794e629c453d80c714f91bf620b8dfb07051b2e28286ca8d9b1cf42bf46cb89e630f2355c5f500721aaa33bc3531f25128e05d8338885b1a6c2164493881e19dc209442d892610b408e84a3267a016230cc4f30a0a3092251c5fd0d96186425146cb8bfa1b2c34f863f0baa2452365c24504a62452364c65709511b1e2bd86128b93172450c46bd87ae0b8a09ccdeb02711ac62be84a88d5b4aac218442d8d3610b2325c50714a919265f58be7173204ac5dc464596922d1c59f8747141110b6421809485f3108c216802e829f04a40f8803305f21e840a7462b912e47f43ec4611975a2b249378b9e8c1f127c2c04493808a124c04945ef83c2077401445e98a0e28422aac55524e5179e05884a68b93073c5cd45c187fa30722d7c507083916b611d92228b5710940c5802c8b0f09ac04e456784da03dc016456590261e3c7b2452b8a0a284c279933916f1135e1d491d2896714642d092ca88bb17dc7194441883e0c2a1bac07100da00b21b9c11d0059095e020825685ef02bc01642dd8bf21fd216ac7610c46072c2354005800a1efa161c0050e7d0aae00287b4854b00143fb4271800a110212bc0051ad9094e002864a84a300145fb412f800a04ba126c0050b81091e00282dc847f00143c94235800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa40a480770c4a0ada37ac0d90826108c3b145cb830e096e00d825a8393135c32f865d004a09b4010869b07c61a5c8af80ef023e45a418680f511f205543ac85cb099a24f447a84130e5a18f40e483ac8c7b1dac00d8e35126d172e34d8021004a135c0aa875904da457c077830d11f2047c07a91690d2e172c0e4c1c90c51172e136916901de457c1f0c007154d0556186865d04da047c7b480ef02aa09fc1f085ca82ab0c34136811f1ed203d407980ef0472383c0aa44d7804a008431e84d703161094297826d0eb20c3445988f31286484226bc0250c7a143c136802109ae1ecc10186f48f670084012850f0c7a135c0c584250ec5135e0c5842504da03bc08f830d054a03cc07a892102aa054c8cb84d7072a33ba0aac155082d18f670e852f004a09b43d980b7009618f407c894b19fe19fc71d8df30d3a0854453857d105e23ea453c8a7005d18f63d9863d0ebe24ac101859c925714bc012826d000e008434d804b154d18f670e852f004a24ac31e861492571ecc02580b7125625ce98388ff91fe0852495c7b31c3a14bc0128763031a1be415247b38a5e0094136802122be08e40779169061a001c49087b30042239e34d8aa68f6709b408f80f501e603bc11c86030c0e26ca3a0c1410d091bd620b87412225181e29992028bcb41641749002895b12545b48ab90ee61eca198c00d04c600120e4c55b08d1009601081c90c0e197c32e8025099e130c2668697047203bc186869d0662231c25688e70c4e08e448b433192560cc2012c0210392181c34d80250bb61bd436188e706bf189c553402580420724303833107760db41b5835506be09f413d80250bca21dc49580d909a2262c617492b84f609f41dd836b07c608e4077876b0036239c4a38759229a163447b8791127d0d7e01081c90c0e197c32e8425118e1b0c1d688e706be0364209872d05490d7e34b80ef061a1a748ae88d50246104a198c65f0cba10940fd88c70d860cc44a682a5079245f4209840f06be1e420fdc27b04fe07ec1cf841301b208e2198c3ad0d860cc44a646c38d8608e2198cfd50662103a459d15d001a098c1ba46079166180c4a981c9084a270415245a9931616a425386070a8511be3dc9287002e11ba476c52f084a3a448ae800d002e01c413192870246105c20988ed135122ce0e480210d3622cc1dd8355154e14bc18684251b8e21dc2368467001a064c3dc8263024624aa459c30d0392008434d8aa71b8e22820e4c1c911660ee401084cf01de457c266869d0d2e197c32e85610a7214ec47a841708260e0c13f83c90f760a92459c3b90042135634d89b083931a6c01083b90a5e0c3415b8e9109a904be0e48005025d16761e7841289ab008434d83e31362012c30188d3227e1584299915f01de23d436489530cd20a944dc85990c9e153c4a588cb12e6120c061859d1cad098e6c580ee83931d040774021823a045c010808b0392062c2d5899b04f609fc07282632359072608b83e3039213543b5801b128e1dc4215880710ae38d48cd89370b1a473449f44d583920084045899b0232135421185cb9c1e104a26ac0210116266c08b87868393143c01093130116022408c811d0d3a1a5c0e4864f0a5e19a42e785cb19921be467f84d52282104c20781610b461e7a2e5c55b004107264a580210d3614bc6ac81c31d5d008608e869d0d2e0c340e4827b25be371c9078cff0b961754312804912a60e6c01046c9a08a3cdc1748fe28a3f41541748f4a8737369495986c90d6201f43c891410825008618681c9241e172c96f869d0092254c13d8069056a045c08c811d0d2e00844e380450082134c48f802d133a0e6c4e644ad918e262446a83bb08260dac47a41c980f20f8c0e485610a3e01ac04980411b4a12b445984c70986046434e86970a9e152c2a189cb08be10ec3c884b30825272e32f86d711aa1b4c207451f895a22cc26384c302321a6c67f86971b4a10ec2b088c112c61b5c28f84129167272c4e791db1165273e022931c916712b44e580450d2e1a6c29285610126376c46088b2939701e41f181c9139527362d385350706105a4e5c1190d3a047408b84ad09a6252c4e5806b0b4e104c21188cd079e1ed24e5c4ad0232134c34d85a7082615844b1c65f0d3a1a5c46086d70dde2352460c6f30c5122ce37786d68043197c32e800f002e007c0108963260e24ec4808921005e231c46088b30de61b5a0e4c76b003623240e48640938f109401485d9138e00b24e4d0171fb60b0484446a78d4e3c4236ac1750daa2d7c6f08a6a938f1c540ee841292c702d438a81e108251f9e81f8f3105d23f6a256d31312c601044e389c907760d54190c8770ac10b4e169847108fa12b486a42d38bea4adc4de832105a61fac3f387a510e2202c97580c30c6a3d624e4c963008222844e3c30d1b4a4a1c959811d0d3a1a5c34d83b9137627162978d591296193c25386690b9e18044e1833d0a02108c2aa914093870e0c486840e92c7476c34d809300d626ec4b189c18dee15824dfc2fd256e41a47dc8039246d26f679682e9207526ee1dc8eae93732e3c5af49b7933616aa4dac99b0f0d26ce20b89530a1e055647b815491ff084c47f841693633edc4d6c9ad090611fc84449af853635f24d6cebf08fa3b224d5c413082e26a619383e0934f0e945c683a6934b) (ReplayFast.packedGroup 6 0x4c4c70e852f0d36006c1be894b1ab226ec297801b023200941388697034e0de400d8119004a09c42978697034e1214368864d117d121600d8e1d256604640128271022e047434b8385067a22ac1ea855902a90df60d3933126860e1c3f8838486f322f41c3427188464c1c4af824f9a6a335c1748d82833b1cec2f340258232047400d81a7033a093c0128119023a006c8e18da507764c4c186852f241e1a7434b824103b22a3c0ed839f2686252c6ac8270849f05bc12742718d3626ea127c01b034e046437f8da5256638742978025023a3584111929903b6093c9a1894b1ab22682127c3b9067a0df2012c119023a006c01281a7033b022404581b9049d009670e8119023a1a7434b801b256609c401284250dda0494129819d084a08d439a8d9d03b6464410d402584e2006c186852f0232369494393131c3a1a7434b869b034e0ec41bc86012662009433443798e422cd417e847305ce0e241768f2908ee3c9a138c52f0d3a1a6c00d81a706f2006c29781191b4a4c4c70e8697034e121499886d1004b252c3268d59004a09c2242c01b02324acc70e811d02de1212012c30d250e1a6c050802519ba11c46714485870a4a6419e4379884a0086376825311d5006e00d855f004107ee4948127847246ca00dc69b0042049c00d848506f20f8c2de827b03f63a444648935125e363c4a889ad0906133c36445bd80360de4093865f0cba00843be869b0f8a172c3a3401b824e0f8c2de863d01f2473400d45bd8042049c1bc877d061a1c3c34b83e30ab2172c20b841322ce0eac211914111561c8c480876b0b7a1b5636a891922a11b5662c8c3918b604ac60045bd824e0de434d80210efa0c3434b85590b9604b48b3841707561c3c2099141084622ac3918901079e1b543b583e319fe11446e385bd0f661eb648c87ac8f672dac61c887318b51eb674d915116d51dae2e583e30852166440187ab106e1dac24a875f8852200c3d58d8f0ebe22946d1858f18e91dae2e5869b061a0f8c4a58cff0986132c2288dc70ed61d7c91c476b9cf21fec174876b16fe48645ab476b810e391a3afc58d0b362b046678aea8dab172c8b383e30b12131c26684d10a461834029823902821a1424a886522a22dac62c84f31d31172e06c826b22be08e4077811f0246248a2dec1831d3629a22ccc18309290de6093865f0cba00843be869b06f2476c6d287c50db2135a1c4c51f071211c47a782e920ad135e20b840f01b209ac0ec842300b2191a242c30d0cbe197413e930712021c44152437982321a6c0108127061a197c3878379088a130c26689cf0a4a17142ac91db129601e43be83e30d2e047431488d50d9a103c24983ab038e18541cdc723073612145498c3918662fec61a82610ede043a242c48516c22cec0958b62890b24440bd8ccf0f521eb43f9881909ae3acc2428c5908a6316a26bcbfd09e648cc621439b89ae25446c7884509e60e6c3ff8a970fe648ca26bcd8f229a13cc61f858d18750e6e8a684f31806163460243798d360c346d2928707364bf41bc80a087374acc8ed8117023a1a5c01087190e1e049c32e877d115615642a68cff0736134c2d384d68a9b4a0466484590bae18348e68c2e89af105c20983ab079e055200dc76b0036251c49f858d092912be05b82450ebe25ca169c6010b7a0b4a093c1270096049c34d80210efa0c3494484af0a5e135c08d854d0a1e2a9a2a6c0b70c021c244a982a50c2a23fa287c7211ef61d94198846c89af049c257852f016e2aac10a80210e1e0a944a9825b0ec636bc47344af8232049e010855f095e180c334864f129600843be81270d2e254c09288d3061a387434d83e322be03bc01786eb09ae25ac227913f002213b436c8383067a45dc20591670b3225ec27e8597229a34fc5b244ed867233ba26bc021095e180c4a981270d2e457c45544b984a61b42257c1270d362a9c257869b024e26c2257c021095e09ac20b84130a5e1df411e86971c3a04b41b6870f1156094c1e6855908ce16a44a544af824e14bc8af80ef22d2001c09388e6877b23ac479840e8713416c1748f5885a7254c45f41c9897a12bc25c8f42824f045c08e852f0d3600843be830d241e01e428783e31b4a4acc989928703921d643af89530c9a17ac300872104b60164016809302ea36bc0158cff094a135c03e8393071223ac20783bd003a324c2a6812709da2a343208c16824f0bf495b89bd137e049c169454d9516190460a44d7805a05d495980790df60f8c1d8833f06aa0dac0aa854d0a8a135c17e8c93256e26f435285cb0daa1bd67a282e920a11b56975887110ea20ac3d28d711016030c7aa45cb8daa17cc7dc44d795461904627425b879e104c0ed917a83931a6c010877d061a369494393132566047434b812503920a9497e80a104b60de61b5821512fe11f46c682e91a85096e989869b00421df418692870e420de410a89c500490726010870f0d36008459a93131d5d055602c87d681cb0a6c17f40d180960852012c0a105fa0ba46c484711b19008626b865f0cba0094068802101b2105c0e480e5118d008626b8025004203bc06881550eb2383c0e4c4170826052619388e081a3135c32f865d004a00841f181c9016e132c06c80d101ae13444a58413084647f42e586f504860f3c30a81dd061a1a5c34e825b0f76)) (q (ReplayFast.packedGroup 6 0x195a148ca8514f60a9c53f427194f22f5c0be8a790c822f1a026cc910c822f4c2c68bcc8037006c38d91a501de464c007830d250e1a6c3028291009a2f0c13883e31ac2257c1ec8357136109c634d801b0e362f0c927801b0e3618141488369049f1a6c05acbc31361017e86590c91e91008642592548037006c186869b0042017c26792890232067202fc0210cbe197434e86970d360c3400d81a7049e02d40778271154e133496687d912be255c02f86d705aa4a1c7b48017023e09b41cd82b50a7214ec92a84d8893f0bb422b8f4f1eb211e472c4457858a264c729439b9d2218a421e88c707710b5616a817905da0b9c44a42d585aa127c4ca838988f63a1216ac2ed058a261a138c0b501de457c12780210d3a1a5c34d830d0036069c6e38271098613344a592cd0fb2257c0978e9100be4a1c4d286d7002e09b416184690b82115a138c30d1b8e02d48af824f0d36006c0ce87b9134a09ac3b587d8816b093c010865d0d3a1a6c186801b023a045c05a84c3099a252c2ba82d5008a069c1c487d9073609c4252439ba05e3c6c24f84770735127e78a82eb1f890e2629d8222816b008408b865d061a02d416ad307132102d6127869b1e2602d417e82ed07120b9c23e8f28816b045c08e824f0042197434b869b061a006c0358dc7093e1f6443984c70c1a0b5405a86152322358224fd02f1e3611f41cdcfc905d63c62127c0210cba1a7434b869b061a006c0d3824f093e130c4a5839b01de08e42d2923b1ed2017c08f86d704da027c94380171102233423485c1258615641dc88868b4b43343c98845090616421cdc021093e006c127865d0d3a0c340d3811d022e0114252899107351296034920f25ba211c2eb80490b56129439d802903ba1cd21cdc01b0736070c2de439b8036069c34e80210cba093c24f84c31296197c2ba80450d2e1a6c04980670736231c1d386290ed10e6e08e801b049e127c022809300b2071c34d81a700421974261894b0cbe15d403c84450d2e0c342d28711087a15641cd82a50e560eb21cdc69d0d2e1c4415288d5073515d601289ce893f006c34d924f00361a6c24f84728a9b40541609080893f045c00d824f0042197434e8697061a069c035857509a6127c32d9191119e1b5c161917d0d62003c008808b0876117c2b0854d0e3216f2358c0930bde1e1a2bacdc700d6045c08e824f0c1a16846ac8459119a45f44d18575032e21dc1eac3d5005915d66ac845900d6045c08e81a70f6a15d404585590b49127e00d802109a601ac08b811d049e197434e91e9093e233435887b490e7069c110822300821c522d2c3b90b7902d66ac85d7034e169439a81d9013a02d46b08041112521c639d8580908b39343f3c2e91d4917061e9923a8aeb175c2528575005207748be44d98b820f864ab8ae307fe2b9a127d307049d00861f0804b004112e60d384d9043d027e6e3888080430c341f08603089e003c943800d004203bc00d913f1ac2027c212869d0d3614bc334915d0c9e094c09784b88a5b0fc4571448587ce0ff4578446f819e035424243e180421a6c186801b08de0084077852f013e109434d87e70a5a1f64135934507c1206619383d88fcf008434d830d0fce371c55347e78a5e008434d830d003604bc3dc9287002e1f5e2358aa68a5b008434d801b249d04be74990091f5e0bac6a3409f8d360084186852f056e027c748869d003604bc301804b227e113c334915f01de3584006864f04a612e63ec82d5110104be34d8021061a006c237869b00420c3429782b7013e3a4400d915f249e2a9c0ce87d90f7209ac4d2409f9c3a14bc010869d013e04bc301804b0ab619a48af88a904a504be18680210d36006c097846fa5120676927819d0ff504be04f826d0a5e008434d915f01de45ac1f0409f80421a6c00d812f260e457c05b804b013e14b40cec2e71cf104be00d83b1077214bc010869d0d2e069c25c812f0c06012c89f844f0cd203bc1c280110ca219341ef823e825f006c0d3869d0a5e0ee41d884b900421a5c34d846f0236045445585590f66252c67f812f03391ece2338aa688df006c0d3869d0a5e0ee41d884b9061a0adc01086970d3603bc45585590f660d640b7924f0d36257c1ec846f154d1ece0778d61070a1ecc3ec924e8f673a4c4af83d31e361fea3b5c7fb05da260225cc70b09711bfe1ea813b06791b266088c0d257e303a31ec3e707fa2b822decf2f1fb20ba481e419d8ae237ca012c55b08b10086010931301160224012811702321a6c186801b034e14bc138920f033a252c6ac832106f319444c8419d8c9e06743c34021804210941868da5250e4c4c01281190d36006c297920f06f115ee3999176894b078c0f08734890b10942ec8029005a04ec1d340218042046434d830d00360ec49898da5250e1b243f38889113211f4175907e86f30de41bec117023a12949a18cff199236bc2a7802d0afa0a921bcc94b1ab20c82010c0250042006c08c8041061a14bc907869b26263694049928700d60c8617e84731e361f62010c01b02320094138830d0a5e483c34e869b034e0de401088a10036069c34d869d0a5e0464012827106f20084186920f06fa0d6c190437d80360464012827106f24acc6d29313022e04741c28393072a0c9c01682a503ce15ec2ba854286f30c346d292872566) (ReplayFast.packedGroup 6 0xbe453243319d1a172c209419f8036092c0cf429193622c943ba87db00f2047408b828d14ca378475781751b8e2e42125c043018e007400d87db04960a4403386c305f20c345e18e911b8e0ca62b086f71d55019e00d87db061a047408b8045051a211c4e78066852300744d8824b00361f6c021811d022e0a346d2830d003a046406385611c461bdc0cb8dc7122e33fc750805c8497010c00e830d04962f0c98988ec849700744d8804300361f6c08e811704960a3604589b68497010c063801d061a15841488e2280cf1a5c34e865d0cbe262446386288087031c00e801b0fb6010c033828d04960be60b481fa8497019c5e1801b0fb60c342e5824b1d222a42125c5611b8e0ad40ca824a85ab2e5c17f8be4851b0074063804300ce2f0c186801b12e23a440cf406780361f6c08c8117008a019c4cd87870846181c209406797864c4c022801b0fb6273c049806704971584755844904961d443ac87610cba1eea131ce910eae0ad447c800d04c5010e021801d1361034680885971665010e00e8043120e02860d7808b022e047400d87db133600b2021c1170232047403c80c7067e0074186801b020e034414684ab1d5e01ac0218eaf043215842a888bb10760dec05090891e6222b431a87c311110a3600d80c72566369408b801d061a08642b08bd5129633fc33f845f08c249d42a792810086006c3ed869d1c3a4d0c8a0833d2662270a0fbc715133103465e88a8312a22eda065cb95178e2f745d989af14f1031e34d801b0fb600743be80cb018e261409240c78ab2007400d87db0efa031c32e865f0db21f12063c6d9003a006c0638813061a14bc15b80d10826067c74891a523260d7414680ef0d51067e5928b3324262c9a068c30d00361df429782b704d6102c2878cff0c9203447488bc3154d03465928b2716461dbc0fb40c78efa1c843b2801b0fb6045c063808b1369031e00d87db0efa032c39081170e36034420982d519fe2f541868649023a01e43b280c725662ed40aa83c707061dbc0a1819e81a31d9420580d10d7e1e1a068c765256605bc4b740cb8cf619f4368815e809314fc024404d974e2b242c780ca803b00742ad801d01a204b4557841706da0ebc1d4801b0fb6104c21182f903620ca418684a50662192456b804c866309b4186801b01f2252c67f867f22d6238c26284c91b8e02dc0e3854300121a7c1988ad715ba2fd428b8bee86633a6c25643298826156c186801b06522f5410c4329884609b44a58cff22d6238c198846d03ca17548ab42f984da045c045899b0f45034600e801b0fb603440e185ca809b45340264219883a2ec45e88b2500c62e4a068c01d0ab60ca400e81bb0362070c13680d1081e0ecc21181d9077a048c3b18469043a14cc47340d180361f6c1b48219240a02dc10180d10ec508661b48219040e14cc29182f88653157c00e42f9823e014c3a040318cfe183200ec493082e00c400e801b0fb60c3417c83b90d86158437b846f1d4d0be62ac801b0fb600c4249841305f2105c1d58423067e2abc00e830d0652129434b916711561c8c36a86490b321d7c91c44a58826262c0f287330b42196c2c24329a2ce12ac186801b01f2252c67f867f239a130c26584c71b8e22ac39187fb107612941948d8e894b1eb45e94329a2ce16642148bb5100619043d584830652021c0d08d4f1e95124e018801d00361f6c2e54031803a00c41dc83bb061a158437b8ea7032e11be6e38eab11cd0ef6135842500361f6c18680f9129633fc9a28dc70662080c2aa846e8737096c3094329892a077e53b8087164904ae3ae840e806300c43be830d00361a5c30189530cd21564092864f0762252c5ea83ab1b1e01365e58bb1172604ac5e440318efa0c3434d86970a5e3874169870f009a104c2118031115624042ac812d003a16a44a587b2809b1c3c29786970d361df400e801b0fb60c34135804d084a049412988b3077a092411c819308dd013670e852f0e861a5c34d877d003a006c3ed83b106d60d54205804d095e080c3b18daf154d0136135870f01de08e48af8053023e23d445582530d0a1cd42b681de803b006c3ed8da5003a01341dd83b906aa0e6c0228847133e4b0c19486d6873701341dc84250a2200749598da5022e046408e801b0fb61a5c34e865d0cbe231c152839b08260f3c01681970ac1013600e84a5008a273c67f842d0e1e211c3be8119023a01e400d87db061a1a5c30184c3099a10f4292855911aa1b342078493075618543248723009a45448a6826114ed01366488bb500991296387871f0efa00749598117023a006c3ed830d0d2e197c252841708260eac21188d525ba22ac21e83cf0f6a117c0aa44a58d2e1c3c6d9877d003a4acc6d28119023a006c3ed839b8b4e134c1cd842303b20aaa1cdc40f09260dac12282a70a850076989830d003a105c1aa84a507360ee2252c01d082e0eac38785590826108c9598117023a05541e782a485f31df434c870d05f10076186801d07760ee41aa839b8ac221dc148c52f241d00762ac870f0e3e1df46d992b31b4a045c08e8dd300f2006c3ed830d04e20b5467f839b084a0eac20781d9013a00c403e817507260b844868291003a2e7a148c64105210e6e16a8cff003601e41868bd50c92031c3b78bb524510b56035852f08d90a9e01781b70ae2))) (q (q (ReplayFast.packedGroup 6 0x9ac0b784b8813f451440187ab092a1dec2a0809f2549034623b8eec819b2a142008a5a818b091430981d9121501c63f082fe80af09ac06c811e80634b3406c80ee803b156400d8719006201c467f801d03be2f2c5e484f300ad007600d807119fe10740508479003901c638c803100361f6c18684511b8e007453b81df179609840be86e5034a2ec43d487ab075620d442991890a923a643a284f309fa16d45e48bc701f2172c8e68070803b125420e82670ef61c64018800100361f6c062801d019a032e32780ca819b006c4a580870141032e30184c30cd10316186801b14fa29c4062810f14f500768a28803106e1eac24a8589083a1dec06584fd010e2f5c2a085cb0039032e0be82331052151a062c0f900361f6c27e8a790b9647340c14031861a006c03c803119fe028453b8b9317962f24130817d01e213cc0d284db0f5100c66d280790efa0c3400d845100d62bd44e79281199211642eb87b9018a29dc5e582610dca256c5d8850d024a00c42a140c5a566046408e800107c6006c20e84950b1221cc2a1852109fa47a416c8ad081730fec1fc8adc8143451420e88030f5613cc53d92a317c1027e0be801d83e62b52000c0010036007459292850ef6363c40384fd09e6215c5938b2901f21edc8e68ab310c22cb2000c69b00360074050809f022e046408e8b2500021f6c18680b91662022c04481071b6e41fc797908100861e1c23e862d037206bc0338807038e1afc39d907b1f0a2c8c123881b15662cb45e181f1207a1ca42b48fd909621f0a05cc55f0143006c00e8a6501722cc434d80a08173027c03c801b003a2c943ba80431dd225443ff8b2b16421f840658e228143006c00e8b2514ca027c000877d00f241fc840895108fa2c8483d86ed25e9027e34d81c300f2006c00e8b250142027c4e78cff1c6a2ca2050c01d00362c94532825f08521ffc3f080cb0fe62cc41dc87751bce10947748175045a2cac37b8877134e0c6459183c10e460a9204fc01d00362c94532825f08521ffc3f080cb022e047403c80010efa4acc2398b3515ea19044a8817516420e9c21283ab024a0f5411a401d8d360074000830d20fe420423e907b178601346e3847720f901362a68fd8803b1a6c00e8001009901c648c8bd280871dd4215401d8d36070c6d2804307720074000801b0fb611cc022899f0651007608c804300020c3400d8dc7003900c64a58031109100760e183bb067e273c035931f0039010e000830d00860ebc38f855d038622046e38e93051e45ac4ba40438d360004021804d809a0004186809e809b3a4c5e1924e80871c6402183ab00020c340268dc70b8a11ca026c697084a01c437682a51b4a227c3be800100361f6c8118fe7009a10f436b86bb074e17640228472809b227c2128117023a00044e7806b2502031402684690f6a033443b404d913e045c08c811d0002006c8e6803110e6013423e8fed06a63e52038cda500020c349898071129602846e384728143227c000801b17aa408a038c52f06f9010e08c800100360c341d892dd0e320cfc3ed86970e361fe4455801d139e4c4c29d843d0dae1aec1c2401da046031423e8f3f1fda12ec41d4001803a0004038801b01422cc40218b1f04da1f6c0688b21031602e40c781c481a3006c59287750856200c43f86e31b4e2cca050c55f00e3006c0218001163e2c9400e8a6504be10a440187ff0fc2032c0388b310eea36a41da819e80e3000400d8b250086299412f84290ffe1f84065801d061a1df40508b2700e205d40bd82a9164101c658f825f0852200c3d587db00e206840a285cb1565032e00d830d04962c72050c01b01a101c603c811d022e25443208b2102ea10941428531005a02ec6d540018d36010c00e801b0fb6000405080cb0eae3a4406f807103f6062c0c7c417081e054c07a825081bf032c748875704da006c3ed830d04c622cc97882b302a6105a065c26d051e442411c92428143000402180a08173045c136801b0fb60a32050c01b0116022408b87db00ce103a000c0430002037c0504071861a0ad40388417081e076409140a180864624186801d00860004476826304d6105a000c043003a227c3ab80cb0002045c08c811d0086006c3ed8417081e076404e818f0b4e369415540018086007405080cb020e006c2558119113e0c3496e86a7082e07a40008799102a04743ab840f03b2016408b87db0d2e1a7448282711392273c2668963017223d2138c94f2665032e00e8043113e1d5c08b8119023a01e400d80a10fb60c3420b840f03b2027402c80cb032e09c43c786a7203612ec4e480450c061f342ec40cb913e1d5c96e80cb0d4e406c25d89c90d3a387429786031086154c37c40df80361f6c2e5841681431a6c3be8043003a46243ab829104da028417c86ed01be4bc2148c01d008646243be830d05223a446e382f90dda1c8429c8aa685f3462474887570efa0c344b582b5056e204c038841502461d1a148c01d008646243ab8da525660a4417c801d0efa1bb4390801b0fb6387412986010a5e0eb2148c117061a0a4417cc01b0fb6135a148d1890eae0de470e840f09da1cc49a6881284970a646e382ff19fe2ca20cfcb2b1c462c82063c4791fe1019e21186b080871a6c063801d00361f6c186804304962c94598819f0522019c1988b2b076a) (ReplayFast.packedGroup 6 0x23d21edcf8f1fc60d1c82f43d5883a2d0a1e1c8050c6a2d321e0c65311890ef62828b72828b315430c84a90f22459c58783f90852200c3d58145034714142798aa8828b05140d143b59e8a12dc86343a1a2c6292c27d8c68868b0d141a78fd284b32d24533825916850e7e22c8cc90d0e072a1bec4250dda094a00ac713002900d601e803486f7156429042ff8c6a0bfc62f437985fe2d9a03fc35b00fd0d8621288f086bb42cc7ab81ef1f4d0d6e2ea85cd0c7d0cc61c389270705054e32c8fcf02a60b8a01ac03500723c2a0a1c14314ed0cb65da864117622f3c5e487b117950ca6205826e847b08f410d40c595662ccc0628b22864b14d43698319a662134a186c60309864c6217fc6330c5e2da217cc32707ba1d644d342e58a6a134a16ac2af07590056385825300290ace15983e48173255c05c42b387ee18f2155c00121bd0aa6359836082f71cb40bd40a18d760282148c1e30c1d0a3e2138566851b09dc36b42858d761bfa13bc0010d5d012614c804884eb00041874271887216da131d0331355092e2f18628848f0d341a78f908467037c5e8422d870614041c34219801e216a0fdc7730ede318a0efc94d04f60e7a0e4c05f21c63d5c25a90ca80bf072402f419f82d611ca0c7cd8f16bd04ee09d802c82f70cb41ed4177a2c243e20b5c16b16b210041f48b5c82d72b1c95d8ab882a70f4c1c2412397fe0a6c61b405f80be432448941139dee432c24090e8821f0fec59940f18f7600ba04fcbad013e2e7a072c3ef0ad502e605c90bf17a503161fa83c281430f2419b40718bf219a2018c5610a520b9200ec1db0189006e20b8587081d000600d801d166600c400d801d164a0c3400083e307f610041f58b1f15662c8c13581d9064e115494f4031803a006c0008b2500622ccc13683e30fb60fec20083eb163e2acc5918161084607643c180e48063006c00e8b2114ca05ec00d801d00022c94599840115660fec58f9145100e215c40187ab0ef6097c3ed8d97092a069427e858900f203c200ec01b061a000400e803101422f443b98071173e0f8c3ed8bd307de101c2118acf03b2043c136818b0b56048c3b1811702a6226a087cbd1173e2f4c3628b93021e156c5e54071803600c45e9801b0062028400e8001061a09b4089807102d2444a038cbd10c6a1dcc0388219110613cc27e885717922f1c26e87b7159d044e1f187db022e0224045849100ce4c9c567410f97a21b845d88701053637a2038cbd101922ec2018c0a1003a000400d819f006202e406f82670c2210c424a880310fe18d416487030e0a1ce436e8add177223841f480708063007400083e3003600c40b186c1092a0f8c2c48275022607641f74031803a09b400083e300361f6c2488161006103963b1929880630f8c24a841d0b1213f403d8031086d037e56d840117e903361f48ade8143157c00e409f88022b22038c3271789007634d801b013e29dc00e80a1159e2f4c130830d00362e4c00083e30ede227420383f500e2214c5cf8bbb17921eac67f8ccf1b8e0e845d840a18036027c53b826103be0c345c9801d00022f4c3b78071179233fc0508dc717a218242858bb11c462f2a038c26109e6043c6cb8bcb109e039403840a18036027c5e981df14ee007400083e3061a33fc2ac84511b8e2f2c0be82611d661b9427e8bb1178e1bb41d285a704824b3204fc0cd22ce028400d801d00020c340cf822d013e10c424a88030ffe21fc3f0816b01be1bdc0cb8e231b8e3aac4d8416b803a0c3467f8dc7016a3a420a1c32514f5033606680a100360074000819f02d6097c21888030f5605dc1f18495083a16240a1417784be09ac000830d003603e467f8dc71c4648ac0ba817b013a38045dc40cd8ac20286000801b0142156404fc0cd010e027a050c5590141050e5ea80d900624b34879824503f5028600d800107c6050c24a8589083a02845ea80790061050e00d800102d600741f1830d19fe371c24a8589083a050c5f584fd07f62f5c5d280d913f9050e0be914510061eac11992a50286407c8d2822282d70f8c0c7849503b21624966816a81cb0a6414d8e231761037e06f817717322f9c0728bb882ef100439c8277159505ae542859714f1037e5cb8bb705360b5200ec01d0036037c5e8863514ee021c1dc842507761dcc130911d17961bdc0cb816b159e091c5e9416b80362f4400083e30fb605ac0bb8bd282d709ac3b1802d0442045c0b54177810e098431a8773223a071c0ed8bcd0b1a0a5c2df8853109e1b7c3d587d110fe20fc95281a305961c0c8ec81771abe21aa123c30d00362e4c53b8bd1000209541fa884f17761f844d382991b8e0bfc67f8bc8831f2a141f58a7481bf00740c7800100360c3406f9167033e03342188803102e08b424a83b9032e1bdc2c482471d562a9a123c3b9032e1bdc1dd84511b8e152c43b89a706b20d6c57b8543010e18d42228486845b03340cf80790a8212540f98adb15ba18d439c8c4081bf09ac00e83b9031e065c21283bb00020f8c00d87db033e07ec0b5803101be170c5ea841c83f709ac1f180790232045c01681db092a16246488223028615020d0c17d245505ae0d0823901de047c10d812301e605660ac816b0051068606780d5040a267c3b1419f8eea1dc45fa418f803a1582078c26b0b9605bc03d843681bf)) (q (ReplayFast.packedGroup 6 0x107453b40bf817e2c9a191c323005d0d46203835a848f091c1a885908a5b0acc605852d173d02f605e8ba086a30bb41738f28848f3c5c7e382eb1fd1064e0c982471fca0d447b1450d8ea214322b7d059077e41d209bc137066915b690089fb14760fa4502456b9ca6002c77a456988f64362272c86709ca1a1c23645118392223a219c069086504062738dc70201142628885091c35144651684f5145d0f168738fa921d23d640a790e483eb07d41e24121a1c6400c82c90eb02423e9a1b3c3670bae164a16bc51105ae3fdc2f68ff48acf0e541e4802e8847108c19a40fd805203f447e45538c461ada2a4c61f199111862a4855308fa11fc782434d9f323ea42408e6e8217042c3e1415b8412056a0fac1f303ea3c321a0c461069a0d047bf45659716166c56244e3883a2daa080c4e509c6040431043a191860e822aac2430476086a1d3c241078e0e9a2a9cee10906434a1a1c3431ed51536537858d14d903f607e878a8a9343b486784811df5151e0e48833068914fe6398384868b0d148c345318bf24b4a291c6bb2521147e2ec83a68a2f07bc7ae451185ae17d42f890d28a1f0b1476842a38546021c0b542fd834e05ec1ec863705f90d161a291a68a1b1d643b0876501e1142e32785e68a034a3c87f835a876b0b0c1d641c983920ed480383511ed513b61048766815f02bc35e43238cb20f4c191823e869f1a5c1a74485890a2f0457d44dd83ca15ea26dc507141d05c61538017003205c226bc2650fdd067e327819e898b231c90842f7a4322d8a056c0ad05ed031e26280c71cfd1316238847f1d01052e7c98fe9214a052c85844bf835612de10b8ae488871564234410f88862c7c0878b24896b1c8437386e9051905564338155020211b2258c41d17a510061e98400895f107459240c381862aec05e8a0e895b15644678c2e894b363c5064493941a2adc50b44918a0e281a243c41d143d05b611d816d0439110e2218b6b07ee2d3a1a7c34f0075113642683ff0899115631488d4889b291c1f38a3a82b7056c0ff80050051110e20283ff168510f66c78b248513166c14444399d960d4c73242a38546258455083e9153110a63198bf08803196439a439b8c720e6a1fdc67f00024c4457243f59c963cdc1628f1087c31a2c641810325ed0e9607591d48737388c2338cc50c460e92061c0c3018227da1c9c4ab0ccd0d6e345834f82060c2a196c30100750c86180860a862700bc16186f8862300ec18b80f706150c3e947831285fb090c185417183ce00120aec17102b90b6684c8ec3058a3f7a145c3050ca9096634181ca84af0d6c3e741938f7a3f620bac1370675055634184e280431c6c0108143884e00ee21c830e806b1a242734021806a0ee404a80010622047408b89c1004215840cb898f005a1dfc20a83090735008604a80350772000433389c10776047408b8119256636942b08197005a10543018601004221dc4d38359069d00d601d83ab012a000408e8117023236948ed8035082e006c12081930c8e199a01ac5590e3a1c7c38c803b07561bb404a86fb00020c4408e811702324acc6d2837d25b2199c0a888a31992180c947814304ae05540168175074e0cec1e88321006905d601d83ab012a045c08e8da50232000433386ed0e3a228c30183110ab24b64664928f0286095c255815106fa1c7c38c86fb25660c24221839105b200d421b80090c3211cc64982fd07f61bd435185f282ab02540008311251e01e40ba8397072610dc30c861104b2115423983e103e60a2a0a1d1c30b4e177a01dc3b10db202540008311022e369401d836b028643fc21483f482870ec401d835506d6025408e8117256615640aa870f0e3a1c7c36c833f00020c4408c8da500f24a3c1f186fb0002199c0a888a3115e12ac301843d131614840a18c9308020bf20a1c32d028510f61bc85a7087500ee04a811d022e4acc2ac81550e3a0ec436c80010622369401d843d08524a041fa403b909600ec1428384887b02540008311023a045c959855902aa1c3c38e871f0762046496c8667114646544fe8603087a11cc17e87d91e36257c1828982887b02540008311251e01e40a18bb508e60514226922887eb0fd4455442b8ade15e426944298d2a32ea16cc2d9067610dc30c84290c21100620086f50be61a8c35290728803100421585f308fa1a94837442b9e820ba4827440188ee11c428f436583b21e221a7c9fd03ce38a42d08542854f10ac236428b892a2a245a18d07183105160a28c54833f131c2b94145961e1004279877918f100d68b38095022e046400081072566369403c84ab006a168416c921f0a86134c0cf8897028a0a9c6ce866d1d620d94811403588e6324c17e834f0bea00d441d828b0d6a1f1c35086a30f2e14847a392ed20a50d964f6836509f22c3c21e8c5488df1a0400086af0cba0a3446382af0c51118683183471f250fe620e8b5e876b0d3c8f641c98cee3fa202fc05f03920fe41da445f879a103a22acf731f520b047b5443d8802313221cc001062110de2f08564851700d4145442ba2fa0b0a214c95f124910563bf88a2880f1c5c27343fb9eaa0bb480043f9897e3d421fac153061508461088207005908362798be282770834101802c826f04dc09d43e58002199a1eec67d0c510de60ed83dc85ff0bfc1bc43dd8b46) (ReplayFast.packedGroup 6 0x2d4210bc5510ac108562478542841f27b40e680f48417141458442058a0a2b620fccba909ea2e8a0f0d24f033a03920e3c26b038d037e06f8c6308122c0a0ccc4fd0331071e077821a838b4b64301867906ee0592068c1c5090603420e2d0e108f23c120d8cefb21da11ec86e41998a0a2f6a039c073033106b623d8f4c8317007c1958788831310745e84181a1862f3a07ac0f503022bcc1f38afc83030fc41fe8c4282eb150c2a5862a82e322ac4814169817610040174167a64e2f4a0abc80f061504f6161846c827713f41de41278162049c3094137883a0bfa01ac0350a01049e2be84a681eb2f2456983e9177d03ce12381f503922b2206bc30911b5019e28685568047019c08c802302c60de40338143022e008c06b819b0abe06bc3c382510d7e03b40e8893f050e10842cc8933128a1ddc37185050cea18bc394869281af019c0d6802304da045c0a1802d00760f1435f40678046179c06780d504da058c2ad81c700ce09e43c086db05264cac2e385cf0a46081414740678abe008c2f380cf01aa09b40b1855b038e000403381c50db606242ed829f0fc9019e2f38115038e02dc0118163042a157c2ad80010362093409d820f03b6019c1d483c70a7d019e01181630bce04540e380b7042a06c409d820f097209340ed81b10bce04542af802301b209b40b1855b076600ec156916d06a207e423385d702e9008e0338119004502e685a850f1fd1022e04583d48047157c0008643066e008c13680b902ae059c34285ab038e059c0b4818b007607840b480a68173008c0c5842500ce1d8c01d86610ab6071c05c81ed154d02e605c80230076062c03384250ec60454136855b042e071c553846d073e175496183d105c502e6011803b0316019c2128763022a09b488981c7001a0784053c089249d008e03381190045022e27e8b44811302e404440238046069c0338001014e05a404580d7234a019a06bc1b104da019c0e380b7014e05a410a821700024c2c2af855b0046045401d8763154e0e7c14580d70a6a149c369857f0efe05c41eb831281af0e140a985530efe00ba053c55f038e000432188791361008e03381190046071c000855f0c8626c204fc09f1d7211f475a409f890611fc835408b9252199a011c1bb0386071c03380b70046105c1b4821500ce06c43b1402384da156c00081c700ce02dc1218245115e157c321932b10f20db401d85010302008c910820b0115008e9909127247e008a045c2f501da157c45780a7048a090c120826d0ab6071c000922101ae00a409e82b1061215ec2c9877f04b600ba033c5e1024e069c033824901e603d433981172365022626c809e80cf0004954808b024e069c0dc85e1038e464c03383870cce4b641924067a552022c8c98127034e022403381b90abe156c2f0826d000204dc21f803b251e103441e8192826f050c00081370c860f0c1ed905d05660f2a1e1c643078614b4840440d8c8618641e1852d21690f1e30085b8824f049c1e381170357050c3c341278bc2049c1e381ab051d0f2e2ef870708510f1e077808b011200ec17a80ed03ed0f1617a80ec873f07b4185835b188904f607b8441188a01dc0fb4055827a01520f0c40d079607740f083c712ca4912159c2b30a5907e615692c30b990156058857900a9071e1cf81f9019e036406a8163038e09b488f81190f2907e613681c7073e0f14045808902c614e40cd85330abe1d743cf84f103a216640fc8945125a1e1449943c582c6181c2998cc2873f182408c860926261824224839f01160a4a1cfc5250a7618240d7855f0ab614cc0458089038e14e41368117028600b41cf838709e207da1cfc117000210b4044839f0986139429583c30c320f12295c117035e09b40a1802d011602240c9852b03a2019c206452b83264b5400081070a561d84758921122aa320423b8c7e873f130c1cf4609809609b40e382390c0d104696584108c0f14ec0e240df81be0ffc1fe8b1a8be7050c016433781da0bd401d417584a20cdc10f824503aa05d41d4833c866f0d5410185ab066d17b60a1813a8b9b119c8b6457fa5961a24171872f0afd0eb620e85bc838f012c2f04181838e0f8c00083ad161e06042e645e784da178e2f1811e875b0eb43b990d68bc317842f1c0f7007517861368b40875b4a846c782ff075a2da22efc707166117662669312851f0a3c01d434380024b621a0c3411fa60d0c7f445cd89e62df22dcd0df25b215ea251c26709450eb62dc91e510a62d5443f84c0872b45041ca934a86670ccc1d645c59486163452345c387ce0ffc5ae45c1965a163459945bf89ce00ea2dec91918b9128e13288d08847108c25144ed81c6011c27643b58286094c1da45b783860082291c5230a8516d643887348b53209c60f858b18590fde615914f16d50e2e18587550881031e0638d7e84ef09dc1c543ef87ee0fba2d2c27d1169168e357800113191686357800112d9166635780011281164e3a8891c8b230004451458784f6208a2c2c61b1f8512e613584b884ff09fc412457b82a21fd43bf88b8880719bc338885c86bb0d7458d858d162d0fb69328e7c8567100c15983ed15dd15d6145802e87ef0fdc1f6840518910d762cd858f18f907d60fa835c8a47087c0ea81db0a410cd63288302826704cc6b985230669121624291f8880f)))) (q (q (q (ReplayFast.packedGroup 6 0x2554029823909661474014846700ed060e01d83770c06038433382fb05b604b408f92d902a20c1407b8427041a060c2a182930a8a148400c808d023610ec23684e88307047c01d83770c06038433382fb05b604b40a88651122a20c41808305084e08340118e9103060f8c0c5808883073a4439b91671d260f34455877f06ba0acc31886dd1b6216f2096c0e10cce047c107812d075a14a4148857e825b083c070811f004600ec8b383770c06199c328891510620c0416682fb05b614a42bf812d1be61cdc0c180b709ce08ac13985c1039a0bc43ef91f284e73a445558e92845716f495684f912b904b6070866706ee180c01d82fb05b6083c08f802322ce12ac2f58651122a20c4180820d0afe1cdc1158273090611f473f82c10b821f64766812d1d7d09ce241847d1d2908ae115903108fe3a72115c27305fe3b7c7458f051dfa396421a845d0d46203440a84030f9208ac34785bc85ff11fc7fa82bf0b821f64854812d2111083e07083770c06194448a8113041e434423f8f00841f120c23e8edc81c3083408f803b1062199c96c83770c060c1430682ff0046459c328891501c2104c107924e81c300ec16d8537041a047c418866725b20ddc30183050c1a0bfc0a88651122a109c01180e10dfa3f3c455877f0ac20ee437b82b281c314dc070826d870e062e1c2818b064e09b217fc651122a008c2db8da51ab21e2429b81fd053d0bee3ea90bc853f105c14ac08908e5097e28687110ac1047e328825f052a199c49d85a704d603dc06c811f084e036447a826b00b2464214ac26b0ca2199c06c85a72539097e944866706ee169c32d860309a50836300837684031f8417d41b38046008404941959e323f2417590cc830b1414106409386fa1564049837d000248fc0118195084a065c37b839b030a3a84011811903660a7c48b419580f206520d6c799102a11720d1c2ff1fc506560008c770046068c62a877304be10c440187ab24ba1b2a049c37d008a008c049837d032a008c4e785591d5506561be80230dee1bac1dc81ac8127065404941ad800248fc224845b06fa1bdc37781ad00461d9429c8201036614ec11642018dd608020d6c00106fa1bcc6ac86eb18ee1b7415880790c320a540d680230002068c62a825f0ee60f141a98c9a86fb00044488023034601e462a825f0f5e482a14ece531d5a0ba4742427f8bca3d5a125ce7308fa39a20f0c40f03c1084e28392e7053906d62d3881c835b3f8c23b8fdc835317fc084415b82b606b47cf415b832206a4011815b1cea3eac7d68477139e3e920d4c15b035239d20adc15b1f5906a60d48faa835b3eac23e81911f5906a696b81911f5a11dc7d241918d36095a0b9c03f2629056e2418faa8267394c0d68f5881c313342d380a7882e029a063c7250b1a4542052c50723f5025e79a81f11f1501c6897827f1c4501be0f6835b00de0e7a033c07100ce14ec572831707f6011c0a181b5014a21046c08097035211d413787b4812f14ec26a407180ce038c29b8ae5062e0fec0238135028606d40b98529052212ac05280971082469429d85371b020f8c038869b033901c619f8a2104de1ed495680c71076432a033c53b062e050c10481ff0d5e01c406985370426496403e84d5008e056c0b185290cba197c03385610e3e0382033c19100cd038629d8aa68157197c125828c80e3011c07080ab0a6e1abc294880910e2050c27682491aca05bc109853d234a3874333933b149201c41de81330a8e16a4364856f216501c60a184ed008e0384333852f1b5e058c6c0853b00621df41be8071154d0f1e18b803b0d020c2a1e2c0010346150462a40e587de039460e8bad07ce304a072c0e507e60ffc60543c38b16217a1dec1d902660f621d9c1d904d2102c62584c925310de60118001039a29a20dbc143036d0dce2e18d66839b2d9c5b082610399096e3ac87510092096a1a5c069008a024219bc5fb0c750c8683b832120f20cdc2418eba866f0c8483c9077066e11f4836804508ee41c404781c320c1023e035808e866f0c8483c9077066e11dc838433786960cdc836434b864241e423e9076866f008c83b832120f2120c4e78eba86430c8434d8530864341c4190906d20e241dc21684791d750c862389076836b06d401184be812302440118092862717fc9694245891a13441f2402d801e00b494341bd837a36020d9c11706e506a649c8213036606a425b40f181e204f211ec24504790bfe1749044844308741b5822085ef09948814157848607640ab4225844a4b2c9174105860e0412170c68121bd0ade011831682231dbc08886ce840b081420e8ace822308c40884205840a000428389f885673f3c2ba42b18002095a14fc0b108750a4e149859b0b1e2dfc28c8b8485272afc563851905110a1e504850707a904363ce810c830f09f40c3825185c60b8420f825080e70d2c6ab402d884e069c3028651239e46248d29193001e00443c4883100021a0434d82870efa0ebc1d5871111ca0c8422a83d7060619a4039802d21b609ba039c55100e50a1e32886052326003c3c4883106020c0c34e871b2312109c34d8681001a0a4c1eb824d050d0a4e5e18427034e03c409e8aa6851f004400c80908517152c4604287877225dc2b0426d877225e419e425b87320ada120c98707da0bb43f3421b85ee) (ReplayFast.packedGroup 6 0x139c04f88ef0885027e31485d7234a036c069801d0a3e027c0ac815307160a2c037409f8762027c2ae81a4808f00043be869b005a12d490684cb0eda2a9a016c69b024a00b4023835f0d3604940008809008e00ec1838ab1005a038c05091a5057636541d585ed0d220782023c69b024a00b4000885901421a5c07f812d075600ec29780a70056011c6b28440814f000405480a6825b1a6c092802d0002028429788090abe0ec443b87e481ff049434b826c8143028407f81259116135207fc0010142216440486970efa02ec34d802d01fe0d9c211833b024a0f241ca803b06a214bc3eb40ff8d2e1df400083ab0a5e1c3c17880a780fe2a9a050c6970efa02ec34d80010d5e1344265865d096a197c1468711045602841d5803b05e203fc05380db01a600a4195813f0b69029e1ac83ab017604d43f882da814300043be869b096a483405380010d5e197432f871104561a6c3be8697096a02ec14684cb09a2036c069801d01420e4401d862909ce04b40d2820902e904b62a5846510e200a4197917c814304c4050809f043d03e607c812d2689062e302818a84bb09ac2f1423188da13840f74037806e27220d2c00508d1059e041825d10a621543d5866b034a08c40b342fd91d20bf40ad834706410bf61a487e285f71fa4810419f8356067c99d4037888a1c6c2db80370e3616dc04a821900760bec80d928f03790bee2ad81b9088a1164664854905f6175431185bf094e13840d581270af24d3c2a142fb88b233242ea85bf0ae613840d541438b6e12ac38d93131392222c80d84bb0d4d00260a18008815b050c05640f1828603c209ec143027905c60a1817082d3050c0b440d78286035a17cc1430acd0bc60a1832285b7050c25642a782860a9a108c143042104b60a1812c8587050c1e042b38286243a00ac14300290a960a189588547050c46742938286241213ec14311b109e60a188cc84e7050c46f426d828622aa129c1430f7d09360a183748497050c421423f8286161a11ec1430b2108e60a18762800f050c00340058286001211ac143058508ae0a182a4841f050c129420d828609320ffc143047d07ce0a18234829b050c0a641ef828620ba05dc143017502360a1808c80b3050c02c402f828600ba020c041108d079e22b82e91d51031e06388ca839b141c40f4159828607fc0ac82090009059e12e922c819b257c10280cd02cd071e8798930837b48fc0008a48835b2a6c0118a3c830701140c1402b870a00ac1c0417b8a0a288a016c143005903d60159188813f09a41d840098486076c00440378562272480d847d056204643538107009a3f8c80d89c9097600dc82281a3035a4bb204dc09b03e607c479f409b8a2e42e203fd0ff00760f1c280914880e700d401d4051a51e00ea016d135023206f2015c07f0c0a01441b4835706e2464c8d2871b005a2f0c006802b038e03d40bd81cd0d36493c73c81e701360bac102869108c2027c1df8073143a1fac27f8d5483cf393c23e8e58839b0da40168605232600340e3831681eb2f0c1b7835706d20144302807f234a1c6c0169193001a071c7698143062e00ec34d86970d3a073442180f5098e0f6417e824310c9073601d81430eb220b41ad88cd154d03d618b869b0d3a00ec76981e90286210c26384e7249e15b40f780f509ee394a0e3c14300020aac188882d039905ee75b8edb1df63b4475683bf101645d4039407f86de0da4302807f038e46948c9800d005a08f42aa817b0cce19a432682a5105a0f1a0e3d1a506de0da486d807e82f7469403f807906d20dbc0e3407f86d200b40bd8bc300f2181403f869b154e050c01d806f0a9e254c152407f86d21814016817b178601e4332864f00fe4c84862831100da21920bdc369178600b4107817b0bae083432e91930022003c00680790c0a09e434d86970d3a050c9278aa701e211ac39e81e70076040c12682a2841f08345e18369005a01e4146820f0d362a9c313834e841f083432e8915041a00045e191a5232600341b4802d00f239e49278aa708d2156c44682eb1ce2120c23f8f4a841b181418b8369234a00b48c9800d00f20aac188882d22be07360e683ab0829073600082ab06224b6415d405186de1d3438d919300a206c61a68f9d069a120c125418b85560c420c1c06b012104c609888b0811f0114047406d80da1e32026c001009905e629c832482d7174417c41558d06055209bc65f08dd04b61358726823f29940118a068187172c08b81b321fa1d6c43440818102306c94d40bf8186081405f8a0681a303440d840e182f203844ca899681c30e247fc40c7818e423c23c8ec8818f11dc2418ec0805b00b48c9407d80460ec203bc1372131013601d8301084e047c10680230ca209f4418891500ee16dc6d2811d25661e24070807d009a022406381fc80fb09f449d807d0df90386011803b00ee4acc08e8da501c20ddc30192d902a2194448a8831060a109c08f820d025a16dc0b586fd0a86349c239416b84fa01f4940893b08e504b63c485b704fa0f8c044816b018f0dfc1e8807c80ef038408f80230076459c0a886670ca224544188301060a109c106812d00ee3a6c063816b87c60224136816a818f45341bc8b6b018e47fc5b24077825a038401d83770c064b643338831060203dc13e82fb05b6060c8ff91fd2596)) (q (ReplayFast.packedGroup 6 0x1c6c00c919504e6175c312891f045a007414a40198c7200ec1838019013a081c2d38387037a039483f401986620a7a004c0410002025401d830703561a5c2db869d00920d8c21981bf03720a3c38d8543091e4a3c0db855b0012148402a84dd0d8e10ac02f8019037a05ec27792d5017a3cd2020c317009a00ec2db871b00ee010480d835b0365010618b8119004616dc38d80490082018496a866700ba4b648ca85a70662105c0f0861080bb199c18b80610046211c022811900d23ac40208da50076012426980d30a86024c2db80491026008c0208119009a1c6c1578d27267201743c8833104c603ca069c0230ac2150c714854b063501860118847008a04740348eb10082045c026803b0b6e012418a81b321fe123c037876d225e193c03085430c1a15ca03bc317009a008c024807700d2211c0208eb1008a034c18a81b30276123c306854281a70c5c0118049009a01dc4238045023204740348eb10082369408b803b0b6e1c6c96a80930cce0f541c38383066201843c882070876085499c4093a5b2465203bc317007616dc188835b02be024c03b40ab8046041413b40a98a0e034a04cc10b1fc60d4c85040718ca20c0c49d81aa80cb0a3c301804508660b8422040498a72012430080710cf214d41bb8213023216ec03283c680e30004038829703861a6c02486010a72026429a84190cd205cc01b864d0ca2017c0828527026609fc59340718002025434b855f0002086414780710d5e19740e18601009213140d781bf03720264293869d05260004357869d029a132c2638275014201742bf8bbd25960aa489d40a18a024a3c31182fe80e314e403885bb05c901c60008219051e06bc0248539001a019432e80010a6a134c06e80a1078d0126024860100d20bec0e182790abe4612024c27b0a720d8c02485350d3a084a024c33f00e20bec011821900d202441b18601038609e4669827b0a7214d42ad81790426134c0f685d50c4a01240a480ab087501c617d802306c601a430081c304f202a40dc827b0a6a14bc190920f05764cc4038852700de0c3c48d414989324a3c39a8149056909e613d85d704f20aea17dc535094214e417d84d3052e199a17dc6010c9e198c14bc001012909e62ee86b3129109de96a808b070e13bc11bc3e305f610f20b9c037000205cc3278219094e02540dc82370467000405f8f35020b13f426d40ab8d5e1d642be80ab020a06aa0f5c023077105360a69330817b02f4515418f831e2da2073c4d71a1208bc0738850831f07ac2b2818f158907ae5c581eb170e000450a823309f62dec2818b7516d2099c5988ee7100e09dc42b8b830b1a0a5a119cb6904662cc20f5c68d062e2da459881eb0467492c5c541eb800214145c3418f90722e2a09ec539070d04ce5bb82330b36160c0bd40a981521882068c1f50446091c102400b8c064c640f586670d36063c14582d9223e113c89f80130a7214cc29280d101c204cc84b8ccd0072002c09e8fa0831f234c0c78603089e003488f913f2632199c34e82790eb2092a13cc03b0d3a1a6c000822b105a0f1c1ad82430aaa09e41ef84851101063e301844f001a199c4a9822b105a0f8c0f593190d360a2c74c818e864314bc2d242df8ca2350416f420184021e6a18cc77d0969023e0448417011d0c5699c81b281c70cfc0718c84861f329c65a8a4882cf141c0b392bc861b036c0294195a19a065417382ed1e55064e04389f481070214041854c811f064c18785250a7614e42ec830d00961c6c047851083270c3c29d853900021c6c9068193070e029483f430f861a16fa047c1b319790096012808e860b187434d903685ff083c18180ad0f120c144b485f285f33abc6ac89b0825704ac11142f193de4bca145c1bd0516004c0658cb485b7391472a8e5b0072390a145c01305160c3c1d0428b802606f4275917280a301440de426f9dee15a4874423387862dc42cb8b84843f1c743bf413d88f611e47d440138c06113c006801312a604f434e8666827b04f42a7822b0a260ed206fc0df0465084e33392d902a20c62105c7d91a9108261b98d5d1acd060e04280fe82db090c0b6410b9f16042c784820900963e1a085c18304123e1c2418f8f17863d8c34d85fd08f204247c48f710a66186c15f8f8d227a0cdc25e858502b617d40858f75009a33dc8f7418383063992104c18308fe39920c1c1911f163e3c0c1847d1f0d060e7c5842d1f1e11dc0c18f8883ff38748c241f3887239ea0f0c04d048d074e3138075047d061e261860309d6254c115417b95f610741058afb000227fc2838d8f040a0ffc5854175a03a428200dc02307620e5c00d41599b1e2f3a09fc10d11b904d62f6826f0b3a17ca098c773042504b61aa81d2824b1dcc38240d78706102c0ff40398072035a07fc3150b36163c52b40e388460be40f940d78d561f1c3d287c110560d4c66891250b2a44aa069c265074a237204bc097212d00661ce8625057600640ff40a985ea03b431b40a787620abc18840a184d202b40c3409f8a0e05ea033c24d0575011e06b83b8806f4c4c01b402d805a1df4384820f008e019c000855f012a1352033c7190059011e30084cf0cd100b6025877d00021a5c01684d1008e0a3403382a2808f011c00086af005a197432f871104561a5c3be869b096a132c05086290076) (ReplayFast.packedGroup 6 0xd60dd8011048603d400280230096032c299933b0abe038401a83e3082e104c457836d079e079402185e9095e25f4144827e808701440e68a53008618d4401887f04561b74092405180760bd4028827f03060a72028d2ad024100d644080df0416127c31a82051442026c7d44029846a016403740118abe00440028023041a03a401480bf031e04c42494011802200a634d80f500460704106803b066a0c1c08185d31d322884014855b034900a602e80e100960ba428a4011800a00ec1068103060e0cd4105865f0d3603d401186af0bd210f4003841708260d5447b81650eb20f742ad806e800f091c8bf924e800b1a6c1348005000e00a40dd852f00a200d407a803b0d3a1a5c0338e9900ba043c0458603089e2204008806501c5019e18385ab00cd00a60118007000a076c285830f037607640ea80f5006a387420780e50676157c29791b503fe10dc05c808a800f00140dd8007003b1a6c02e400784d200d4038400581ea09a40dd80230d5e001c32e865f00761a7434b8073000a03c400e8249066a4d5c0da80fb00de152c014830d01b613341108070805300a41c581410792103a00ec26903de00740d240738486075c0ab876d03a6032c186401da67617cc26384cb1985001e01d869d0d2e09a470e852f00e6119c003854f003901ce13484e70c9e43c4002823080e3012c26684df043901ae1208483032901a640285c9163d01961b682d303fd018e2cd80e680c30c5c5b38061158649bc5c440618cce2e2413580d90b4e01841f183eb231a2d6a030c599229a363c2c6813b01862e0202fc69d054501760018aa680b31964057405585b20424802404f819a20640444049979e2fcc0248bdb0b2e1252024cbcf092a01641f1804f179e01245f482b7150205f42c4805d17da076c966805480b32f3c8a6805917da01762c68bf280b32f3c0248be9056e2a040ac804f02fa16840618055944638ac597404f840a013c2cd8bf2809f2f3c0c0914c809301242ad8a808093013c024809e809f0124511855917e209846cc88550cd60204597404980922f3c20e8003030a1edc0cc404980922fcc1028bcf1a22201c42b8254809315645f8403d8b2e00f450b850316d609943bd91f4807b00041c940378bd202941418a20806b0ea41d78023033600d402e805f006e16bc51280a3143500de50f8bb1039e2f4201ac3a9075e058c1348023033600d403d8589007a01245068a35148a18d437184c1110621ec42b87ed213e34ec11481cd09fa0e3c0d6804f006e139a024c03d02c609a401a807b0b124a6405b802303b20ea41d780490ee6141c46e8131027e214c0748085106e21fc0f78b51019211ec10d4049831e021402a8507021a16ca01ec16304d200d403d8589092900d61d48023009200f4030841d228a200c43f8035059218d402c40358eea28cc505914504ce13cc1f386350ffe28dc6d887f3006a1d243a58a2724660b3c117817680c316bc01e405980e617a201ec0490752008c02c803d00c22d440428a3480c3008c02c81630dc6018450686350ee637440648229110621ec43e88570fda1f742d8838f0b120afc22685c5177a02dc17940618dc602143b992bd238e214c23d88370ab6086a02cc0730399013e506829b145100f602483a900461dcc0328a0d147228d445b86350dc6018c0648dd11452220c43d88850452089c42b87fd0fda1fcc3e9838d071e34ec245848900c20b2c18f8299054216242fb803d08a20b441f08a3f08a629040c6804f078e058c011881d07c648f4523404f875e0cfc13481e9033602b4171804f0d721e840a3805880cb1dcc054849700ca073c5fd80351865019659d803516c101261d483af0046063c0328a45010a141c024818f148a311c0348055225200d462b404980462914335885500924af2034cbff02460bdc07582cf0401019620e807314a5018618e817f0719017e011819b00ba18d40c48507144901762578507023d01660b18445038606c202ac26704ca2912024c77b03f50116183824d047d0106029851a807f0dac1b68542806f05841d940338586049a00cc507022100263b081708007064401d85b70e36012402080010d2e1a7404a828f0432066c0dc81bf035e002400c803f00aa00dc0a1810b0d4e3f8432e84b5006607c42ad8003008a01943c4825103fa023a001c1751fc2042c80d82d71392150c15184470a4220542b191ff0f4e167c00186c514a5015601d804100021a5c04a81bf001200fc02a8019035e06e42db804900b100fe10c828f007e49ec09c83650881016634e8001051e1a5c01d82f501da1c6c02c865d0cbe0174273928f06b6028401a806b23161cb4078405d843217a496a8287070e08dc1c140598002041411992d50446035c04540558082000404a8009035e06e410c803b0b6e1c6c024921117221bc402c4019801201040008095035e06e410c803b0b6e1c6c02485330ab6006402a8b9100b304dc20c803701550156024871b0b6e00ec020869d000202540dc80090a66156c00c81bf051e01541c38383045a01c419e83c900b20d6c484405580921c6c2db803b0082000404a81b9001214cc2ad8019051e0ce417e8287203600dc93380a48033175c664928f05f100260208001012a00ec1838009033e18e40d5806901221a5c2db869d009210cc0d781bf0372))) (q (q (ReplayFast.packedGroup 6 0x1c3c1db856080131a5c29b8589004203d43a68005000e002401680950022003c32f86031d32106c3fd8e71095e0bb406084a4801f00140038021012a03d43a680111d32002401685890d3a1abc00780150cba1334388822b0e46005c1f184a307ed005e04a924f0ff639c417684ae802b3874297824b0cd21bac327815508cd0046004855903da003e004869d0e9a1c3c107800f00b90026299800700420254004800501ea1d340088e99002a0eec927856112ce082200ac017077500460038021012a002407a86af072e0044122803b00a60c1c156821103ee09f2008c69d00120e64107802101ea001c35783bb0fee00ec152860105a9003e30191ca801300841dc4005807600ac0048005098600a432f874d05c20054007801f016600442204015800e00ac2f4801d002a001400480290cbe19743a684a9006200cc2bb88e50ac100ce004874d0052001400a801d0056001c2f480310cba12a426384c30afe01bc02e40318cba12a432f82e1000e025426384cb098603d4357850d0a3215fc115873f00620abc81c4031861604bc0b6803f082100ae00e8009000a00a43a680070d5e197432f825f093a126433f8095098e132c26180f50d3a00c42b0803b07760ee4015887702d20d6a018c0070d5e097c115869d0cfe1c642ac8007012a03d4357803b251e01bc0f686891f9e05a446b846300620ec4498924f21e60222018c15d02a500760108028802b002400280290e9a001c5108491003a127424c84c70996001c04a869d0062197c32e80f5000e1abc01d83b107721404388822b1f9e00544fe92ac8063197c00386af0cba025424e84990cfe131c26580f500764a3c018882106c2231c1ad8e9b1f9e05a40e392ac806319fc003809500764a3c32f86af0cba0d8424e80f5077600ac1ad86891f9e01642b0855102d500ae947867f093a131c26584c300ea0abc0a6815d008100162df8004802f04b42b04005800e17a451080290b6e0014004865f0cba1d3407a86af0c96005c0528037080a038431c8e930076103c1d883bb11ca0f341e4917911ad005e00380090052192c2f48a210b6e001434b869d0cbe19743a680f50d5e00ac31a84770906294c0168711045600ec0e684a30e460ffc2179239100620042c487d10fba005c14c876d065a079c163401789a614ec74983550ab21494225838b059a3f3c1e682ef002e0a4416082a71d2d00ae00380290c9628842db80050e9a17a40e684a307fe10bc40187ab0ee213cc28389f3010e06843568ed5149a0a642ac812c8053001c18b4009837a001c653828b0042009c34e867f007616fc1ad8351251e1a2439980092281009e34e852f1c3a19fc07a80070d5e04046ca806d0c9e4cc4274866900ea07b46e3882d0ab20eec023803304fa17cc0b787f70ae20ca48bd4021800e00769068004802b0cb474d40078686001c000804d003a0c4481b86670c1a1334008c63900b9001e0118021003a00040268311002a0ee41cc803b004e18e432180110396061c00340278002013400e8311004600541dc80f5002200c42b0886d0fed005600e826d0002013400e8311002a0eac87f82dd0eb21d3c11e860300b90056000804d003a00ec00881a700460eec053801500560044000804d003a0c440118029011200ec053903707760084136864d0cc6180c2a1848f004d00ae000804d0076007401180a7206e0eec0148011004214ec2ac806f0112009a014c03b01ee008c010805707c9007601d80f700460084000801d00ae199a00ec0f50022185c01d83090046008400e8e930d2a00040a28e98803b1a5430b866d002203d40118021009a00048b38667003601840c2886f1649006e0ce84cf00d6091a008c011009a000400d801d01b2033c13580d504064c8401d80450621007600d824500960044026800125b205444c5841708260db41b5811b0046000401d8115062236542a18239011a14841e78559043e011a00dc01100460084026800101de178c188823b04d6006c1aa801d038a104a00ec0230042178c11d801100020134188874d003a199c2638864803b008c01085e304760044000804d0622006c1b5836d0e9a150c247805c8023008c010804d0eb6004400e80ef11ed0076008802300420972008c00124d6091402580010ea61d841598413002207740f2803b06120e9c03e81eb06d605441bd854280231d6c02688f6800f4a3c026835b00ea0bd4076806f01f2139c33384cb01de013c92740058022090c002933b000e14cc34d855b00ba119c01d869d005100160088005019600740f28413019a1a6c927401d802202c4065864f0376090c07a800500461abc254869b1be619fc02984e9003a105c45781f70752118c03f401d819637cc029850b098e02c432784a9003a0334927401d848619fc27485ef08c6017c14640078376004412180f5000a066c99d80070d3600ac2938051008622bc328880f00b20f4416f830106823a6429c820b0295001e34d801103c607943c48005019a104c07a8023003a03142f48006803b0014066841301ea3a4c31c8035003900ae0088243267606ec07a800500461a6c02188af0ca2203c1e8802b086e022405280b907a9010e00882432676008c34b8043078d014601180050022090c99d85e900a2141c07f40518022090c99d80f51d361a5c021c63910ca) (ReplayFast.packedGroup 5 0x2d3c2c68b4a8043199c26784cd0c060ddc3fa80050a720e0c00f802119de1424068402189d647ba00fc539000a14ec17e401d800a17e402a401b8c364cd49a940198256105a005c5390015005629d8014802f005c00a80051786401418282d8802f0054002842d17860d2c80d4015800a421a007c003001d00462df8024801f002c29d800503e600440078017099a130c29280151d8a0014763814f0215005e00584cd09863c0c0ad8ef3029e149477f40159de239b401c8eee8023002c29d800503e6003c26684c31d063974744814f0a4a3a1a007c53b0016133c2668e570a4a0b6a005c28b00164c4c0258603089e14942b5400b9786002c002828b1fbd002e9898603000a0a04005800f05161a6c02a400f8a760014005810b001e0a0498980130096180c74883f5211e0264850805b0bea149484e8129065a30240d182712125002e005803d0a660a2c0029096801f0014007828b0a66425a007c53b0016004c02580050a4a003c162810b007211ec846400f9e7212f484d40098cce0ddc00d400780723d52002c0290e9a001407a800f000e000c74c4007802a0f8c00785b7000a0cb40088009004203d43a68007002e006c44640178b6e3a1477c8ead05ce12c431a873903121c6477d4015800a1a740108697002a003c2db832d01ea1d3400380b9002e007414e8407090e0064258401d80760c1c0108007005a04d41cb83b8802f223404380850326492c4f84011800a1a740108697001e03d43a685b71d320054008805d0c06254a00ac02f04da011c12d4011800a003c07a874d0b6e3a640108013004e18e2004c00f001203d43a68005200643a416280031ded003e004874d000a000c0078011007a0fe2008c26f0026044a007c003001e0cfc0028009004203d43a680070d5e197432f80111dee400c8748ce70f821f2c24090cb099e097c446822b04fe49a41968901102240d2008c0110006003c19f800501ea1d3400a8f170ff6130c29d85251ffe3dac0a79000802b012c3fd4011800a001c0108011095e138c0c78773002a129434e865f0d5e197434b83b906c2231c01d84ab0006003c19f800901ea15840cb8863003a263c1968307055e04d439e8016803b429426184cf0a76149444740158042001c1ff8a6902ce2832008c00f0012001401684af00220f8c8fb87d8802300840028007094a25f420e876f02ce29a2007c021000a002407a800f045600440168719003a00540e4822303ea2ad200ec011005a0014010800f0456001c04a80090d2e1a7407a83e308be103c21e84a5228209fc00bc0830539005625783d5048e0d141e986bb1065004601083ba801f)) (q (ReplayFast.packedGroup 4 0xc00080190022012c12b89b08033013400080190315006e0018001178626c41898e16803300040d48017800602d2008c04d20410036002800100c200340018001003a0b62006c0010092001402686050e36464c8d282ab062203bc2f1800d000e09ac96c90430cc60aec175864d135641fa004c009062d001e0018007088a064473840079e8a14e47a2800717863c5a003cf5b1e8a14ec78680171e8a14cc29280071ead00260018009000a1a6c06340098d3a1a5c002801100061354005865d0a761334261852507360064127800901760a3411a82850b021cd41e4813c803300648c48011003e17e400d401f80060044000800509aa002c266853b0c720e6c0048e91044a17a496a8025212d006600880050a72135434b869d08b2156414940118006001426a800b098616fa007c00f07ea068c162847b1fb9003e7258ea305d239ea004c0090d360024005865d000a14e41c1801f0d1a168c0008603088a0c6400880a5002e003c03c802114120bc45a7864500d2018c8d185ad0031008689789490ac100661298ab48023002c261865d0002001429c8383003e180c65a84e7267609240ef82bd002200142d68e9105e2003a004c4eb000a14e41c1801f0c0619e4333815106ee1334267802104b2095c00c812b01a2023c00481f8804b) (q (ReplayFast.packedGroup 2 0x1c00080170016012c27581010eda003c0c2400b8016208402e400b8006001c01189ad018e15845e182170026153c22584491d22074487f80750c4e0ae43b68639074603f424d8332800f001415890990022003400d86331fbe000c7618107213226c424085f1009614cc0058015000e025c2558e068023) (ReplayFast.packedGroup 1 0x2400282b10002000c0308505000d000e0018001009a002c748860521be0c42005c04d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30110 : (runProg 6 (evenMask 217) (s30110,get4 s30110 0) p30110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h28 h36 h48 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30110 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7272 u104 104),(R u1 Z4 1)⟩,⟨Z703,Z4760,Z703,Z703⟩,⟨Z1516,(R (R Z5463 u96 96) u126 126),Z1516,Z1516⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6560,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z158,Z3861,(R Z7640 u28 28),Z158⟩,⟨Z864,(R Z4949 u86 86),Z864,Z864⟩,⟨(R u36 Z1834 36),Z5918,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2841 127),Z6755,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4136,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1156 88),(R Z5145 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2044 48),Z6118,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6878,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4366 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1337,(R Z5304 u84 84),Z1337,Z1337⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7342 u28 28),(R u65 Z29 65)⟩,⟨Z721,(R Z4791 u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5557,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6630 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3902,(R Z7686 u28 28),(R u1 Z207 1)⟩,⟨Z926,(R (R Z5011 u96 96) u126 126),Z926,Z926⟩,⟨Z1918,Z5988,Z1918,Z1918⟩,⟨Z2912,Z6780,Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4188 u126 126),Z406,Z406⟩,⟨Z1257,(R (R Z5195 u84 84) u86 86),Z1257,Z1257⟩,⟨Z2135,Z6160,Z2135,Z2135⟩,⟨Z3119,Z6929,Z3119,Z3119⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4452,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1389,(R Z5331 u86 86),Z1389,Z1389⟩,⟨(R u106 Z2379 106),Z6412,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3412,(R Z7138 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7425 u28 28),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),(R Z4853 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5654 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6708,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z263,(R Z4046 u126 126),Z7735,Z263⟩,⟨Z974,(R Z5068 u84 84),Z974,Z974⟩,⟨(R Z1948 u54 54),Z6030,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2966,(R Z6820 u28 28),Z2966,Z2966⟩⟩,⟨⟨Z455,(R Z4242 u84 84),Z455,Z455⟩,⟨Z1293,(R Z5223 u84 84),Z1293,Z1293⟩,⟨(R u106 Z2182 106),Z6204,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3201 u54 54),Z6992,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4534 u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1470,(R Z5360 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2512 49),(R Z6464 u28 28),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3488,Z7191,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R Z7577 u28 28),(R u1 Z103 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4916,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1809,(R (R Z5751 u96 96) u126 126),Z1809,Z1809⟩,⟨(R (R u118 Z2800 118) u126 126),Z6733,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4092,Z7795,(R Z296 u86 86)⟩,⟨(R Z1072 u86 86),Z5103,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2016,Z6072,Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z6847,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,(R Z4278 u86 86),Z497,Z497⟩,⟨Z1321,(R (R Z5260 u84 84) u96 96),Z1321,Z1321⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6252,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3257 127),Z7040,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5391 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6518,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7234 u28 28),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7287,(R u1 Z15 1)⟩,⟨Z708,(R Z4770 u84 84),Z708,Z708⟩,⟨Z1520,(R Z5510 u96 96),Z1520,Z1520⟩,⟨(R u113 Z2577 113),(R Z6576 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z172,Z3868,(R Z7649 u28 28),Z172⟩,⟨Z888,(R Z4968 u96 96),Z888,Z888⟩,⟨(R (R u36 Z1843 36) u44 44),Z5958,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2850 127),Z6760,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,Z4144,Z357,Z357⟩,⟨(R u88 Z1162 88),Z5162,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u36 Z2049 36),Z6128,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u108 Z3100 108),(R Z6889 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4390,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,(R (R Z5311 u84 84) u126 126),Z1341,Z1341⟩,⟨Z2348,Z6314,Z2348,Z2348⟩,⟨Z3324,(R Z7109 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7350,(R u65 Z34 65)⟩,⟨(R u15 Z727 15),(R Z4802 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5565 u126 126),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2645,(R Z6644 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3978,Z7694,(R u65 Z226 65)⟩,⟨Z940,Z5033,Z940,Z940⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,⟨(R u49 Z2929 49),Z6784,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4194 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1265,(R (R Z5200 u84 84) u86 86),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6172,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6939 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,(R Z4468 u126 126),Z594,Z594⟩,⟨Z1423,(R Z5337 u86 86),Z1423,Z1423⟩,⟨(R (R Z2398 u112 112) u126 126),Z6426,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3432,(R Z7155 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R Z7437 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z751 79),Z4868,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1755 106),(R (R Z5662 u96 96) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z6716,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z271,(R Z4054 u84 84),Z7744,Z271⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5074 u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R Z2989 u42 42),(R Z6826 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4254 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1297,(R Z5229 u84 84),Z1297,Z1297⟩,⟨(R (R Z2214 u44 44) u47 47),Z6218,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3237 63),Z6997,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4548 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R Z5365 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6472 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7199,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7590 u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R (R Z4926 u84 84) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1813 u100 100),Z5793,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6738,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z300,Z4104,(R Z7827 u104 104),Z300⟩,⟨Z1082,Z5115,Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z6080,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3049 127),Z6852,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4294 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1325,(R (R Z5266 u84 84) u96 96),Z1325,Z1325⟩,⟨(R Z2319 u47 47),Z6260,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3263 127),Z7044,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4728 u126 126),Z671,Z671⟩,⟨Z1503,(R Z5405 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6530,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3557,(R Z7241 u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7304,(R u65 Z21 65)⟩,⟨Z713,(R Z4776 u84 84),Z713,Z713⟩,⟨(R (R Z1549 u96 96) u126 126),Z5527,(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u49 Z2597 49),Z6592,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3876,(R (R Z7660 u28 28) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4978 u126 126),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1879,Z5966,Z1879,Z1879⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6767 u28 28),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z378 u24 24),Z4160,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5171 u126 126),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),Z6138,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3109 108),(R Z6905 u28 28),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1369,(R Z5315 u86 86),Z1369,Z1369⟩,⟨Z2356,Z6336,Z2356,Z2356⟩,⟨Z3372,(R Z7117 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,Z7359,(R u1 Z38 1)⟩,⟨(R u15 Z735 15),Z4824,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5586 u126 126),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z4000,(R Z7712 u104 104),(R u65 Z238 65)⟩,⟨Z962,(R Z5050 u126 126),Z962,Z962⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R u113 Z2943 113),Z6790,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4204 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1274,(R (R Z5206 u84 84) u86 86),Z1274,Z1274⟩,⟨(R u106 Z2170 106),(R Z6186 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3165 127),(R Z6972 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4494,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5341 u86 86) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6440,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3439,Z7175,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7446 u104 104),(R u65 Z71 65)⟩,⟨(R u79 Z755 79),Z4880,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R Z5720 u96 96),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6722,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z277,Z4064,Z7763,Z277⟩,⟨Z1031,(R Z5079 u86 86),Z1031,Z1031⟩,⟨(R u118 Z1970 118),Z6052,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2995,(R Z6832 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z485 u42 42),(R Z4260 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1307,(R (R Z5236 u84 84) u96 96),Z1307,Z1307⟩,⟨(R u108 Z2224 108),Z6230,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3249 127),(R Z7009 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4616,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1490,(R (R Z5371 u86 86) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6484 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3510,Z7218,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,Z7604,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4937 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5810 u126 126),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2811 63),Z6744,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4118 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5129,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2034,Z6092,Z2034,Z2034⟩,⟨(R u127 Z3057 127),Z6859,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4308 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1329,(R Z5280 u84 84),Z1329,Z1329⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R Z7056 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4740 u96 96),Z689,Z689⟩,⟨Z1508,(R Z5415 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z6540,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,Z7248,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7334 u28 28),(R u65 Z25 65)⟩,⟨Z717,(R Z4785 u86 86),Z717,Z717⟩,⟨Z1553,(R Z5539 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3881,(R (R Z7670 u28 28) u104 104),Z194⟩,⟨Z917,(R Z5001 u126 126),Z917,Z917⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨(R u88 Z2892 88),(R Z6772 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4172,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1235,(R Z5191 u126 126),Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z6148,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3113 108),Z6914,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z562,Z4440,Z562,Z562⟩,⟨Z1376,(R (R Z5326 u86 86) u126 126),Z1376,Z1376⟩,⟨(R u48 Z2363 48),Z6348,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,(R Z7130 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,Z7392,(R u1 Z43 1)⟩,⟨(R u79 Z743 79),(R Z4838 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5607 u96 96) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6692,Z2684,Z2684⟩⟩,⟨⟨Z255,(R Z4008 u96 96),Z7727,Z255⟩,⟨(R Z966 u84 84),(R (R Z5062 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,Z6020,Z1935,Z1935⟩,⟨(R u113 Z2955 113),Z6815,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4224 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1285,(R Z5210 u84 84),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6196,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3196,(R Z6981 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z606 108),(R Z4520 u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5351 u86 86) u126 126),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z6452 u28 28),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨Z3460,Z7184,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7470 u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R Z4904 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1773 36),(R (R Z5731 u96 96) u126 126),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2744 113),Z6728,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z288,(R Z4078 u96 96),(R Z7778 u104 104),Z288⟩,⟨Z1048,(R Z5085 u86 86),Z1048,Z1048⟩,⟨Z1983,Z6062,Z1983,Z1983⟩,⟨(R u106 Z3007 106),Z6839,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z491,(R Z4266 u86 86),Z491,Z491⟩,⟨Z1317,(R (R Z5247 u84 84) u96 96),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6244,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3253 127),(R Z7019 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4648 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R Z5385 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6496,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R Z7227 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7631,Z141⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4943 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1825 36),(R Z5836 u126 126),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2826 63),Z6751,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4126 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1148,(R Z5137 u126 126),Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z6104,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3068,(R Z6866 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z517 15),(R Z4326 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1333,(R Z5289 u84 84),Z1333,Z1333⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨(R u63 Z3273 63),Z7096,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,(R Z4752 u86 86),Z695,Z695⟩,⟨Z1512,(R Z5420 u96 96),Z1512,Z1512⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6548,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3595,(R Z7258 u104 104),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7274 u104 104),(R u1 Z5 1)⟩,⟨Z705,Z4763,Z705,Z705⟩,⟨Z1517,Z5483,Z1517,Z1517⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6566,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u36 Z159 36),Z3863,(R Z7642 u28 28),(R u36 Z159 36)⟩,⟨Z875,(R Z4950 u86 86),Z875,Z875⟩,⟨(R u36 Z1837 36),Z5938,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2846 127),Z6756,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1158 88),(R Z5146 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2045 48),Z6120,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6880,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4368 u126 126),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1338,(R Z5305 u84 84),Z1338,Z1338⟩,⟨Z2344,Z6306,Z2344,Z2344⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7343,(R u65 Z30 65)⟩,⟨Z722,(R Z4796 u86 86),Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5558 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6632 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3922,Z7688,(R u1 Z213 1)⟩,⟨Z927,Z5021,Z927,Z927⟩,⟨Z1919,Z5990,Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6781 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4190 u84 84) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1259,(R (R Z5196 u84 84) u86 86),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6166,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3124,Z6935,Z3124,Z3124⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4462,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1390,(R Z5332 u86 86),Z1390,Z1390⟩,⟨(R u106 Z2381 106),Z6416,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3417,Z7139,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R (R Z7427 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z748 79),(R Z4854 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6713,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z267,(R Z4048 u126 126),Z7738,Z267⟩,⟨Z980,(R Z5070 u84 84),Z980,Z980⟩,⟨(R u118 Z1956 118),Z6032,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2976,(R (R Z6822 u28 28) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z459,(R Z4244 u84 84),Z459,Z459⟩,⟨Z1294,(R (R Z5224 u84 84) u96 96),Z1294,Z1294⟩,⟨(R u106 Z2187 106),(R Z6206 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3203 u54 54),Z6993,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4536 u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1471,(R Z5361 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R (R Z6466 u28 28) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7192,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7581 u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),(R Z4920 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R (R Z5752 u96 96) u126 126),Z1810,Z1810⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6735,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4098,(R Z7799 u104 104),(R Z297 u86 86)⟩,⟨(R Z1074 u86 86),(R Z5104 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),(R Z6074 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),Z6848,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4282 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1322,(R (R Z5262 u84 84) u96 96),Z1322,Z1322⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7041 u28 28),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4706 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5394 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6520,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R Z7235 u28 28),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7291,(R u1 Z18 1)⟩,⟨Z709,(R Z4771 u84 84),Z709,Z709⟩,⟨Z1532,(R Z5521 u96 96),Z1532,Z1532⟩,⟨Z2594,Z6580,Z2594,Z2594⟩⟩,⟨⟨Z178,Z3873,(R (R Z7653 u28 28) u104 104),Z178⟩,⟨Z889,Z4970,Z889,Z889⟩,⟨(R (R u36 Z1844 36) u44 44),Z5960,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2852 127),Z6761,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,(R Z4146 u96 96),Z366,Z366⟩,⟨Z1181,(R Z5164 u126 126),Z1181,Z1181⟩,⟨(R u48 Z2050 48),Z6130,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,Z6891,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z544 79),Z4404,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1356,(R (R Z5312 u84 84) u126 126),Z1356,Z1356⟩,⟨(R u48 Z2350 48),Z6316,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R (R Z7111 u28 28) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z7352,Z35⟩,⟨(R u15 Z728 15),Z4817,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5579,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2647,(R Z6650 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),(R Z3982 u84 84),(R Z7698 u104 104),(R u65 Z227 65)⟩,⟨Z941,(R Z5035 u126 126),Z941,Z941⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨(R u49 Z2930 49),Z6785,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4196 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1267,(R (R Z5202 u84 84) u86 86),Z1267,Z1267⟩,⟨(R u106 Z2167 106),Z6174,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3162 127),Z6943,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4470 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1424,(R Z5338 u86 86),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6434,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7157 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7440,(R u65 Z68 65)⟩,⟨(R u79 Z752 79),Z4873,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1756 106),(R Z5679 u126 126),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6719 u28 28),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z272,(R Z4056 u84 84),(R Z7750 u104 104),Z272⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5075 u86 86),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u118 Z1960 118),Z6040,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2990 u42 42),(R Z6828 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4255 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1298,(R Z5230 u84 84),Z1298,Z1298⟩,⟨(R u108 Z2217 108),Z6220,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3241 63),Z6998,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4550 u96 96) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5367 u86 86) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6478 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7215 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7594,(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R Z4928 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5795 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6739,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4112,(R Z7829 u104 104),(R u15 Z308 15)⟩,⟨Z1084,Z5122,Z1084,Z1084⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z6853,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z502,(R Z4296 u86 86),Z502,Z502⟩,⟨Z1326,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1326,Z1326⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z7046 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R Z4732 u126 126),Z676,Z676⟩,⟨Z1504,(R (R Z5407 u86 86) u126 126),Z1504,Z1504⟩,⟨Z2541,Z6534,Z2541,Z2541⟩,⟨Z3560,Z7244,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7321,(R u65 Z22 65)⟩,⟨Z714,(R Z4781 u84 84),Z714,Z714⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5531 u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2598 49),Z6600,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3878,(R Z7664 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4980 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R Z2884 u24 24),Z6768,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z4168,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5178,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2105 u42 42),Z6140,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3110,Z6907,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),(R Z4426 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1370,(R (R Z5316 u86 86) u96 96),Z1370,Z1370⟩,⟨Z2357,Z6338,Z2357,Z2357⟩,⟨Z3375,(R Z7121 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,Z7367,(R u1 Z40 1)⟩,⟨(R u15 Z736 15),Z4826,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1659,(R Z5600 u96 96),Z1659,Z1659⟩,⟨(R u36 Z2666 36),Z6662,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z239 65),Z4002,(R Z7714 u104 104),(R u65 Z239 65)⟩,⟨Z963,(R (R Z5057 u84 84) u86 86),Z963,Z963⟩,⟨Z1929,Z6008,Z1929,Z1929⟩,⟨(R u113 Z2947 113),Z6792,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4206 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1277,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6188 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6973 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,Z4502,Z603,Z603⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5343 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6446,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨Z3452,(R Z7176 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7447,Z87⟩,⟨(R u79 Z757 79),Z4881,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1770 36),(R (R Z5724 u96 96) u126 126),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R Z6724 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z282,Z4068,Z7767,Z282⟩,⟨Z1032,(R Z5080 u86 86),Z1032,Z1032⟩,⟨(R Z1972 u104 104),(R Z6054 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z3001 106),Z6835,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z486,(R Z4262 u86 86),Z486,Z486⟩,⟨Z1308,(R Z5238 u84 84),Z1308,Z1308⟩,⟨(R u108 Z2225 108),Z6232,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3250 127),Z7012,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4620 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6490 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3515,(R Z7220 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7612 u104 104),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4939 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),Z5825,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),Z6745,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4119 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5130,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6098,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u127 Z3061 127),Z6862,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z506,(R (R Z4310 u86 86) u126 126),Z506,Z506⟩,⟨Z1330,(R Z5282 u84 84),Z1330,Z1330⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7061 u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z690,Z4743,Z690,Z690⟩,⟨Z1509,(R (R Z5416 u86 86) u126 126),Z1509,Z1509⟩,⟨(R u49 Z2549 49),(R Z6542 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7250 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R (R Z7336 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z718,(R Z4786 u86 86),Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5540 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6620,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R (R Z7672 u28 28) u104 104),(R u1 Z200 1)⟩,⟨Z922,(R Z5003 u96 96),Z922,Z922⟩,⟨Z1900,(R Z5982 u28 28),Z1900,Z1900⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6775,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4178,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1236,(R Z5192 u126 126),Z1236,Z1236⟩,⟨(R u106 Z2113 106),Z6154,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3115,Z6917,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1381,(R Z5327 u86 86),Z1381,Z1381⟩,⟨(R u48 Z2364 48),(R Z6402 u28 28),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7131,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7416 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z744 79),(R Z4848 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5627,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z6698,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z257,Z4018,Z7729,Z257⟩,⟨(R Z967 u84 84),(R Z5064 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z6025,Z1937,Z1937⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4230 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,(R (R Z5211 u84 84) u96 96),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6198,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3198 u54 54),(R Z6985 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4522 u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5352 u86 86) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6454 u28 28),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z7185,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7471 u104 104),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4905 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1783,(R (R Z5742 u96 96) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6730,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z291,(R Z4080 u96 96),(R Z7779 u104 104),Z291⟩,⟨Z1063,(R Z5086 u86 86),Z1063,Z1063⟩,⟨(R Z1999 u47 47),Z6064,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z3013 u126 126),(R Z6841 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4267 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,(R Z5255 u84 84),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6246 u28 28),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3254 127),(R Z7021 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4686,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5387 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6500,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R Z7228 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3858,(R Z7633 u28 28),(R u36 Z150 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4944 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1828 36),(R Z5867 u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2834 127),(R Z6752 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4128 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1150 u24 24),(R Z5139 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2039 48),Z6106,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3071,(R Z6868 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R Z4328 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1334,(R Z5290 u84 84),Z1334,Z1334⟩,⟨Z2340,Z6284,Z2340,Z2340⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7097,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z696,Z4756,Z696,Z696⟩,⟨Z1513,(R Z5432 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z6554,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3596,Z7262,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7275 u104 104),(R u1 Z9 1)⟩,⟨Z706,(R Z4767 u126 126),Z706,Z706⟩,⟨Z1518,(R Z5487 u126 126),Z1518,Z1518⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6568,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u36 Z160 36),Z3864,(R Z7643 u28 28),(R u36 Z160 36)⟩,⟨Z885,(R (R Z4951 u86 86) u126 126),Z885,Z885⟩,⟨(R (R u36 Z1840 36) u44 44),Z5942,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2847 127),(R Z6757 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z4140,Z349,Z349⟩,⟨(R u88 Z1159 88),(R (R Z5147 u96 96) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6124 u28 28),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6882,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4374,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1339,(R (R Z5306 u84 84) u126 126),Z1339,Z1339⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨Z3321,(R Z7107 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7346 u104 104),(R u65 Z31 65)⟩,⟨Z723,(R Z4797 u86 86),Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6640 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3966,(R Z7690 u104 104),(R u65 Z221 65)⟩,⟨Z934,Z5024,Z934,Z934⟩,⟨Z1920,Z5992,Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z6782,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4191 u84 84) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1260,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6168,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4464,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1392,(R Z5334 u86 86),Z1392,Z1392⟩,⟨Z2383,Z6420,Z2383,Z2383⟩,⟨Z3418,Z7144,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7431 u28 28),(R u65 Z65 65)⟩,⟨(R u79 Z749 79),(R Z4857 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5660 u96 96),Z1712,Z1712⟩,⟨(R (R Z2699 u84 84) u100 100),Z6714,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z269,Z4050,Z7740,Z269⟩,⟨Z986,(R Z5071 u84 84),Z986,Z986⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨Z2978,(R Z6823 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z471,(R Z4246 u84 84),Z471,Z471⟩,⟨Z1295,(R Z5226 u84 84),Z1295,Z1295⟩,⟨Z2189,(R Z6208 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R Z6994 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z612,(R Z4542 u96 96),Z612,Z612⟩,⟨Z1478,(R (R Z5362 u86 86) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R (R Z6468 u28 28) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z7193,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7584,(R u65 Z115 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4921 u84 84) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1811,Z5790,Z1811,Z1811⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6736 u28 28),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z4100,(R Z7800 u104 104),(R Z298 u86 86)⟩,⟨Z1075,Z5113,Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R Z6076 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6849 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z499,(R Z4284 u86 86),Z499,Z499⟩,⟨Z1323,(R (R Z5263 u84 84) u96 96),Z1323,Z1323⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z7042,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4708 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z5395 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2538 113),Z6522,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R Z7237 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7295 u28 28),(R u65 Z19 65)⟩,⟨Z711,(R (R Z4773 u84 84) u96 96),Z711,Z711⟩,⟨(R (R Z1547 u86 86) u96 96),Z5523,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2595 49),Z6588,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R Z7654 u28 28),(R Z188 u84 84)⟩,⟨Z910,Z4971,Z910,Z910⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨Z2859,Z6763,Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),(R Z4148 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u88 Z1218 88),Z5167,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨Z3106,(R Z6894 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z545 79),Z4410,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1364 u28 28),(R Z5313 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2351 48),(R Z6322 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z7114 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,Z7353,(R u1 Z36 1)⟩,⟨(R u15 Z731 15),Z4818,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u28 28),(R Z5580 u126 126),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u36 Z2661 36),(R Z6652 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3984 u84 84),Z7702,(R u65 Z232 65)⟩,⟨Z960,Z5042,Z960,Z960⟩,⟨Z1925,(R Z6002 u104 104),Z1925,Z1925⟩,⟨(R u49 Z2932 49),(R Z6786 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1268,(R (R Z5203 u84 84) u86 86),Z1268,Z1268⟩,⟨(R u106 Z2168 106),Z6182,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3163 127),(R Z6964 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z599,(R Z4472 u96 96),Z599,Z599⟩,⟨Z1430,(R (R Z5339 u86 86) u126 126),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6436,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,Z7171,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7441,(R u65 Z69 65)⟩,⟨(R u79 Z753 79),Z4877,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1758 106),(R Z5686 u126 126),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6720,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z273,(R Z4058 u86 86),(R Z7751 u104 104),Z273⟩,⟨Z1023,(R Z5076 u86 86),Z1023,Z1023⟩,⟨(R u118 Z1967 118),Z6042,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2991 u42 42),Z6829,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4258 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1305,(R Z5232 u84 84),Z1305,Z1305⟩,⟨(R u108 Z2219 108),Z6222,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7002 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4552 u96 96) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1482,(R (R Z5368 u86 86) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6480 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,Z7216,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7596,(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R Z4932 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1815 u100 100),Z5802,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z4116,(R Z7831 u104 104),(R u15 Z309 15)⟩,⟨Z1093,(R Z5126 u126 126),Z1093,Z1093⟩,⟨(R u36 Z2031 36),Z6088,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3051 127),Z6855,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4302 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1327,(R Z5277 u84 84),Z1327,Z1327⟩,⟨Z2327,(R Z6266 u104 104),Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7050,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,(R Z4735 u86 86),Z682,Z682⟩,⟨Z1505,(R Z5409 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7332 u28 28),(R u65 Z23 65)⟩,⟨Z715,(R Z4782 u84 84),Z715,Z715⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5533 u96 96),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2610 49),(R Z6604 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3879,(R (R Z7667 u28 28) u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z914 u84 84),(R Z4991 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,Z5972,Z1894,Z1894⟩,⟨(R u118 Z2886 118),Z6769,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u88 Z382 88),Z4169,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5184,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2107 u42 42),(R Z6142 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3111 108),Z6908,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4428 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1371,(R Z5318 u86 86),Z1371,Z1371⟩,⟨Z2358,Z6340,Z2358,Z2358⟩,⟨Z3376,Z7125,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7379 u104 104),(R u1 Z41 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4827 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z6664,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z244,(R Z4006 u96 96),(R Z7715 u104 104),Z244⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨(R u113 Z2952 113),Z6808,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4210 u84 84) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1282,(R Z5208 u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6190,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3175 u126 126),(R (R Z6975 u28 28) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4510 u126 126),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1443 u96 96),(R Z5346 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6448,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3456,Z7177,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7450,Z88⟩,⟨(R u15 Z759 15),(R Z4882 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1771 36),(R Z5729 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2739 113),Z6725,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z4072,Z7773,Z284⟩,⟨Z1045,(R Z5082 u86 86),Z1045,Z1045⟩,⟨Z1977,(R Z6056 u28 28),Z1977,Z1977⟩,⟨(R u106 Z3005 106),Z6836,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z488,(R Z4263 u86 86),Z488,Z488⟩,⟨Z1315,(R Z5241 u84 84),Z1315,Z1315⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨(R u127 Z3251 127),(R Z7016 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4640,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5382 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6492 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z7224,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R Z7614 u104 104),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4940 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),(R Z5831 u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4120 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨(R u36 Z2036 36),Z6100,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3062 127),(R Z6863 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4312 u86 86) u126 126),Z512,Z512⟩,⟨Z1331,(R Z5283 u84 84),Z1331,Z1331⟩,⟨Z2331,Z6278,Z2331,Z2331⟩,⟨(R u63 Z3271 63),(R Z7070 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R Z4750 u126 126),Z691,Z691⟩,⟨Z1510,(R (R Z5417 u86 86) u126 126),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6544 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,Z7254,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7339 u28 28),(R u65 Z27 65)⟩,⟨Z719,(R Z4787 u86 86),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5541 u96 96) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6626,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R Z7675 u28 28),(R u1 Z201 1)⟩,⟨Z923,(R Z5004 u96 96),Z923,Z923⟩,⟨Z1901,(R Z5984 u28 28),Z1901,Z1901⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6776,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u88 Z396 88),Z4184,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1247,(R (R Z5193 u84 84) u86 86),Z1247,Z1247⟩,⟨(R u106 Z2116 106),Z6156,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3116 108),(R Z6920 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨Z1382,(R Z5328 u86 86),Z1382,Z1382⟩,⟨Z2368,Z6406,Z2368,Z2368⟩,⟨Z3395,Z7134,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R Z7423 u28 28),(R u1 Z45 1)⟩,⟨(R u79 Z745 79),(R Z4850 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5629,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),Z6700,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z261,Z4040,Z7731,Z261⟩,⟨Z969,(R Z5065 u84 84),Z969,Z969⟩,⟨Z1939,Z6026,Z1939,Z1939⟩,⟨(R u113 Z2958 113),(R Z6818 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4232 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,(R Z5213 u84 84),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6200,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3199 u54 54),Z6988,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z608,(R Z4524 u96 96),Z608,Z608⟩,⟨Z1447,(R Z5354 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R Z6456 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,Z7187,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7567 u28 28),(R u1 Z100 1)⟩,⟨(R u15 Z763 15),Z4909,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1785,(R (R Z5746 u96 96) u126 126),Z1785,Z1785⟩,⟨(R u118 Z2782 118),Z6731,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z294 u86 86),Z4086,(R Z7781 u104 104),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R (R Z5087 u86 86) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u47 47),Z6066,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3018,Z6844,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4270 u86 86) u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1319,(R (R Z5257 u84 84) u126 126),Z1319,Z1319⟩,⟨(R u108 Z2278 108),(R Z6248 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3255 127),Z7031,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z5388 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z6508 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3528,(R Z7229 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3859,(R Z7634 u28 28),(R u36 Z151 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4946 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1830 36),(R Z5868 u126 126),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2837 127),Z6753,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R Z5140 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6110,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨Z3073,Z6871,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),Z4338,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1335,(R (R Z5291 u84 84) u126 126),Z1335,Z1335⟩,⟨Z2341,Z6290,Z2341,Z2341⟩,⟨(R u127 Z3295 127),Z7098,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z697,(R Z4757 u96 96),Z697,Z697⟩,⟨Z1514,(R Z5456 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z6556,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3613,Z7264,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7277 u104 104),(R u1 Z12 1)⟩,⟨Z707,(R (R Z4768 u84 84) u86 86),Z707,Z707⟩,⟨Z1519,Z5509,Z1519,Z1519⟩,⟨(R u113 Z2576 113),Z6572,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3866,(R (R Z7645 u28 28) u104 104),(R u36 Z161 36)⟩,⟨Z887,(R Z4955 u96 96),Z887,Z887⟩,⟨(R (R u36 Z1842 36) u44 44),Z5956,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u127 Z2849 127),Z6758,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨(R u88 Z1161 88),Z5160,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6126,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6884,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4380 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1340,(R Z5310 u84 84),Z1340,Z1340⟩,⟨Z2347,Z6312,Z2347,Z2347⟩,⟨Z3323,(R Z7108 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7349,(R u65 Z32 65)⟩,⟨(R u15 Z726 15),Z4800,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5564,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6642 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,Z7693,(R u65 Z225 65)⟩,⟨Z935,(R Z5028 u126 126),Z935,Z935⟩,⟨Z1922,Z5994,Z1922,Z1922⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4192 u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1262,(R (R Z5199 u84 84) u86 86),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6170,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3128 63),Z6937,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4466 u126 126),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1393,(R Z5335 u86 86),Z1393,Z1393⟩,⟨(R u106 Z2392 106),(R Z6422 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3420,(R Z7154 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7434,(R u65 Z66 65)⟩,⟨(R u79 Z750 79),(R (R Z4858 u96 96) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),(R Z5661 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,Z6715,Z2700,Z2700⟩⟩,⟨⟨Z270,Z4052,(R Z7741 u104 104),Z270⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z5072 u84 84) u126 126),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u118 Z1958 118),Z6036,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2986 u42 42),(R Z6825 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z480,(R (R Z4250 u84 84) u126 126),Z480,Z480⟩,⟨Z1296,(R Z5227 u84 84),Z1296,Z1296⟩,⟨(R (R Z2211 u44 44) u47 47),Z6210,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3234 63),Z6995,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R Z4544 u96 96),Z618,Z618⟩,⟨Z1479,(R (R Z5364 u86 86) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R Z6470 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R Z7195 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,Z7587,(R u65 Z116 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4923 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1812 u100 100),Z5791,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6737,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z299 u86 86),Z4102,(R Z7820 u104 104),(R Z299 u86 86)⟩,⟨Z1081,(R Z5114 u126 126),Z1081,Z1081⟩,⟨(R Z2027 u104 104),Z6078,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3045 127),Z6850,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4292 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1324,(R (R Z5265 u84 84) u96 96),Z1324,Z1324⟩,⟨(R Z2318 u47 47),Z6258,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3260 127),Z7043,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,Z4724,Z669,Z669⟩,⟨Z1502,(R (R Z5396 u86 86) u126 126),Z1502,Z1502⟩,⟨(R u113 Z2539 113),Z6524,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z7238,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7296,(R u65 Z20 65)⟩,⟨Z712,(R Z4775 u84 84),Z712,Z712⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z5524,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2596 49),Z6590,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3875,(R Z7657 u28 28),(R Z189 u100 100)⟩,⟨(R (R Z911 u84 84) u86 86),Z4974,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R (R Z2881 u24 24) u54 54),Z6764,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z377 u24 24),Z4158,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5169,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2096,Z6136,Z2096,Z2096⟩,⟨(R u108 Z3107 108),Z6901,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4420 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1366 u28 28),(R Z5314 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2352 48),Z6334,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7115 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R Z7355 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),Z4823,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),Z5584,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2664 36),Z6658,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3990,(R Z7705 u104 104),(R u65 Z237 65)⟩,⟨Z961,(R Z5046 u126 126),Z961,Z961⟩,⟨Z1926,(R Z6004 u104 104),Z1926,Z1926⟩,⟨(R u113 Z2940 113),Z6789,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4202 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1273,(R (R Z5205 u84 84) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2169 106),Z6184,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3164 127),(R Z6971 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4482,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1436,(R Z5340 u86 86),Z1436,Z1436⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6438,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,Z7173,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7444,(R u65 Z70 65)⟩,⟨(R u79 Z754 79),Z4878,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1761 u100 100),(R Z5717 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6721,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z275,(R Z4060 u86 86),(R Z7753 u104 104),Z275⟩,⟨Z1025,(R (R Z5077 u86 86) u96 96),Z1025,Z1025⟩,⟨(R u118 Z1969 118),Z6050,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u106 Z2994 106),Z6830,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4259 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1306,(R (R Z5234 u84 84) u126 126),Z1306,Z1306⟩,⟨(R u108 Z2223 108),Z6224,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3248 127),Z7006,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4592,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1483,(R (R Z5370 u86 86) u96 96),Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R Z6482 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7217,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7602,(R u65 Z127 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4936 u84 84) u126 126),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1817,(R Z5806 u126 126),Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z6741 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4117 u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5127 u96 96),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3056 127),Z6857,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4306 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1328,(R Z5279 u84 84),Z1328,Z1328⟩,⟨Z2328,(R Z6268 u104 104),Z2328,Z2328⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7052,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z688,Z4737,Z688,Z688⟩,⟨Z1507,(R (R Z5411 u86 86) u126 126),Z1507,Z1507⟩,⟨(R u49 Z2544 49),Z6538,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,Z7247,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7333 u28 28),(R u65 Z24 65)⟩,⟨Z716,(R (R Z4783 u84 84) u126 126),Z716,Z716⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5534 u96 96),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3880,(R (R Z7669 u28 28) u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z915 u86 86),Z4994,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1896,Z5978,Z1896,Z1896⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6770,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5185,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2108 u42 42),(R Z6144 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3112,(R Z6910 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4436,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1375,(R Z5325 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2362 48),Z6346,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7127,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7380 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z742 79),Z4830,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6670,Z2678,Z2678⟩⟩,⟨⟨Z247,(R Z4007 u96 96),(R Z7717 u104 104),Z247⟩,⟨(R Z965 u84 84),(R Z5061 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1933,Z6018,Z1933,Z1933⟩,⟨(R u113 Z2953 113),(R Z6811 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4222 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R Z5209 u84 84),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6194,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3189,(R Z6979 u28 28),Z3189,Z3189⟩⟩,⟨⟨Z605,(R Z4512 u126 126),Z605,Z605⟩,⟨(R Z1444 u84 84),(R Z5350 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6450 u28 28),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3458,(R Z7181 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,Z7458,(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R Z4897 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1772 36),(R Z5730 u96 96),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2743 113),Z6727,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z286,Z4074,(R Z7776 u104 104),Z286⟩,⟨Z1046,(R Z5083 u86 86),Z1046,Z1046⟩,⟨Z1978,Z6058,Z1978,Z1978⟩,⟨Z3006,Z6838,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z489 106),(R Z4264 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1316,(R (R Z5246 u84 84) u126 126),Z1316,Z1316⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R Z7018 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4644,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R Z5384 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6494,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7226,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3849,(R Z7617 u104 104),Z139⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1824 36),Z5835,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2821 63),Z6749,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4122 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨(R u36 Z2037 36),Z6102,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3063 127),(R Z6865 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4322,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1332,(R (R Z5284 u84 84) u126 126),Z1332,Z1332⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7095 u28 28),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z694,(R Z4751 u84 84),Z694,Z694⟩,⟨Z1511,Z5419,Z1511,Z1511⟩,⟨(R u49 Z2551 49),Z6546,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3594,Z7256,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7340 u28 28),(R u65 Z28 65)⟩,⟨Z720,(R (R Z4788 u86 86) u96 96),Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5554,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R Z7682 u28 28),(R u1 Z206 1)⟩,⟨Z925,(R Z5006 u96 96),Z925,Z925⟩,⟨Z1906,Z5986,Z1906,Z1906⟩,⟨(R u88 Z2903 88),Z6778,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4186 u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1248,(R (R Z5194 u84 84) u86 86),Z1248,Z1248⟩,⟨Z2121,Z6158,Z2121,Z2121⟩,⟨(R u108 Z3117 108),Z6921,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4450,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1388,(R (R Z5329 u86 86) u96 96),Z1388,Z1388⟩,⟨(R Z2373 u42 42),Z6410,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7424 u28 28),(R u65 Z62 65)⟩,⟨(R u79 Z746 79),(R Z4851 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5631 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6706,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z262,Z4044,(R Z7734 u104 104),Z262⟩,⟨Z973,(R Z5067 u84 84),Z973,Z973⟩,⟨Z1942,Z6028,Z1942,Z1942⟩,⟨Z2965,(R Z6819 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4234 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,(R Z5222 u84 84),Z1288,Z1288⟩,⟨(R u106 Z2179 106),Z6202,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3200,Z6989,Z3200,Z3200⟩⟩,⟨⟨(R u108 Z609 108),(R Z4532 u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1452,(R Z5355 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z6460 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R Z7190 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R Z7575 u28 28),(R u1 Z101 1)⟩,⟨(R u15 Z764 15),(R Z4910 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z5750 u96 96),Z1808,Z1808⟩,⟨(R u118 Z2791 118),Z6732,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z295,Z4088,Z7784,Z295⟩,⟨(R Z1071 u86 86),Z5102,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u47 47),Z6068,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3019 63),Z6845,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,(R (R Z4272 u86 86) u96 96),Z496,Z496⟩,⟨Z1320,(R (R Z5259 u84 84) u96 96),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6250,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3256 127),Z7037,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4692 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R (R Z5389 u86 86) u126 126),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6510,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3531,(R (R Z7231 u28 28) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3860,(R (R Z7636 u28 28) u104 104),(R u36 Z156 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4947 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1831 36),Z5890,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2840 127),Z6754,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R Z5143 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2043 36),Z6112,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3082,Z6873,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z524 15),Z4350,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1336,(R (R Z5302 u84 84) u126 126),Z1336,Z1336⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7100 u104 104),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z702,Z4759,Z702,Z702⟩,⟨Z1515,(R Z5462 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2571 113),Z6558,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3614,(R Z7265 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30110 ok30110)
