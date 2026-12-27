import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424537) (lf 9002812823478508863496) (lf 90117)) (node (lf 1319063) (lf 1597526) (lf 882803389674061874) (lf 1319063)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 891817740586237988) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1122313) (lf 3506497) (lf 936859782563315724) (lf 1122313)) (node (lf 58827831894059) (lf 13087014998) (lf 936857587298123844) (lf 58827831894059)) (node (lf 12175256455500754599946) (lf 918839889582620730) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 1044940128319766570) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3244397) (lf 9002902902068126203924) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 112161863352344) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728661) (lf 127558314950719) (lf 1728661) (lf 1728661)) (node (lf 16577880247) (lf 129749620351036) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 1062963872275464228) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942115) (lf 945860934504169484) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 13960208476) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204359) (lf 3195173) (lf 1062963870396416008) (lf 1204359)) (node (lf 4362346525) (lf 16912769148) (lf 114361557811256) (lf 4362346525)) (node (lf 1663171) (lf 16107044950) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1044957720103157796) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3260747) (lf 7231862348601457147924) (lf 5033287691)) (node (lf 15906201765) (lf 85771570872336) (lf 1062963874557165638) (lf 15906201765)) (node (lf 114912724082885) (lf 981896881838440512) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248952529) (lf 1004411580500721714) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940557) (lf 3309941) (lf 936839992964333604) (lf 14026940557)) (node (lf 33538930286613) (lf 1080966172666970136) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1004403881100640264) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 945863686705791044) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 13086933016) (lf 936849888703348774) (lf 3959660571)) (node (lf 105565532897460) (lf 8855419025868775440412) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 860278798225293332) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1098993770618060882) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 738667308729532428) (lf 4630683653)) (node (lf 417827) (lf 864791194952532022) (lf 1098992670636671032) (lf 417827)) (node (lf 12027664488512300269574) (lf 918836590242381870) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057873101) (lf 1004410480183771174) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887580933094851559428) (lf 3539287) (lf 6789203541226405904404) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 138548129792016) (lf 1062977069367787624) (lf 11745452175)) (node (lf 61028197556295) (lf 1135026966556016730) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 105015708975160) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 3383707) (lf 8560090981101837107236) (lf 14161191059)) (node (lf 134702591025317) (lf 138546787385368) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555816989) (lf 122604674056200) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 1004413780866187334) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537051025429) (lf 927831143905607708) (lf 936849888971784234) (lf 33537051025429)) (node (lf 138001260109995) (lf 11677728814) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 1004411578487455764) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 1099008059235991647) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 936846588423585804) (lf 4764803079)) (node (lf 56628540203047) (lf 1080969474624847936) (lf 1044946171204288572) (lf 56628540203047)) (node (lf 15637995657) (lf 112162266333236) (lf 15637995657) (lf 15637995657)) (node (lf 1957999) (lf 860288695306485802) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 882786895388966932) (lf 7526974222789667537028)) (node (lf 32439284424723) (lf 1080949679992307736) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027448465) (lf 1135026961187274842) (lf 14027448465) (lf 14027448465)) (node (lf 16980549875) (lf 1062972119954849848) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 107212047581200) (lf 1044925280483246116) (lf 99516339626131)) (node (lf 65424633258007) (lf 7600842270470639566876) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922204) (lf 860280996711710732) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 1099000917913403462) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 12080144436) (lf 1098992669697146922) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 119858981978166) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1098983322371915796) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 8707529810309797806088) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 882780298319200264) (lf 90119)) (node (lf 1269911) (lf 1335392) (lf 936857586090164274) (lf 1269911)) (node (lf 11806492703664705601568) (lf 138551351017536) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 1004413778584485924) (lf 7315742795) (lf 7315742795))) (node (node (lf 1188959098322862084) (lf 3195205) (lf 1062963870664851468) (lf 1188959098322862084)) (node (lf 10994736881380117200906) (lf 119859854639194) (lf 114362363379780) (lf 10994736881380117200906)) (node (lf 129206509478091) (lf 112162669068346) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186217) (lf 1098983323848310826) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187857) (lf 3211631) (lf 114359142154260) (lf 1187857)) (node (lf 1482805) (lf 864790088797028376) (lf 1482805) (lf 1482805)) (node (lf 2007237) (lf 1004379691844468744) (lf 2007237) (lf 2007237)) (node (lf 66528440295481) (lf 134153237332028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 18143619751945) (lf 286744) (lf 1044925280483508260) (lf 18143619751945)) (node (lf 35737953558581) (lf 864776896805077020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 76972190040076) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 127557308317791) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3326245) (lf 8707908112678497615880) (lf 1597579)) (node (lf 6509830169) (lf 878304193596047406) (lf 1098979471933276216) (lf 6509830169)) (node (lf 178125514752004) (lf 14630715482) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 1098983323445657636) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3457359) (lf 738671708923527188) (lf 9597722763)) (node (lf 1941645) (lf 9297861653864642740240) (lf 9003074066341757288518) (lf 1941645)) (node (lf 112713566560397) (lf 9298086860234290741312) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255348851) (lf 945860937054306354) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 3424633) (lf 765702100633337892) (lf 1204243)) (node (lf 64325255864341) (lf 105561169854488) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 882780300131205128) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 107758515617860) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 131954482479128) (lf 114360349851686) (lf 10537361555)) (node (lf 12886417590) (lf 1134992876326617116) (lf 12886417590) (lf 12886417590)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 127558314950748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 7748371178268217606156) (lf 11074084997)) (node (lf 1466531) (lf 112162669617210) (lf 9003074058645175894072) (lf 1466531)) (node (lf 13893165191) (lf 7084369478396991160372) (lf 13893165191) (lf 13893165191)) (node (lf 15906726093) (lf 945860936248999974) (lf 15906726093) (lf 15906726093))) (node (node (lf 1206980094170578948) (lf 3490139) (lf 936846588960456724) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 918839886764048400) (lf 9003074072938827055186) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 1135039061183922288) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 1004410481391730744) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7231952429390097743908) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 100066027552796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1567305453124927516) (lf 1062924286098661384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558125) (lf 1004418178912763974) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143888187405) (lf 981891931620196380) (lf 114360618287146) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003074085041038983332) (lf 114359142178836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 7231754255613330292744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 7231952416195958210572) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 13691543638) (lf 129756331606076) (lf 88859811120685952352403462)) (node (lf 1908933) (lf 1135019268364009524) (lf 1908933) (lf 1908933)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3228003) (lf 945837291111677972) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 12080021528) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 1135039055815180400) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 107758515421244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147990677) (lf 10939924496) (lf 936856485638996004) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 918833290499489820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 860288693293219852) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975724) (lf 111063492952138) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 720662262378037388) (lf 12483584058) (lf 828760191998033970) (lf 720662262378037388)) (node (lf 11658900736126696767516) (lf 138550679928886) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 738665109706276872) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 74772965195784) (lf 286739)) (node (lf 1237135) (lf 16107462768) (lf 1098992670234017842) (lf 1237135)) (node (lf 1153027620231119008) (lf 1671264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266891) (lf 122609506484260) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731907717) (lf 3342661) (lf 1098955282677727244) (lf 9731907717)) (node (lf 12550758539) (lf 13087211616) (lf 1044942872669552708) (lf 12550758539)) (node (lf 129206375243915) (lf 981886979791339578) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200723048) (lf 97860763222066) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3457393) (lf 945837291782946836) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 98964099989528) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 860277697908342792) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259515448) (lf 1004411581708681284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330320810210796666888) (lf 107214061027352) (lf 9003056033251550101540) (lf 10330320810210796666888)) (node (lf 66524816023607) (lf 981896879422521372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 1062954524816015372) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 134154378797172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3260711) (lf 6567707499954620760076) (lf 872488965)) (node (lf 10805813393) (lf 107214061436974) (lf 8707746009480191049784) (lf 10805813393)) (node (lf 1679557) (lf 16912449632) (lf 1679557) (lf 1679557)) (node (lf 68727060930661) (lf 1004396186532397094) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3195219) (lf 747678906030800916) (lf 13624270987)) (node (lf 25841409253391) (lf 102264245534736) (lf 1062963874825601098) (lf 25841409253391)) (node (lf 130306155323533) (lf 981897982155374670) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986896947) (lf 1044940128856637490) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422740499) (lf 3187075) (lf 765702102780821540) (lf 3422740499)) (node (lf 64324987297813) (lf 138552156323864) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 909832137216704520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1044957722250641476) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 10469531676) (lf 936857585284857894) (lf 12550627475)) (node (lf 33539064422427) (lf 98967723868206) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 81368088805396) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 134155384815708) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 9002749775282748817420) (lf 13221601413)) (node (lf 1315106069256880132) (lf 981886984287633466) (lf 945863679390810172) (lf 1315106069256880132)) (node (lf 1630405) (lf 918836590645035060) (lf 1630405) (lf 1630405)) (node (lf 139104396091597) (lf 1044940128051331110) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 3277149) (lf 8707664924895688933396) (lf 13758472331)) (node (lf 1581201) (lf 10469212184) (lf 1581201) (lf 1581201)) (node (lf 131405532717199) (lf 981897974907617358) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867109) (lf 1004413779926663224) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496389) (lf 89620667195420) (lf 8707691955289546227748) (lf 15944596496389)) (node (lf 1098979476296204436) (lf 113260167282716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 860268902083624972) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 1044943978019749958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 107212853674012) (lf 882798991627550762) (lf 51129505521677)) (node (lf 35738222026805) (lf 12080300084) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 81370236551188) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 9002641686692668473352) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 114358605021196) (lf 11208302727)) (node (lf 127005875298439) (lf 13691543672) (lf 1062964968028782652) (lf 127005875298439)) (node (lf 1712265) (lf 1080962874132398132) (lf 1712265) (lf 1712265)) (node (lf 110620845065368920025317422) (lf 1004411579963850794) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3154239495) (lf 3178857) (lf 1098959680723976212) (lf 3154239495)) (node (lf 102816619602099) (lf 1671192) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668972421186) (lf 105014367084580) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 13960208444) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 837759150552727568) (lf 8707745998485074772004) (lf 1677910035)) (node (lf 101717107859607) (lf 9297969746852769595420) (lf 101717107859607) (lf 101717107859607)) (node (lf 827459) (lf 882810539720867852) (lf 827459) (lf 827459)) (node (lf 140754468897004) (lf 1044957722653294666) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 86321998758028) (lf 12886237248) (lf 891810587452342322) (lf 86321998758028)) (node (lf 532543) (lf 119859250413626) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1004400584444756004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 7748371176069194350600) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 936856483759947784) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1335416) (lf 8707908135768241799218) (lf 8191210140627507527822)) (node (lf 614467) (lf 13825130574) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 105014367060004) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3293511) (lf 6272631656766815633428) (lf 1812045835)) (node (lf 1400997) (lf 702640708586242064) (lf 9003056050843736145988) (lf 1400997)) (node (lf 8043708269824413548682) (lf 1080966173204283450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952557) (lf 882810542271004722) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 3178869) (lf 6567788577942053109796) (lf 9731956877)) (node (lf 29140480991253) (lf 100063611633688) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 860280996443275272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 114362363183167) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 107215269134360) (lf 801731997163995174) (lf 10330428900450345582600)) (node (lf 66524279119897) (lf 1135019266753396764) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 1098955282677751820) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 1044950575089516626) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 936830095748923404) (lf 1409392645)) (node (lf 1335331) (lf 878307492533633076) (lf 945870283305795640) (lf 1335331)) (node (lf 56630687948871) (lf 7084360467899201519662) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 1004403883113906214) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 936842190913880084) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 9664380944) (lf 1098993771758911570) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 138552156323926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 1098976173398417458) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3416479) (lf 7453286336677250744356) (lf 5570453523)) (node (lf 99517816152213) (lf 1080983764853276696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868826) (lf 945830694914506760) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 1098986074036666436) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 936846590436851754) (lf 14698373275)) (node (lf 67623924883483) (lf 13691633710) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443580645) (lf 882810540257738772) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 1099005865245966440) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3359031) (lf 936842190377009164) (lf 1105927)) (node (lf 15369412773) (lf 107214866939962) (lf 1098986069003108412) (lf 15369412773)) (node (lf 15638077639) (lf 8855301945472603127860) (lf 15638077639) (lf 15638077639)) (node (lf 16980484325) (lf 1098983323579875366) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758505101) (lf 3408225) (lf 936849887495389204) (lf 13758505101)) (node (lf 1466419) (lf 864776894657298456) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1135039055815114838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681396) (lf 945860937456959544) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931263069331474) (lf 107214597963811) (lf 909817289648865316) (lf 10182836931263069331474)) (node (lf 31339772698647) (lf 131951865233436) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 738667311078342668) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 1062958370959122502) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 11678277678) (lf 8707773023381373927466) (lf 51131384569869)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986798663) (lf 1062954525352886292) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 666607515668217864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 936856484028383244) (lf 11208417415)) (node (lf 1035927981061849222) (lf 113262784675918) (lf 1062977062656868412) (lf 1035927981061849222)) (node (lf 1663051) (lf 9297996782744185028662) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 114360618573866) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3309929) (lf 8707745989688981749780) (lf 9731956871)) (node (lf 133603213615283) (lf 786456) (lf 133603213615283) (lf 133603213615283)) (node (lf 16309248211) (lf 122608834625599) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 6174531644) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 927848735286345744) (lf 936859784173928484) (lf 3691175955)) (node (lf 135801968418983) (lf 9297978754052024352796) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 1004411577950584844) (lf 843811) (lf 843811)) (node (lf 1007727) (lf 1099000918181838922) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 1671331) (lf 1062947375842558002) (lf 778273)) (node (lf 1581247) (lf 138550948364346) (lf 1581247) (lf 1581247)) (node (lf 1621357445551800420) (lf 122606552842276) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277077) (lf 936842190108573704) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 7231952413996934955016) (lf 155653)) (node (lf 1319055) (lf 14631067738) (lf 8560172053591711318066) (lf 1319055)) (node (lf 35738222010401) (lf 12885688384) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925227) (lf 891802892548751396) (lf 1925227) (lf 1925227))) (node (node (lf 13745036271623) (lf 3522881) (lf 945870280353005580) (lf 13745036271623)) (node (lf 10994520702000933650442) (lf 131954482479190) (lf 9002902928456405270596) (lf 10994520702000933650442)) (node (lf 12175328513094792527882) (lf 7600923351756606799930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 1044957720505810986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3260781) (lf 936859783100186644) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 95663283355672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400389) (lf 129757338239039) (lf 16443400389) (lf 16443400389)) (node (lf 16577781943) (lf 129755190755388) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1080971122617221136) (lf 1098992669294493732) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 945832893937762316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 13959422044) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1098992667415445512) (lf 1597575)) (node (lf 6509830173) (lf 16912449603) (lf 101161244262456) (lf 6509830173)) (node (lf 1728707) (lf 983126) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1062954526426628132) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3293515) (lf 7453223277486374420500) (lf 2885902347)) (node (lf 15906201741) (lf 6641530507245635469328) (lf 1098992671576195142) (lf 15906201741)) (node (lf 130306155323595) (lf 112163071721536) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445818464107210014928) (lf 909832140035276850) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805715081) (lf 3342709) (lf 8560036937906308562980) (lf 10805715081)) (node (lf 64325524332597) (lf 1135009369000722456) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 105012487749640) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 945863680263340100) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 119859854393368) (lf 8707691956389057855526) (lf 6107144219)) (node (lf 105565532897460) (lf 981870488727535644) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 7231862344203410636812) (lf 4630814725)) (node (lf 1351843) (lf 100066497658934) (lf 1062950674377703480) (lf 1351843)) (node (lf 12027736546106338197510) (lf 837765196256067630) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 1004411579695415334) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 801722101559345172) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 918833289694183440) (lf 1099005866386817128) (lf 16040452267)) (node (lf 43435743043599) (lf 131955086458976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 122607895019576) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 3408255) (lf 8707664933691781955620) (lf 12013723795)) (node (lf 134702591025301) (lf 1135039055815114776) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 1044940126038065160) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084797) (lf 114362498408518) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237069845) (lf 927848736091652124) (lf 8560118005998136262698) (lf 51129237069845)) (node (lf 138001260109979) (lf 11677925422) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 909832138022010900) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1099008066416705644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 8707664920497642422284) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 107215269593152) (lf 115462680231996) (lf 10846928735012479320070)) (node (lf 1712325) (lf 981896881033134132) (lf 1712325) (lf 1712325)) (node (lf 7584211051) (lf 1004403883382341674) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3539297) (lf 891794094777925652) (lf 1171471)) (node (lf 63225878470707) (lf 85769960259608) (lf 63225878470707) (lf 63225878470707)) (node (lf 16174948557) (lf 131949449314400) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 1098983324787834936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 1062939679261163556) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 783712105122873372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585320401457348640) (lf 1004396184787566604) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245805) (lf 114362766843978) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 13087703092) (lf 1062942977796309034) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 12214599734) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 1098959680724262932) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 9002677715489687502856) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 909801896486076424) (lf 155655)) (node (lf 1269903) (lf 786499) (lf 9002902918560800620594) (lf 1269903)) (node (lf 11806492703664705568800) (lf 13826097230) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 114360215658532) (lf 7315742763) (lf 7315742763))) (node (node (lf 1188963496369373188) (lf 3227973) (lf 1098992667683880972) (lf 1188963496369373188)) (node (lf 12550791339) (lf 1135026965952036954) (lf 1044949475913433156) (lf 12550791339)) (node (lf 113813212455051) (lf 1080976073238118458) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 1099000916034355242) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 3285391) (lf 1044949472692207636) (lf 9346855575561)) (node (lf 33538930286643) (lf 112162266054680) (lf 33538930286643) (lf 33538930286643)) (node (lf 1613973) (lf 860268901815189512) (lf 1613973) (lf 1613973)) (node (lf 70926621122665) (lf 134155384815676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31338296188949) (lf 1335320) (lf 1062939679261425700) (lf 31338296188949)) (node (lf 31339772813337) (lf 8855301932278463594524) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 122604942491660) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 127558315802728) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3162407) (lf 9003074032256896827400) (lf 1597587)) (node (lf 4362346513) (lf 112163273687086) (lf 936856486981173304) (lf 4362346513)) (node (lf 1459221259480481796) (lf 138553095848026) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 1098968476817285156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3490127) (lf 8560027921910960783380) (lf 10403029131)) (node (lf 15906152589) (lf 95667175669776) (lf 945870284513755210) (lf 15906152589)) (node (lf 130305886871693) (lf 1080969471202164800) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679251) (lf 1004418177570586674) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 3449251) (lf 7231889378995314442276) (lf 1543675923)) (node (lf 33538661720085) (lf 1135012667535654936) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694859) (lf 1004410478170505224) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 122608700588100) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 13087211544) (lf 1062940778772791334) (lf 10537361547)) (node (lf 12886417588) (lf 1080949680529866780) (lf 12886417588) (lf 12886417588)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 129755190755420) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 738667310877016076) (lf 13221568645)) (node (lf 1351717) (lf 112163273785402) (lf 891820483057057852) (lf 1351717)) (node (lf 15503777927) (lf 819754096281436212) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091621) (lf 1004418176765280294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094371930116) (lf 3539291) (lf 7748434233061047418900) (lf 1206980094371930116)) (node (lf 1581231) (lf 112159850496016) (lf 1099008059235991644) (lf 1581231)) (node (lf 114912858267791) (lf 138552156323960) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 891817741928415288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 3539327) (lf 936849888569131044) (lf 1220629)) (node (lf 1098979476296319124) (lf 102265050841116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 1098983321566609416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 108864469696582) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537319477269) (lf 89620667432988) (lf 1044928579018129450) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 105565196386356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 122609506353172) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 936825697433911304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 936849886958518284) (lf 4765048839)) (node (lf 100617059360903) (lf 13691805782) (lf 134154378182716) (lf 100617059360903)) (node (lf 1613961) (lf 927840485727911988) (lf 1613961) (lf 1613961)) (node (lf 7449960527) (lf 882798991828877354) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3260771) (lf 81370034962452) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 12214255640) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 63228026216531) (lf 122604673818632) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 122608700391484) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925125) (lf 9664225296) (lf 7748515306650433257508) (lf 12147925125)) (node (lf 101717107957927) (lf 8043591149838238384156) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1004403881369075724) (lf 843877) (lf 843877)) (node (lf 140754468946164) (lf 111057050501194) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 720662262378037388) (lf 12482797626) (lf 936849889508655154) (lf 720662262378037388)) (node (lf 11658900734477227950108) (lf 105565599039546) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 860280998322323492) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 7231862342004387381256) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1044909887320457224) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 16107044931) (lf 8707809056576439468082) (lf 1826967)) (node (lf 1597507) (lf 16107798640) (lf 1597507) (lf 1597507)) (node (lf 8255266859) (lf 945860936114782244) (lf 8255266859) (lf 8255266859))) (node (node (lf 79174032212100) (lf 3162439) (lf 8707908114877520871436) (lf 79174032212100)) (node (lf 15772115115) (lf 138551552344160) (lf 1062957271447470148) (lf 15772115115)) (node (lf 129207314800843) (lf 9298140900131284402234) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 105015306321970) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3482023) (lf 1062930883168403476) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 1135006070465789976) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 738665112055087112) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 909834889686761540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598996) (lf 107214463729688) (lf 9003074047650059616292) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 112160655802396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 1062926485121916940) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 134154378182751) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 6789068428839538032652) (lf 1409359877)) (node (lf 12953329821) (lf 1080971124630487086) (lf 9002893914660080746552) (lf 12953329821)) (node (lf 15369609413) (lf 16107110512) (lf 15369609413) (lf 15369609413)) (node (lf 13429788193594314408036) (lf 860285396503117862) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3227987) (lf 936839991890591764) (lf 11476885643)) (node (lf 61026049810471) (lf 105562780467216) (lf 1098992671844630602) (lf 61026049810471)) (node (lf 130305886822541) (lf 119860458373206) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255332435) (lf 1044957721042681906) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570224147) (lf 3219847) (lf 6789203550022498926628) (lf 5570224147)) (node (lf 101716973740197) (lf 1135020364117164056) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 1062957277017636932) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 13087506460) (lf 8707755006783841157158) (lf 14698111123)) (node (lf 67624059232299) (lf 100067235512366) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564517) (lf 105013293056020) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 1062977068226936936) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 747674507984289804) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 981891933633462330) (lf 107758314094652) (lf 10773348927598900822020)) (node (lf 15637995717) (lf 9297996781644673400884) (lf 15637995717) (lf 15637995717)) (node (lf 16980517101) (lf 1044957720237375526) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940485) (lf 3293533) (lf 9002812830075578630164) (lf 9731940485)) (node (lf 1974465) (lf 810733698323546136) (lf 1974465) (lf 1974465)) (node (lf 8781650092566125297862) (lf 1135020364117311566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 114362028589112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 1597475) (lf 9002839860469435924516) (lf 29139004497941)) (node (lf 1499191) (lf 10469687324) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 666609717040283660) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 1044943972181205062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 1134996726765027356) (lf 9002893906963499352106) (lf 33537050976269)) (node (lf 35738222026781) (lf 12080382004) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 122605479362580) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 6051198663690790535176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3309885) (lf 1044912086343712780) (lf 13355786375)) (node (lf 819750800901554310) (lf 13691805816) (lf 127550328897596) (lf 819750800901554310)) (node (lf 15638077577) (lf 7084387493895012302902) (lf 15638077577) (lf 15638077577)) (node (lf 16175194347) (lf 909832139498405930) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3211625) (lf 7453367392674450538516) (lf 5301723143)) (node (lf 100617462112403) (lf 13825064984) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470404365078690807826) (lf 122606687084582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 13959422012) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 864780748316999696) (lf 9002893903664964468772) (lf 1677910023)) (node (lf 135802102669479) (lf 6863008536317934354460) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 882782499154460684) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 1062960575552520266) (lf 1056891) (lf 1056891))) (node (node (lf 87971467526284) (lf 12885450816) (lf 114361155158066) (lf 87971467526284)) (node (lf 516155) (lf 12483035194) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 860288694903832612) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 738665111853760520) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 882780299929878536) (lf 1335429)) (node (lf 1318945) (lf 983107) (lf 9003056040948131495986) (lf 1318945)) (node (lf 680003) (lf 13825212494) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 90166329573412) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3342663) (lf 6567779561946705330196) (lf 2885787659)) (node (lf 1400973) (lf 9663873040) (lf 9003074065242245660740) (lf 1400973)) (node (lf 8634004080183119200394) (lf 9298239979323086733370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177937) (lf 882803389875388466) (lf 16175177937) (lf 16175177937))) (node (node (lf 9731956873) (lf 3195253) (lf 6789149506826970382372) (lf 9731956873)) (node (lf 64324987412517) (lf 864793387331960856) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 860285394489851912) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615731) (lf 114362364190788) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 13691543576) (lf 9002812839971183280166) (lf 1269787)) (node (lf 66524816023577) (lf 927827290917290012) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 1044957723190165586) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 8707529812508821061644) (lf 2483134469)) (node (lf 303139) (lf 98966986031156) (lf 114361558073400) (lf 303139)) (node (lf 47834057990151) (lf 8043591159733843034158) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 105014501015590) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 3359063) (lf 765693306687799316) (lf 1155085)) (node (lf 11142328850567594852366) (lf 9664462864) (lf 127557308317788) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 119860458422362) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 3506557) (lf 936846590034198564) (lf 10134659219)) (node (lf 134702322573477) (lf 119854821228568) (lf 134702322573477) (lf 134702322573477)) (node (lf 1126021967331803290) (lf 1004418174752014344) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 1098986069003329604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 9002812842170206535722) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241477) (lf 882786897200971796) (lf 15638241477) (lf 15638241477)) (node (lf 141304157569216) (lf 1099005860212703327) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 765688908641288204) (lf 1006706695)) (node (lf 1026919682161262724) (lf 1135009371618508858) (lf 114362497417276) (lf 1026919682161262724)) (node (lf 14027382921) (lf 864790092555223092) (lf 14027382921) (lf 14027382921)) (node (lf 15906676941) (lf 1099000915765919782) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537246853) (lf 3440993) (lf 828743701471100948) (lf 10537246853)) (node (lf 32439284441139) (lf 112160655245336) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1080983764853325914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 1004418177973239864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 13691543619) (lf 114360215633956) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 10469965852) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 1004392886252634124) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 1062972120894373958) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 11677491246) (lf 114360618549290) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 1062930883168428052) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 882782498953134092) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 119857706909782) (lf 1099005860212703292) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 864791189785149494) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 1004418177033715754) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3506539) (lf 9002893894868871446548) (lf 13892722831)) (node (lf 133603213631667) (lf 16107044888) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 122609103093823) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 6376095804) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 107212048089104) (lf 945870281963618340) (lf 5838659603)) (node (lf 135801968418967) (lf 7084387479601361141788) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 909832137485139980) (lf 942187) (lf 942187)) (node (lf 974959) (lf 115462680338514) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1671235) (lf 1098976173398392882) (lf 188431)) (node (lf 1564859) (lf 13691781184) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 882810541331480612) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293461) (lf 8707628889501600137224) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 936849886690082824) (lf 286725)) (node (lf 1564833) (lf 14631329882) (lf 8707746006181656166450) (lf 1564833)) (node (lf 70922862567481) (lf 131954281152576) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449976939) (lf 1004411579561197604) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745036271621) (lf 3547567) (lf 114358605283340) (lf 13745036271621)) (node (lf 10994736881380318601250) (lf 13087211606) (lf 936859786321412164) (lf 10994736881380318601250)) (node (lf 12175328519691862294538) (lf 864793389479493690) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 1062954526829281322) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3309933) (lf 909808494763917332) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 819754091852234776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14161584277) (lf 860264503768612872) (lf 14161584277) (lf 14161584277)) (node (lf 135805928259766) (lf 129749620613180) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 107212048367632) (lf 945846087875969060) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 918839887569354780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1004418175020449804) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 14966980700) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3260709) (lf 1062924286098636808) (lf 1204363)) (node (lf 2214797329) (lf 16913031292) (lf 1044936275599523896) (lf 2214797329)) (node (lf 1613893) (lf 16912449622) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1062939679261450276) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3359055) (lf 936838892378947604) (lf 5033385995)) (node (lf 1351821) (lf 918820095554453520) (lf 1062958370959097926) (lf 1351821)) (node (lf 114912724082829) (lf 112163071918144) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990771) (lf 1004413779524010034) (lf 1990771) (lf 1990771))) (node (node (lf 14026940553) (lf 3252619) (lf 6567806592340562624548) (lf 14026940553)) (node (lf 31339638464533) (lf 112163071459352) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 122604673794056) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 1004418178778546244) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644179) (lf 13087014936) (lf 882796790993616934) (lf 3959644179)) (node (lf 105565532897460) (lf 1080949679992864796) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852597349) (lf 860280997248581652) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 127556167467100) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 1368227) (lf 1080963977066709046) (lf 1098979471933538360) (lf 1368227)) (node (lf 12027736550504384708614) (lf 112161863761966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639757) (lf 1004413778718703654) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1206973497100812292) (lf 3391835) (lf 7231925398996240449556) (lf 1206973497100812292)) (node (lf 11745419407) (lf 918836588229115920) (lf 1099008065410072684) (lf 11745419407)) (node (lf 12322920488879339945998) (lf 13691191392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 882810542673657912) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 3441023) (lf 9002812838871671652388) (lf 12013756563)) (node (lf 134702322458773) (lf 95667980976156) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 114362497622086) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025421) (lf 107212853395484) (lf 882798990016872490) (lf 33537051025421)) (node (lf 138001260044443) (lf 138550143057966) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547813) (lf 1004413777510744084) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 9002812825677532119052) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 1135012670153392192) (lf 13959397436) (lf 10847144907794593103878)) (node (lf 15638077637) (lf 112162266415156) (lf 15638077637) (lf 15638077637)) (node (lf 7584211047) (lf 105014769451050) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3162467) (lf 909808493555843092) (lf 1140973579)) (node (lf 63225610002451) (lf 1134992876326060056) (lf 63225610002451) (lf 63225610002451)) (node (lf 14027432081) (lf 1135039055815114848) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 1099000916973879352) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 878287698908119056) (lf 1098968476816998436) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 6862999529118679597084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 122609506795594) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86322065875085) (lf 12215148598) (lf 1098971775352143914) (lf 86322065875085)) (node (lf 11658630518499585720348) (lf 131953610063926) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15638257831) (lf 1099000914557960212) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 6567779555349635563528) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 114358336585736) (lf 155659)) (node (lf 1564827) (lf 1597536) (lf 114361155420210) (lf 1564827)) (node (lf 12953526433) (lf 1671254) (lf 12953526433) (lf 12953526433)) (node (lf 7449960523) (lf 114362028425252) (lf 7449960523) (lf 7449960523))) (node (node (lf 1188963496839159812) (lf 3260741) (lf 1044912086343974924) (lf 1188963496839159812)) (node (lf 11745452171) (lf 131954482479200) (lf 1062963874422947908) (lf 11745452171)) (node (lf 129207314784459) (lf 112162669264954) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 860288695843356722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 18143082815497) (lf 3375473) (lf 1062963871201722388) (lf 18143082815497)) (node (lf 31339638579237) (lf 98962489376792) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007189) (lf 666607518017028104) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 548888) (lf 1098968476817260580) (lf 31337759285257)) (node (lf 66524279136309) (lf 9298023790048298139676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 1044940126306500620) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 129756332286060) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 927848737299611694) (lf 882806688208945208) (lf 6509830161)) (node (lf 1459221259480481796) (lf 16107044960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 1099000915631702052) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3539279) (lf 8707601874500905631764) (lf 11476770955)) (node (lf 129753781928076) (lf 98965710602256) (lf 114362766032970) (lf 129753781928076)) (node (lf 130306155323589) (lf 1135012667535917120) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 105015306584114) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 3506553) (lf 7305676355290286866468) (lf 3422724115)) (node (lf 64325524299813) (lf 119860458373144) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 891817738707189768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 1044942878508122180) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 10469269532) (lf 936856485773213734) (lf 12550643867)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 860288693830090772) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 129749620613212) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 8560027917512914272268) (lf 10000375941)) (node (lf 1315079680977813508) (lf 927843788759089210) (lf 909834881834975292) (lf 1315079680977813508)) (node (lf 1035941177349128326) (lf 9297978767246163886132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823949) (lf 105014501277734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731940491) (lf 3178845) (lf 801722103706828820) (lf 9731940491)) (node (lf 1433745) (lf 1134986279256768528) (lf 9003074085033454960744) (lf 1433745)) (node (lf 131405666967695) (lf 113256140816462) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 89619861889040) (lf 828752497564123172) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 105563585773596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567320846287716380) (lf 1098953083654496264) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889558077) (lf 108858027245638) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129505521685) (lf 107212853477404) (lf 1062942977796046890) (lf 51129505521685)) (node (lf 1126004372998013082) (lf 13691682868) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449944167) (lf 1004418175557320724) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 630578720796672008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3178813) (lf 828739303424589836) (lf 9597689991)) (node (lf 127005875364007) (lf 119860459233370) (lf 115454895603772) (lf 127005875364007)) (node (lf 15637979273) (lf 1080962874132316212) (lf 15637979273) (lf 15637979273)) (node (lf 7449927727) (lf 1004410480452206634) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239499) (lf 3309923) (lf 1044916484390223892) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 12482723864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618214931) (lf 122605479125012) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 122608834625596) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 13087408144) (lf 882795693092667428) (lf 810733704834072708)) (node (lf 101717107957911) (lf 810733701276532764) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 105012756185100) (lf 876645) (lf 876645)) (node (lf 140754468946156) (lf 122609103241290) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 87971467575444) (lf 13087752250) (lf 9002839868166017318962) (lf 87971467575444)) (node (lf 11658900736126696718364) (lf 13691732026) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16577781927) (lf 1004396186398179364) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 7453223270889304653832) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1062924286098374664) (lf 1106053)) (node (lf 1564815) (lf 16107724912) (lf 1062947375842820146) (lf 1564815)) (node (lf 565315) (lf 1671288) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 945846088077295652) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3211591) (lf 9003074034455920082956) (lf 1138699)) (node (lf 15771984011) (lf 131952335061104) (lf 1098986069003305028) (lf 15771984011)) (node (lf 120410416439435) (lf 102262635233338) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 97862910705714) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 3506545) (lf 9003056024455457079316) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 837769590141796376) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 1004392885984198664) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 909834883244310596) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428896601853558792) (lf 107214866432024) (lf 6789167522324991524902) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 1080976071224852508) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 134155385569396) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 666609714691473420) (lf 2483101701)) (node (lf 12953329809) (lf 107214061633582) (lf 936857586492817464) (lf 12953329809)) (node (lf 1876165) (lf 138554572243056) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314408036) (lf 1004400584578973734) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3277139) (lf 6789167512429386874900) (lf 13624369291)) (node (lf 61026049810447) (lf 13691387920) (lf 115462680313938) (lf 61026049810447)) (node (lf 1062963875027697860) (lf 13690994774) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8255332403) (lf 1062954527366152242) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422773267) (lf 3375485) (lf 801730897652367396) (lf 3422773267)) (node (lf 101716973740181) (lf 131948912230424) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868874) (lf 114362028195848) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 1062957271447494724) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 1062963872409681958) (lf 12550627467)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 81370236289044) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 1062977062656868447) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 936839991353720844) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 102265520914490) (lf 1044942872669356092) (lf 10773348927598900822020)) (node (lf 13356277897) (lf 918839889179967540) (lf 13356277897) (lf 13356277897)) (node (lf 16175177933) (lf 1062954526560845862) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537279629) (lf 3318163) (lf 828743699323617300) (lf 10537279629)) (node (lf 1974417) (lf 819740897712504856) (lf 1974417) (lf 1974417)) (node (lf 8191291231262545068174) (lf 119853210615894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681444) (lf 114361558097976) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83417800140907063963435012) (lf 1335363) (lf 882795691481989156) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1004384090159480844) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 1044957722384859206) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 936857585553293354) (lf 51129237020685)) (node (lf 68723839311931) (lf 131953475846196) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 1044940126843371540) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 6272559592575707807752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 1062926485121630220) (lf 11208351879)) (node (lf 1035927981531652258) (lf 138552156323875) (lf 129749620588604) (lf 1035927981531652258)) (node (lf 1908873) (lf 918836590779252790) (lf 1908873) (lf 1908873)) (node (lf 16175194343) (lf 1004413778987139114) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3228009) (lf 936856484565254164) (lf 5301985295)) (node (lf 133602945179827) (lf 704536) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512451469747699730) (lf 122608700391487) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 14966980668) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 112161125957648) (lf 936857585150640164) (lf 3691192343)) (node (lf 135802102669463) (lf 7084369465202851627036) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 1004410478438940684) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1062972121162809418) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 13087801408) (lf 97862709379122) (lf 270359)) (node (lf 516151) (lf 131953878499386) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1004403882979688484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 747672308961034248) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8707745983091911983112) (lf 1597573)) (node (lf 2214830105) (lf 1597560) (lf 9003074055346641010738) (lf 2214830105)) (node (lf 1614019) (lf 13825409102) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 122606553104420) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3162443) (lf 6789140490831622602772) (lf 5033271307)) (node (lf 1941675) (lf 819734300642705424) (lf 114362497597510) (lf 1941675)) (node (lf 8634058123378647646346) (lf 927853686309896256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952553) (lf 1004410480989077554) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3228021) (lf 747687702123823140) (lf 9731940489)) (node (lf 64324987412501) (lf 981886979388424216) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 1004400582565707784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 114362363404356) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 13691805720) (lf 828753594928267302) (lf 1946378259)) (node (lf 11511308769138242404404) (lf 927827291588378652) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1597603) (lf 860277698713649172) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 1062964973599031378) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 6567779557548658819084) (lf 4630618117)) (node (lf 319523) (lf 107214464090164) (lf 1044949475108126776) (lf 319523)) (node (lf 56630687883271) (lf 810743596881182766) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441600868452) (lf 122606687060006) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559947) (lf 3424599) (lf 8707628896098669903892) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 131951059927056) (lf 129756331606108) (lf 11142328850567594819598)) (node (lf 1062963875027648652) (lf 1080983771027472474) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662547) (lf 1098976173398679602) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 3539325) (lf 7748434241857140441124) (lf 10403094675)) (node (lf 134702322573461) (lf 1135026961187029016) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 105012488011784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 864780749122306076) (lf 828755793951522858) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 11677646894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241445) (lf 1004410478975811604) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1099005867393450088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 6789203536828359393292) (lf 1543577607)) (node (lf 1368103) (lf 112163072270400) (lf 1062958370958917692) (lf 1368103)) (node (lf 1908935) (lf 9298023803242437673012) (lf 1908935) (lf 1908935)) (node (lf 16980484301) (lf 860285396771553322) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472325) (lf 3473761) (lf 8707691946493453205524) (lf 13758472325)) (node (lf 63225610018867) (lf 981870486713761816) (lf 63225610018867) (lf 63225610018867)) (node (lf 14027448525) (lf 119854821277786) (lf 14027448525) (lf 14027448525)) (node (lf 13724936101522781798452) (lf 1044940129259290680) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931262867980292) (lf 13086933027) (lf 945846087204700196) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 138548935098396) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 1098987173548294214) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 13087653934) (lf 1044949474168602666) (lf 85837127537679366701088780)) (node (lf 35738221977629) (lf 105565330604086) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1062972117538930708) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 936830095480487944) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9002893890470824935436) (lf 13356032135)) (node (lf 1400875) (lf 119859854393430) (lf 1099008059235991612) (lf 1400875)) (node (lf 50033081278475) (lf 864791192066850870) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 105014769713194) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3178861) (lf 936857584076898324) (lf 11745222795)) (node (lf 133603213598867) (lf 983064) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728709) (lf 122609640030271) (lf 1728709) (lf 1728709)) (node (lf 7986798647) (lf 127556167467068) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659591) (lf 89619862126608) (lf 114360215896100) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 918836589034422300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876611) (lf 114362028228620) (lf 876611) (lf 876611)) (node (lf 909375) (lf 122609641062482) (lf 909375) (lf 909375))) (node (node (lf 86441664369572614215221262) (lf 1335382) (lf 936856486578520114) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 113262583201856) (lf 1564855) (lf 1564855)) (node (lf 16175145191) (lf 882795693293994020) (lf 16175145191) (lf 16175145191)) (node (lf 3326229) (lf 9002776794681489833992) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3522841) (lf 828737104401334280) (lf 548869)) (node (lf 1826977) (lf 786467) (lf 9002893911361545863218) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 12885884992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 909832139095752740) (lf 8255283307) (lf 8255283307))) (node (node (lf 9739988966106397196292) (lf 3178821) (lf 1044949472155336716) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 119859854442586) (lf 945870284111102020) (lf 10994736874783047434250)) (node (lf 120410416455883) (lf 8855301948771138011194) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 1062972119015325738) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 945870280889876500) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 837768490630152216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400341) (lf 630578720997998600) (lf 16443400341) (lf 16443400341)) (node (lf 66528440393833) (lf 129757338239036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301653) (lf 107212852920344) (lf 9002956954059747770404) (lf 31337759301653)) (node (lf 1515577) (lf 7600923335263932383260) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 105012756447244) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 127557309030504) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1098953083654471688) (lf 1335435)) (node (lf 4362346521) (lf 878301994572759086) (lf 1062950674377441336) (lf 4362346521)) (node (lf 178127595151426) (lf 14630518874) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3440975) (lf 7748371182666264117268) (lf 5033517067)) (node (lf 1941669) (lf 702640714760290320) (lf 1098987168514932806) (lf 1941669)) (node (lf 130305886871749) (lf 1135019269169315904) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 114362028539954) (lf 7986913395) (lf 7986913395))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 6789167521225479897124) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 105559559241752) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978123) (lf 882810539452432392) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 107764958068804) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 131952334995480) (lf 909818389160493094) (lf 6107389979)) (node (lf 12416630964) (lf 85769960816668) (lf 12416630964) (lf 12416630964)) (node (lf 7047258181) (lf 1004396185324437524) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 127550328922204) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 936838891842076684) (lf 10000343173)) (node (lf 1400995) (lf 864793393975787578) (lf 8707908139066776682552) (lf 1400995)) (node (lf 15503843527) (lf 6863008549512073887796) (lf 15503843527) (lf 15503843527)) (node (lf 16980484331) (lf 122609506500646) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930122) (lf 3440987) (lf 7305712375291212873748) (lf 1206980094371930122)) (node (lf 16040452263) (lf 837748703581650960) (lf 1062964968028864594) (lf 16040452263)) (node (lf 12322920488879339913230) (lf 138552156323936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 882806688410271800) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 3473791) (lf 828752495416639524) (lf 14161436819)) (node (lf 828761849185206420) (lf 98966515908636) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567320846489067610) (lf 1062954524547579912) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019261) (lf 122609506762822) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069837) (lf 981874339434151964) (lf 909820588183748650) (lf 51129237069837)) (node (lf 855786745484361882) (lf 100067638165556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369543845) (lf 114362028294164) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 630578718649188360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 828739301277106188) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 113263389466702) (lf 127557308317756) (lf 10847144912192639614982)) (node (lf 14027366537) (lf 1080976072835465268) (lf 14027366537) (lf 14027366537)) (node (lf 7584211023) (lf 122606955495466) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3195235) (lf 114359141892116) (lf 1140973575)) (node (lf 63225878437907) (lf 11677319192) (lf 63225878437907) (lf 63225878437907)) (node (lf 1080978823360118928) (lf 138546787582048) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549861) (lf 107764957872188) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 9663963152) (lf 7305793448880598712356) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 7084360458003596869660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 1004400582834143244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 1004418179181199434) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521223348365) (lf 12482723875) (lf 9003074050948594499626) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 12214796342) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040911047) (lf 860278799299035172) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 6789140484234552836104) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 945830694041911304) (lf 548875)) (node (lf 1826971) (lf 16107044899) (lf 1062963873214988338) (lf 1826971)) (node (lf 17248559289) (lf 14631403610) (lf 17248559289) (lf 17248559289)) (node (lf 7449960491) (lf 114360215920676) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731907719) (lf 3293509) (lf 1062926485121892364) (lf 9731907719)) (node (lf 15772016811) (lf 10939727968) (lf 1098992671441977412) (lf 15772016811)) (node (lf 120410282221707) (lf 1135019268766662714) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 1004403883919212594) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 1098992668220751892) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 1080962874132037656) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 1004384089891045384) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515496) (lf 891820484734795844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84626873552489231146975240) (lf 1597464) (lf 8707908128071660404772) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 112160655720476) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 1044957718492545036) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 129756331606111) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3227943) (lf 6272559594774731063308) (lf 1089541)) (node (lf 6510092321) (lf 107214061355054) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 1459221259480481796) (lf 983136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 860280998456541222) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3162451) (lf 9002749779680795328532) (lf 13624254603)) (node (lf 1433647) (lf 100065222246416) (lf 1044949476316086346) (lf 1433647)) (node (lf 114912724033677) (lf 9298239982621621616704) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986896979) (lf 122607492628530) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 3539321) (lf 936842191987621924) (lf 5570207763)) (node (lf 64325524299797) (lf 13690994712) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1004411577682149384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 10940022812) (lf 9002893904764476096550) (lf 14698127515)) (node (lf 33539064487979) (lf 1134992876326813724) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1004403881905946644) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 129757338239068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 8707601870102859120652) (lf 11074117765)) (node (lf 1315106070263537698) (lf 107214866661434) (lf 114362363183164) (lf 1315106070263537698)) (node (lf 14027382981) (lf 7084387492795500675124) (lf 14027382981) (lf 14027382981)) (node (lf 16175177957) (lf 122606687322150) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3244381) (lf 8560090972305744085012) (lf 10537246859)) (node (lf 1974447) (lf 1134986279256850448) (lf 1974447) (lf 1974447)) (node (lf 131405532717255) (lf 1135020364117229646) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 909832140437930040) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29138736029715) (lf 13086515224) (lf 8560118002699601379364) (lf 29138736029715)) (node (lf 1098977826827436180) (lf 13691486236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1567320846489067548) (lf 1099000913752653832) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889492573) (lf 122608834805830) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537319477261) (lf 1080953531236483100) (lf 936856486041649194) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 113261777895476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 81370034987028) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 8707493781512778776584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 882782497342455820) (lf 10134560903)) (node (lf 127005338427527) (lf 13691543648) (lf 1044950569250865212) (lf 127005338427527)) (node (lf 1908945) (lf 981883681256456244) (lf 1908945) (lf 1908945)) (node (lf 7449731119) (lf 891817740988891178) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3342691) (lf 1062930883168141332) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 12885426200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227757748243) (lf 122606552866852) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135041812513980596) (lf 13959159868) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 878297594512916496) (lf 8560172045895129923620) (lf 1237015)) (node (lf 135802102669491) (lf 8855247889082935050268) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 122604942229516) (lf 942181) (lf 942181)) (node (lf 139105000128748) (lf 1044946177043005514) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 87971467575436) (lf 12885426211) (lf 882803388063383602) (lf 87971467575436)) (node (lf 1564735) (lf 12482953274) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 860285396368900132) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 936838891573641224) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1098953083654209544) (lf 1138821)) (node (lf 1826959) (lf 983075) (lf 1098976173398655026) (lf 1826959)) (node (lf 581699) (lf 16913105020) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 1004418176631062564) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3260743) (lf 6125057704176870785044) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 131954482544752) (lf 8707908145663846449220) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 1135009369001033786) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175177961) (lf 122607492366386) (lf 16175177961) (lf 16175177961))) (node (node (lf 79724190736521) (lf 3539313) (lf 9003074038853966594068) (lf 79724190736521)) (node (lf 64325524299827) (lf 864791188308672536) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 1004393985495842824) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070710125199416) (lf 1004413780731969604) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598984) (lf 105564055535640) (lf 936842192121839654) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 112160655999004) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 122609640112210) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7231790286609372577804) (lf 4630585349)) (node (lf 105563922071696) (lf 837768497676632116) (lf 936859785516105784) (lf 105563922071696)) (node (lf 1630279) (lf 16912449656) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 860288695038050342) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3293523) (lf 765693304540315668) (lf 13624500363)) (node (lf 61026049777679) (lf 113259361976336) (lf 1062964974739882066) (lf 61026049777679)) (node (lf 936861435992506508) (lf 13691191382) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7718199347) (lf 1062972119552196658) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 3391869) (lf 7231925407792333471780) (lf 5570256915)) (node (lf 134702591025331) (lf 119853210615832) (lf 134702591025331) (lf 134702591025331)) (node (lf 999919527894007962) (lf 114358336872456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250171) (lf 1062972120760156228) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 801734196187250730) (lf 14698111115)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 122605479100436) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 1062977070374420584) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7231862348606289805445) (lf 3326259) (lf 6789167508031340363788) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1080966176089964602) (lf 1062957271447273532) (lf 12148056197)) (node (lf 1712327) (lf 864790090944610356) (lf 1712327) (lf 1712327)) (node (lf 139104127590605) (lf 1062972118746890278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 3375457) (lf 7231952420594004721684) (lf 112710479126669)) (node (lf 131954281660560) (lf 837755296490422296) (lf 131954281660560) (lf 131954281660560)) (node (lf 8781650092566125297806) (lf 138546787385430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389300) (lf 122609506648120) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182728842672787832836) (lf 107214061027363) (lf 891802890870947876) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 10469769244) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 860277698176778252) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 1062958376529264710) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 11677319203) (lf 936859784576581674) (lf 51131384569877)) (node (lf 33539064504349) (lf 12080578612) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927719) (lf 1044957719029415956) (lf 7449927719) (lf 7449927719)) (node (lf 3260681) (lf 6789068426640514777096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 1098955282677465100) (lf 13355835527)) (node (lf 1035923583015338118) (lf 113262784593998) (lf 134148203970620) (lf 1035923583015338118)) (node (lf 1044949476048404616) (lf 837769594302578742) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175194319) (lf 114362028474410) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3260777) (lf 882786896999645204) (lf 9731956875)) (node (lf 102816485367955) (lf 14630469656) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668770955282) (lf 107764958093380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 122609640030268) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 112163273441296) (lf 891802892347424804) (lf 5838675991)) (node (lf 100617327796375) (lf 8043600157037493141532) (lf 100617327796375) (lf 100617327796375)) (node (lf 843843) (lf 891817738975625228) (lf 843843) (lf 843843)) (node (lf 1007735) (lf 1098989372571549770) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 1671203) (lf 1044932977064640562) (lf 270351)) (node (lf 516143) (lf 12483231802) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 105014366797860) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 765686707470549000) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 114358336847880) (lf 1138823)) (node (lf 2214830097) (lf 16912449571) (lf 882806686598266936) (lf 2214830097)) (node (lf 1630403) (lf 786518) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1044940127917113380) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3244363) (lf 738671706776043540) (lf 2885804043)) (node (lf 11476967565) (lf 981863889643962384) (lf 1044949476047650886) (lf 11476967565)) (node (lf 8634058124478159274122) (lf 112163071639616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145169) (lf 891817741525762098) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805715085) (lf 3277173) (lf 7231871364596804927524) (lf 10805715085)) (node (lf 33538930286629) (lf 102261024309272) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 860288693024784392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 122609506746436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 10939449368) (lf 7231952430489609371686) (lf 1946378251)) (node (lf 106115288719541) (lf 9298086840443081441308) (lf 106115288719541) (lf 106115288719541)) (node (lf 8929278100447367282850) (lf 1004392886789505044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1062972121699680338) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 6789140486433576091660) (lf 2483200005)) (node (lf 352291) (lf 1080962877555081268) (lf 1062963873617641528) (lf 352291)) (node (lf 12027736550504854511682) (lf 819750795464851502) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 882810541465698342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3490135) (lf 9002776801278559600660) (lf 15944059559941)) (node (lf 11745452199) (lf 9664659472) (lf 134154378182748) (lf 11745452199)) (node (lf 1695823) (lf 119860458618970) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1099000916571226162) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 3359103) (lf 801730899799851044) (lf 12013707411)) (node (lf 101716973625493) (lf 8053850136) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 74773166784520) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 909835989198389318) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 112161126055964) (lf 7231952432688632627242) (lf 15944730714125)) (node (lf 102816351084699) (lf 119858445107246) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 891817739512496148) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1099008064269221996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 801717703512834060) (lf 2617319431)) (node (lf 30239724199943) (lf 105564055797824) (lf 111056849027132) (lf 30239724199943)) (node (lf 1630345) (lf 927853685504589876) (lf 1630345) (lf 1630345)) (node (lf 9298240007368016167116) (lf 1004400584847409194) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758603405) (lf 3490145) (lf 9002839851673342902292) (lf 13758603405)) (node (lf 63225878454323) (lf 85768349646872) (lf 63225878454323) (lf 63225878454323)) (node (lf 16174948559) (lf 9298239996915272777818) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250566708) (lf 1062954527768805432) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331460) (lf 13087211555) (lf 90166127984676) (lf 10182836931263069331460)) (node (lf 65424633258023) (lf 6641611578635998052380) (lf 65424633258023) (lf 65424633258023)) (node (lf 70925010313249) (lf 1004393985764278284) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672121417788) (lf 1098987168514957382) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 12080021539) (lf 1062963872678117418) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 13691699254) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 1098959680724000788) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 666607517815701512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 936857583540027404) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 10939531350) (lf 7453376426261984362564) (lf 32438747488267)) (node (lf 12175328519692063694914) (lf 1080963973643943990) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 122606955757610) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3195245) (lf 891794096254402580) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 16912449560) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007251) (lf 14966030399) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 127558314950716) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 107212048171024) (lf 1044949473765949476) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 837755299040804892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876579) (lf 114358605307916) (lf 876579) (lf 876579)) (node (lf 115457138689183988937637950) (lf 13959397439) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 704579) (lf 7748515314347014651954) (lf 1319067)) (node (lf 1564847) (lf 12885606464) (lf 1564847) (lf 1564847)) (node (lf 16175145189) (lf 1004410480049553444) (lf 16175145189) (lf 16175145189)) (node (lf 3375385) (lf 8707664918298619166728) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p36070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fd603893f3808e024a9f8c7830f161d9a216c4150082056c9de842ca7cf4f9c57e53ef8f6a194c3b453ed8aa61ecc2b2937308114fae2c8802304f10f2e1fd83caa7d301240388092908321dc42053e7980e0e3c5f353e5803a008c04953e38042024a9f0c07104f14f7e2f685e90f390bb612082eca7bb1cbc1e553db8c1608fc9a7536b8f6a4daa208c7b708211f6646a87d8a7b309142f28274a6231a44421d31110854f5e07482bc8bb7176c358835f0b06099c3e788ee879b0fec1e653d587f61cbc1e653d3835a07ba9e8c7a10da61d729e7c5a70bf520be4178af88cff19fc33d859e989708fc04d82889623169c216438987122c4462d8c490736312a62dc38f0726316a588c38916222c141c88b089993014c0b64cbd997a332429f8cc2a79b1e8c3ae53cb807a10ba9e4c3fb0d761afc1e453c7847e029c144442f8b5a10ba3dfc5ad0c16105411f809b007a1efa447c8d5111d01562e3805504b54f162e286eea78704bc01f833126524c840ad47fb91aa1fea9e0c69d0d2a1e729dfc41503aa4cbc9b493bd91221ff643b87fc8e7716342c7873a98fb17bc63e53bb8f221e343c5826d070a084416448e98f221e3413782c8905f0b2c57382d115360b4c57d83f9131a26242a987af045a1fb42b3882f035a06e4568854115ed20be2a982d1153608b41698afb0f5e26244c683f905962b9c3f68567105e0f3414d829d10762bfc2a28ad1046607ba41dc7b70ed920be397873915fe14fc57b47ed845a1ebc2a9866907ee03a41d688d711ba25044898813108624fc3f6891127720af408881130d1e1a4413e85d300be026c018860b0b460a2441f883b11aa24943e488e9105e004c2c1826702f21bec0fe877f03361c641e653b98cd20fdc07482baa76f1e9c20353b58aa61ebc2b3477181be0354067877100ea00b29d1c243068a4e8a9d9c5ab006a4d1a9d8c2a520dd4d462d59350a75f16bc305823f01364d2c1439309103d4eb642687f2a757107c2ae844ca7530b24058810509354e9e0538286909b24c442653a584860cfc9d1c05304b54e869d085b30b5e4a6a9d0d1710b5645ca9cfd39f251a16c4962539f8b5616b4947442b828e13ea1b3c3f506cd021e01b842b010e4e763e98888a73700dc0189078a6e30fc49b85399806e10aa9cbc41f00ee04142264277848a01f41638276a6eb107c2ae93751c8d4e560578498a72706bc0d58498a72321e49c7c94110854e361028215024d4e2e2a9856703ba4e2646c93879272202a9c2c72b0e52167a9c1c24504ed4e06057849a98fb091463e537f87f210429bec5b90c014dee396876ca6f3068c29844d78aba041426b5377815e12729bac07d08994dce44088df91c2237a9b8c22f08154dbe39381a707754db61fd873726d719cc3ce41f38d92051c18141f183e207fc0f9534f8b064d3c31d5369863a4d9e096815c84a716a412953658bba01ac22253638166164c2c8858d052e06c40165361a5b24d7e044935d90421f4e49987d2a6b71cbc3ce53598f6a1d9a9abc90110454d563a8863aa6a7224c4434427882a109a9a8c7530c754d3e47e893111c94d363a886dc849f08ec127534b847600ec12a53498c1218da9a3c23b268b0cb412a5343882a10ba9a0c60b0c6d4cfe3a98638a67b10ac99dc63b2673222c480c92512014cde19688378ea61b723e3c7c7123e1b723dfc289106e1efc99ac887085d227644e8931110d4cce0ea80c8a6632274498881e84a300f411f85b504a14cbe2d88041085d4cb6363873906094cae097815ca65316cc1988254a64f088c0fe85651026250446b532588361aac09784f6a6470574990c8250ff3242c3fc531f83aa032a98ec80511c224b298dc8591282249a3e5c72d0a7118f621087ca8c7318f42b68638a633182431d47cb8c5202dc24d47c38b4a1f4c3ec87c30f96246c47c86db0aea17ea98bc737079104f62cf86830d761e72002c00500064c5a09dc13d0276086226bc68109ad4b462ae868109b51dc60f281e7019e086409d92d08edf1dbc3c08770a5a30914070802d03ca079c96852e784920cf497353178d5a0bb241ac55d09ad1f3e3e78834a62b20cc44cc8d511314bee97d8836a6271dfc348893f26232504486530f92622272449c7bf11254c36449893111e14c2e25984af23014c264988836a5ff182c97f48b58f8e22d2983c5d108854c162fd88f38f8623ca429c7c710a522563e18894a6070a6c8975301913e249445952ff91fa18ea97ec89d25f724c447e52f98f461a42416c9331059228e3e588a2a5ef20b44998838a5eb1ea4388482b926220aa979c85125e3249441d52ef8ba617ea976c8dd25d7244c3f652e9830606040164c7d80fa09e2594c863128224d2204c3f108112c6619a813f06050e261c48b1907320e3458b4b19871231f41c58b2887130e5c1c4839516314b9e09f86bf06054b9610092e3841207ba970c1ab035e127296fc203041607ba96dd245065a453296cc23b04a14b5e96c92db25ad4b4e96992df06160c7c89d52dfa3e60c348ad52dba5b6459418691faa5bb1e243c0829107994b6696c832306160c7c8a252db86220c9c89a52d7a5ae4b6696c8317065a44ca96cd153062647b296bd14723d20c6c91452d5872a0e5c4d552d3a3d6452c1899220a5a301e410c4429882a10a2967c22f080d) (ReplayFast.packedGroup 6 0x1022a40c1af0a7551fe1058126a8fb068c2a1871d0a6151ee243853aa8f34faca3bd3570c755176111945ca8eb1024a39c88128e3237c2b4546f890e135aa36c48728d706e439c853aa8d30884a33c7b10811519621884bca8c71fbc44054618f661022a2fc04904b5195e32b86e70ecd5176a15938903c1516e46f8848a8b303ac262545781d6512ea258112a8ab2444348545383c251469c48564a89f220c48b544d80924f5aa25d2eb11ba15a2a24d4430ad1511e4028880a88b1594a21c8df1229510633782bca87f17949f04115822a50f6975880ca87722d444654398e3a14baa1bc15d001a0322a1ac75f2867242c46c5431a8564bb4089542f911e2062a16c84110354f9e02993d78b7a096a9e1c7cd11ad4efe036806f04314ede3e48818a75316dc30053a783fa23b23f8c1110d1e1fc448b5399803e024a9c5c5b12825160e4848582a6f316dc9fc536b8cee1a8a9b4c71d123d4d860758112a6ab1e949a6c5450ac94d1e488868ea67b21ac4715337828e1b2418253358eba16ac3af47ed87f61fb23b8c04d0ee14ca62d89334a64f154c993531f882a4cf22edc23d0bb54c1e111938a810f105404352cf88424ea2588c03526c1252e01c931e929316ac9a649478b664cda4a2c5ab26a903de2ad80f6928700dc58849418e564daa49fc3f727ad24e69fb93e6926f0fc49db493384764f0a217c415085d24c620a9398925701049df49258c2a4e9a48fc55526f1244e20b930691c300fc99448d58b664d1a129c23b04a52326020936885d30904174424d84760932205c3f108150aee1fb82ba850b08fc1424289847e0a22143c23f050d10fe20b843e888b105c222436987ea0da2133c23d04cd099611e826484c708f41314269847a09a215ec3f70579120e20c848286cb0fd41b2436387ea0d8a15cc3f705710a0e11f828284ab08ec12a42ef84820bba175c24105d522161f892ce880f0fc420344f5883613d2220c4170881110e20b844289e3106c27844f3883613ca298c5550a6113162ac84c48a5b15542964813910a204a441c885110521ae442886a90bf221442f484b910a212a403c885100d1fc644287f083fb23840fe480f91c2203a455c8e1115521de47088c88fdf23843f7480591c22012009c877002521d643b8874905321dc41447e790ee1f9a3edc8770fb5215e43b88568f9323543e448d391aa234a3f2c8d50fc922de46a88b69223244c48848a9922622a2423c913108d22f649588bc921724e449b48c592722312432c93910c9239e4a088e68f9b25043e648c39282230a45dc941117522964a088a490c72504431485992822162484c90b123d234648588d090e3242c438486192162182467c925119d227e492889e90df249443747e1924a1f82338c9330ce12076498881c8f7b24c43de48af926222ba3bfc9470efd23ee4a5877e91df250c3bf48ed92921dfa475c9450efd239e49f877e8ce32424338461791f6185a2c1c8eb0b0523964738582903b23942c1481b91de160a40cc8ed0b0507f640d81fc902f20640fe4813903a07f2405c81703f91f3640981fc80271f3400947c98f92004a3e2c7c500251f063e080128f7b1ef400945678446154c2b388d91272202c0d081df126e1c7c3ae88d71282218c18e83baa68b08ec2d5934487770fcc1dd43bd87e60ef2297c5550a5d14662ab85188a3b155c28e451b8aae146a28fc5570a3d131e2ac84c68903106424044858832121223fc41908fd13de20d84f68acb154c2b245618aa615822b1c5530ac5502e2ad940aa80b08bca02467587f619d23e5c55b0f9510461fc8410a7c309149f053dd87f64f72a15c22d27694f1e3d9937091d318549e34101820223a29c9c42127254e56210939488571b24215537788424dda997c415265d4fae2d7934aa65b0924996536f87e64dba9c0c42127014d9620b9364a62f0fec98b42c987fe0b2212dc24304b5136e2ae84da8a6b156c29a449f8842127a24cc4210931125e21084969633092458c44d58aba1352269c55d09a513662ae84d886ff0ff41bf438387fa0e0a1c2c3fd07090f3e1fd83ce87930fec1e443c787f60f1a13cc24504f109d6122827484f7091413d42ff84920bfa181c249060513ee21184fa84e70914139437d87fa0df21c0c3fd07010c1e124830686030924180430584920c1214bc247052d126e210849a893b108424e453d8ab614f229cc55b0a7114de2ad85368a77156c29d52e188424b82226c41f089916762ce93eaa74717149d14055848601520f9c24903e550a602393e302d9509e0c9942591b62006495880084ef17bc13b4815902a07f2a11c041268550860ae941fa77a4d0aa0ec5b90c02506e2c786eea833217445fc8e1117d216e495885aa82f06b40f4541584e609d400a858504b5504e36d9411a686503e4478920a81b04b4216464b8ff6248231fc63f0c96167aa05c1b70f95113603e85ef0899502608080fd0059501e2c88023270550162a987b30ac94b760da92dca80708841e994018342077a07bc1b701ee08629ffc22311c6077c408c88510214ff611793ec8ceb1cbc1e445698aa615a2339c6750ce6167a9fdc8db125324ac49453f7a7ee2bbc1c88aeaa7ef0e6c1c98bdc9f9b03540f84fc5a7ee3f340eb81d91f893f367ef81d31f994fe62f28600a7ef3f647e381d52021)) (q (ReplayFast.packedGroup 6 0x38bcaebc753075e2fe2aeac6bf0601574e1e98c52aba3026c06455cf875e57363058c4aab970ebc17755c98fc2208aae1c3fd07f20e92a0cd4192aed56f65b38b6507aa2dc2adcc15b2642094aadac5d12b67018422255b1807e5702ad5c5d1279d55b6021956c9ca31adc09c84f49893242436d43a187fa0e846248e332b562f1a626c6db12122092624ce511bce56e41d08e3b07fa0fe462483fb188e1e443c483af07aa38bc626829d0ed939461d083fb07fa571c7198e512b66311c14c8e3b075e38ba728d5c71c66015471f95c307420ff41fc8e591ca23684ade80412b6a312435682ed10aa21343fd891902b61b6c1cd95b0ab8f0fec1fe830105fe1624ae2c01904b556d6ad5831d1c65394672c83fb07fa0fe4a958e512b6a38caae1d5c51cb216cc2d895c2ab8b571402a8e3f0b5a0a9c72a55c59bce16d42848e3eab87379c02a8e3eab83056c3fc882504a956fe35686daab7b0fec1fe8129025a0bfc71955b7924653a6414825498b70424a7443a187fa0fe41d08c5a9c6f506428f4c5bab6e0fe471b8c5b15d156ee0c68ae89ca339641fe83f900a6096c2de8e5117ae0e8c3868e36ab7356ac71983fd07f20c34ad855b7ab5638ccadb8de7062638eaadbd5ab1c660ff41fc95b31cb256d618895b0ab6756ac71983fd07f24e8c6d0830f2b630e8c71b55af809256b62e2825aab570fec1fe830105fe54ac2c486bf0032368412d8e590662379aad4c3fd07fe569e0388272ab4b19a434755a387e61c7c47354638f6208aca3155a18086567e213959da9424b62361c6c70d85566e38f875eab33436492083312295565e01f824caa4f03d4a6253558a7e1c743d2822326aa0f8ca935535845a03aca9a8568ab2b035cac9c23103dd564601a85b3064e563e045935d04a9563602f803701164e74214558b82ee1eacac4c2292b0f064c40088db0ad156160dc87390a7154a63d29528ab07068438f83baab0319743b6557f8e060e12abec7a50a7e1592a75c22d29d555ee2188510aaf308b42b455778dfe05fc1b455758a8a0782ab9c1770dee1472ab8c829103555be16c86cd069d55b62da9342aad750cc3b0493d87b624f2ab4c85f11c5559e974802d05e60e02a29c22303461504a29555f8726557aab2c39302ea1be41b44ae58a7e2b92ab1c229032d558637b8710aabf05d4a51555d9662151456d555b82d207a2a51c7ab0452528aaacc5430909555e11383df0f4e0e5420354f3820619dca795555835a0f32aa9c681020a1362a91c17f2a455546184952b25ad553e432887aaa17542c9a1548da7220aeaa30c22f28c15226393948c8caf10c4396848728f6195c29a84b5041613e4322948909a9536647394d8aa9b03ac10f93552a974bb408854e1835a5382a6dd4db0221512e116944a822b087c08a81daa787154c0bb93c30ad15526400818eaa7754ec0d982feaa8f16fc377554580be099aaa1c211070954ee0f9953b060155060a9821d03bd54fe1119354aa7b33142a28b96aa771b1c29c55398f164cb41c0553783020df2a9ac4c52a6722a446e553181be4f4aa97c0df03d154b648a868eaa5704fc17f55298aca549ea19875caa4b108c2108536aa471bfc1b35521804205b2a8fc4872a3d523e0bb948f114d22b640988acaa3f1e043c2853b041620d249ec1a10e3e24f40f0551d9002202a40ac81503bd546e02f85d3276d159e2a28566aa3323cc47255178ff620fa3efc8950fbd54560d283baaa2700f49a19511818a543e3f38890aa1b0a2402f87c9107d542e2fd950991e62222a81c1f125be07bca818126aa0f1e443b655058a7e5012a81c047011e537aa80c73705260f329dfc047277e00b2a7fc04729fb4efc04954fba8661592a65c653299553e640094f790fa102aa3dc72d28f553d645e88daa9e7112426c54f1918a2362a77c139276d53b620481e1101e2202a75c0eb022153a634282d6a9cf52849a154e580a6096aa71c8bb11ae15a2a70c28b27a952be0d094aea9bf06a40d5802ca95f0f6ca5754dd835e07baa6dd2eb102d5366486868ea9af06b49ea54d58352058c0f654258ad250940cc5473a8e6102aa69c7830f161db2a68c63b299f1f9c483472b81be19740f893d303de1db43b781ab0e564e8ca66c2970559532e397876ca9931e9c1ea9462a98f194c9bd54c58cde1312361c6c30f39530e33782baa98308cc9e954bf91e62082a5ec03d01911fc607486690fe1520e1f09482a9774baca5c549587b65252a5cc0e9022152de3c982c8a96b1e942b254b387c24fb2a58c1a1295f1c7c1de54ad8f4e10243af890b10f552ae45588eca95323ac45e851ea94f06bca3d5449a8921a3aa52c62d097551be26e946ea94715a4a128196a86b1ebca1a942a91ff23cc47f54a190522242a4fc407288e065aa4ed2e907054fb611093eca9371ce429e54998c9e167a069c0d3019a00b2a4bc17f0a3d525638f81a107e615143d282230aa6235c46c8863270e242c1de83bb03be07843af875d266a026c30586ad025a18dc47e9309109a207414382ed0dfa19b447354598cce5162a49c04d01c1518e2049463022152463349469289e1a3aa47c801032520569c38814927b1d7c408c811127950f60f0943d02214fb62a293eca91b069c298548b886212e2a44c4470b3d521e0389382a90b17949c154838f4e) (q (ReplayFast.packedGroup 6 0x126c7518615014e20743de84ef1d5214ee29d84faaca700dc44888890fb623cc0458393279d59463ed808aac9f0ff41fc8938988f4c2414442e585ca0a9c7d942e595ae3cb414c8e812bea3d44ad48d4300c200dc1fe83ff04e609d4b12801f0b1a172c75882e51ede126c25f961b08852b5e56b8f2d0b6216b47dc8fb32c9a311c1508e80ac9b09141fe83ff06825052623cad71e5a16c47dc95f51ea256a46a180370ade3b74b2695d51d62311c77e564d9dba350c184833b068a3ac477e8dd5075e063409682ef10aa1f64b1b4ad7ab5209141fd8205041a0ff41ff85a30b4e16947998f391a4e09cc13a941527465894155801f0b1a0d046dc8e991ae207a414b8ec51dce06340e98e69075e2b5a623c30b188d0b7676982dd2c9359242d485a71bf5592679685b51c3d0b7676983a12c66589c16e95a92c91592e42d880aac9357d47a88f2d1a86018402183fd07fe09cc13a9625003e16342e58eb107f60ffc14b8e8104aa3bf440f83af2612224c47484431ede12fc24d5647825e590e0eb815c989f163432f42dd87423b4cb13963305ba313cb1982df2c4d313e1d08ed3189e590c12a4c4f904223cc1d095f51da63c342e885fb07fa0fe438683a91d890b761d08ed32c4e313c16e963305be3b4c79c85bf0dd60e84afa8ed31e1a174411d862d07fa0ffc127881f104e208498487d911e617ec2fc86850f52197c2c6861d0c3e09ec7898e6900b201c44928d270cd200d4b1c8088ac8b56a41d05643806a34b2b20c3fb07fa58fe09f8306ac7b05dcab0963ba63a064ab1cd5a5108624fab13c3fd07f224e41d48df2989f313c1fe83f90712589ab1bc0610115563e01f818d2b1d313ead083a4988f0fec1fe83f9075e313c623839117ad0e961fe83f907120e9476256358b2a1bbab19c3092baa58cc6fd8e9906263b9ab19d5a1061257546f7962f2c63570c6f9562f861637dab16d50f2ba158aead48d22ac5356a468d5627874637ca62dc82710421f64479808918b617e2b07c8992c1e126ab12c3fb07fa0ffcb13827285bb0fec1fe83ff05ba5884b12962780420c1c2c78274ac4b0ff41ff8272ac4701840c6808aac430ff41ff8e991bde09cc02180711a36587eb0b92d8abab0fec1fe83ff06020bfc2c7802104f531d61fd83fd1e72575474c42dd87f60ff41ff824118ea3cb470f8fb3082a56a46a1961f1b1a24c4443889110524fac16e827304ea007c2c685cb052e20743058e80ac3f57d47a8806100860ff41ff961f1ede09d41fd83ff0b1a172c1728e81015b02b414b561fabea3d4403080432bea3d441fe83ff04ea587c44d882904aa0c4c77e561f8b1a172c9c0960f897e110a678c09b018931d6678960f18ea34b6ad48d2698eb31d4ad48d4698eb31d4696561d91e617e2696c0431a5a586e4498887268534b6afa83fd07fe09cc13a95a900b2007c2c68d2d1a62126c25f891298eb010c20a8c750482182416f82dd1036585641492d898eb57d41fe83ff0b96174413d80711a590b7e02195ea85bb0fec1fe82df05ba31d2b07ccf12c1b56a468842e58c16105412083fb07fa029c9a18887103a1ef417382e518e933c6afa8cf11e1a56847004cf187de583c6fd8cf11c465834b0a8e06ac1b00dc2e88061082e09043049343110e22444448893103a1f6cb065615806e33c42e88061082e09041f796131bd6182cb0a88f9103217e42fd86b70d6a1ac43d4868711da22fc9a188871122224c3ed84452ae6022ab0cc88f2685585e4139615911e24c2b07c5d100c2105cafa8799042a0fbc01a961519ee3ccc96c960f104e208473487d911e6584c04485f909b6042434284e71e35585601a84172b3a250ab09c3fb07fe584631480b7052d583e2e880610482182c96c881f104e2084449881d0fb258364798913088a1adc35a86b1011617e42fd86672ae61ea4b05c8bf11d95466a8c85faac1352fc2fc56078c162072b02d5590741580e3fd815ca8e318542414f81aaca51c442e4dc79f0207546e34dbf9aee36fc0ea8f4a9da7118c7694897916a225ab00c5b306360952769c3fd07f224e41d48ed2abff156407a81fcabfb22543e055fb811657e63e9882125b156e609683192b7157de3e48826abeb0ff41ff85ef00fa09eaaacc3fd07fe4f629bbc03f064a0634adc4e3f8c3a4dda719c73d0db9379e2d7825526ae4c626d0c09d2ab203221d0ce331b420e842858e3e9abb007c07043a19aba379c02185b5074257ce18495eaabe304e427b55ef813a57b641387e5019157aea7382549cb3174421f4e4d814e18542424e3b813a0322719ce4d1aba379c11d95eb1cb223846ae8de71c6600fc1d083091c76209aaf5cd5d1bce00fc1d083090a1238fc2da95ea9c771fec71d55eb84aa209c3fd8e331c7738ec0ae55e983a60572724c29b03dd38ee0eb8e3a9c6704bc0968e491c66579e1fd83fd2bcb051c3648306abc7187432f55e1920218d2aefc24d2bbb572406255db8002000c14492f305dd576648686909cab212c47d4d5d854a3572717c15b0c961b6a6aed5d91b423574102820d054e0a6471d81e91c5e074caed8e3b1caa0e843c883fb0f120fe45bd83af1c660cec72c87690ea62e32aedce3b07421e441fd878916960ebc1ea8e3316ba0cec3b455d987421e441fd8789068a0ce472c8e331c760a9c14c8e550ed2) (ReplayFast.packedGroup 6 0xe84afa83ff07f23d5c2e895a91a8e018462d92d89edf34b416e84ad074256a49c683ff07f2195416b4d2d9f0e350c2e38b790b5208ec1d095f507de34b404092d9103e209c41088930fb2223c4798e6f19ee3c346b88bdd082e1744b1b853b088a02242fd822502ee1ef408581350272204c46095729a5b350c7b78d430b8e2de42d48827111e4d0c69683a09f0f350c1d08f871a5a3e965bc83a12bea3c342e88cf70176171c2d482dd07de018496c881f104e224c98787d9088a110cb1b8089044a05dc0758f1b096212947998f131e4e536c3048529014a12127c3cd430b8e2de42d48f872b3a39ba7c3cd430b8e2de42d483a11f0e0954189962a9f0f171c5bc85a929cd3dbe2e38b790b52092c1d0963304a9350e6a183a09da7171c01d804305ba3b4c6b884b11e353b4e2e3803b05ba12cc2568d7c9a8756a42e380350076010c16e8d271da634125bcc3a12b5258141d085c704960b746a1803516f23dbc7c38fb309663e927c3d6051a862de47b78f871e5a39bc445890115ae0b741ff83f90c6e1a147ccc0d905ad3e1eb028b7905ba12bc7c34f6f8b8e092cb0282dd2c9216bc2598fb296f358145bc8fb31ede3e627d2d6331e5a0954a508e6e9edf58142e3824b05ba3dbcb244f99ac0a2de47d985c71a8600d496c960505ba209c4478e6f1e5a3dbe2568f869ea302742414e6f8b8e00d49a14b79ac0a36342e38d43006a16bc56b8b791ede0274737881f104e208c98787e512021214064863b0a863e92737d60515ae171c2d783a12bea3d440308035082e08ec1fe83ff27d609d4b1285cb1d620c6c18c8fb91baa141c7cc86b729dd2de6b028d8d2c263a04b0285c71a8600d42d78ad725b2026c40f882710464c243f28901050e031431b863b0cd21e8c988893e95af182c3048e812c263dba2e3d60507422b5c73785c71b1a56a40188d428b8f0e84ad48e6f15ae171c68880311aad171e56b8e6f2caa171c5bc8033006235449d28e6f1ad2583431687910f124e8c3b48d971ada1d4c3868c3696f32b5c73796550b8e1094b06802f0742341401c8d0b2c4a096c5bc93a31a360c243058d4b0d5a348cb0ec3af2bb539be1528e6e9da712bc69a4e6fac8a2b5c16e8ed31cde37eab06cad705ba0e84b13960d2c3a56a4769560d95ae589c1d08d5700625832b13c3a12b52589c153964cacab595401b80311ae15956693803d1a0959366c880311a8d589e16e9627095e12cc7c65627874256a4b1380370556351ab13c2ab1e6558766fd84b31c45586e6b096131af539f62e885f897bb349c0308f0c95af2b5c16e8bdd1bf639f42568e0c9cfb0e8456b8bdd05ba58146fd95a91cde583c27183ff07f2139416b4e6f895e38325bcc3fb07fe0e841fe82750b1a09cc00f82971cd20a9c1fd83ff07420ff413a858d04e6007c14b8e651ac2589472e82412bea39bc20b96051d02172cad482dd0f221e24102820d1d0a168cb0784a11cfa1db40f78e7303b21d5c3048b8316f20b8c9a7560f8f321e241ff83f9271a1a8c16b55cbab9e376641f87e52ba12f76b0282dd0f321e2415282a717ba138c3514bdd874256a416e83ff07f20b5c272938c95af58141d084252b522f7470f8d4315ae24c414c9625054e0a944438e811d623ecc77e8d8d2612573a5eec3a12b520fec1fe83ff07f2169c9a188910fce09cc13a8059003e16142c685cb052e589c15295cb0d0a0b5c084960f19e234145ee8dd8ac1f169c9a188910fce358468c8e6501962f740e98e61274a3692ae5c3ff07420ff413a85cb2ab3169ca0ad3432c3a22226ecc3a107fe0ff413a8585054a0a9cb129343110e4c24a0a95591bb24e947468ec12b9e3b7a6eccdd91b66573c6d455599aa24e946b45415847e0e841ff83fd04e60164b12934311221f9c20a9415025a004c04d8d69285b0ff41fc83a8a82b3594749935d83a657425eec88911e622443ed83fd07f2594c04593cf07362f727d0d35d2b2d3d76097815a9e131d5c6f34ed9875e39a216ec3a12ab20b72769c043006e3442765c12f07f60ff4af383070d7e3e8274fd39d268514ee04d809d1cd2584c78942e5806e4d0c9ce808885bb3b4c1d082dd2c9e0b9456b95a92bea09141fe83ff04e609d4a0a962500b2007c2c2858d0b9614ec6938d1f1a364e94b268d0b1a960104b2c453b87f60ffc1fe82750b1a09cc00f8297048a505418485cb0b0a0164b12964f15ae57d429d8f0d1d8a3a647348417274a59341208db91e723b9c09686ad075e50b41778f132c1e215229dc3ff07fa09d42c68273003e172c2c7802100b2589412294152c9e0b9456b95f5006e3a7cb2a96591e121adc7ae8ecb0a763b627aec3ff07fa09d42c68273003e172c2c7802100b257d4b268f5d1f4214eeb0d8791041a110c25f849b0a753c26120841507f60ffc1fe82750b1a09cc00f8297048a505418485cb00b257d49a188871126213440e965d2c9a37847448f09025a572ab2ec3fb07fe0a5c7658e610886185425f849b1d9d596e44c8818acb359541fe83f90752595e366834aacab090420a83fb07fe0a5c19f93a31d9639847718ec10d5a0ebca168ecf093612fcb0d8912a85b1854a1688e89d3f00dcafa841507f60ffc1fe82750b1a09cc00f82970b96163c01080592c4a2b5c3c8820d1d3e397411f9343110e224c2218445097e)))) (q (q (ReplayFast.packedGroup 6 0x384a08acd9d04a20d546ab8e0d024214045ee8e13006e1adc1768855116e13dc1fe8b0507f60ff41fc8169162a2c5c54e8ad5034e0f4c08a4bdd84a20d542808e130d6e0bb4b0c88548c3f03a411594c8896737bc0968041061e12cca0f815a8967063468884711c1911863e78890874312cc1d084611bf6355c30f83091af638a419e8d9d17ba36746e3c8371bed361e09080e0906f01049a188910ffa20da6bdc4b308c2355c62e84b32bce118470983a11aae187c1848dfb1af659046ce8d870b8e37da6c3c041282136062558e191c0e029c30a852309ee4c042424d7b98ba16540568deb0c16579c70986ab061237dc6a8c7530dba2474629c90126a1187eaf383fb07fa0bfca95830102521afc7148e131bf636746fb8c530c3e31761548e2298a71e443c482a90ed1118623095c68c3f01041fd83f9065e1d4c2e38c5318ba24841e9960288c311846bd8c5b0742579c30f8d81054a35426c0c3091b020a940208d6d0b8e24843fd932b03ae361a6c0c2a51b0111866df84609b8706342164dbf87f60ff435f833b060135ee15382a51b2131d6415826498b70fec1fe83392a550e8625983a10b6237ec30fc2a51ae10e8625995e707f60ff430f8c5b0d7e0c1c180833b067a04a470983a11b39316e7148461854a365a1d0c0410b4e16b42b7857104a208f41fd83fd0d7e0c04184833b1bee387c6ab8e2304f637ac41b87f3115e13dc29083a11c0e029c3de805f00d634442308e00906f05740eb8e188c3f0b646fd8c7506763ce2259c2d9096616d42d98c751e720c2419e8ee71b7200fc5ee9597104e1fec30f815c896712cc41b8c5b008650b46bd833104aa209c447932e9af7010c6bd95ea9b43006401280e09af70fec1fe8309064a0c0435f8ee29aef4d0c99c863698b7316c6d6804307fa0fe4af983a298b736cc18f82de97bb04a47654b7987f60ff435f8337060120de25982d91b7220dc184833118e920de773803f2bce3c8412a88270ff64cac30fc1d71e4d171e355883689670fec1fe92e72c8254ac3528309096635c4127882512123b9c79c82a9128e3cca277c3d50dad02b61fd83ff015912ce1fe83fb2a560c2416f44ad8e1a1b6a1d0c4ab1c7d0b762e985f884f70fec1ff861f015909461d085c716f216a46bb803504f6094416e95d50612094c413888f1cde3e946b842dd84f6316c2e38b790b52092cb1083a084a309ec6bb8c5b0b8e2de42d484ad1af6584c16e8e991cba585c12842dd89660b742568d7b0946584c13d85c71aee00d40408b790b5208ec1d095f52bce57541848253103e209c449888f1cde3c345ee853b1e663c8473484170ba211143e4860b09dd35ee13d85c71aee00d462d8b790b520e847898ea31262575444883091052094a256c27b0b8e35dc01a8c5b16f216a404e84ad1af6587c74c4d7b883209ec2e38d77006a02045bc85a904760e84afa95e72baa0c24129881f104e224c4478e6f1e1a2f747998f210ba211143de860909df13bc40e44ad813a106413d85c71aee00d40408c5b16f216a4125823b074257d41f7862d2c66094c40f88271042224c3ec888f11e639bc74c8f0d19ee2f74af385d1088a110cb1b87bd011217e42fd8f2102f6199c2618225026e1ea40fe952c84f7171c6bb80350966316c5bc85a905ba12b425784a104f63ad46b28ea31d5a182404e92d9103e209c411930f0fca34f64808d3c84f70b7425984a1095e12b42e38d77006a2de411d83a12bea0fec1fe83ff2bce57541848253103e209c98787e51b4259041838129004a008413d858d052e35ec6e18419013a1f2406480611b7d370e2e382dd096612b425784a12bce35dc01a8b79074257541848253103e4c3c1fd83fd1b420c1c01283ff004209ec2c682971af6590441387e51ce63da46828dc29b43171c6bb803516f20e84aea830904a6208c480881f261e579c16e84b3094212bc25683fb07fa0ffc2c786a50b2a1afc13d801f052e35ec6e38da11ce63da47bb8e778c1625126e3cf9d1ee63eac742809d0c2a35f26d0c5c71046240441387e5103e4c3c6bb803516f216a411d83a12bea1064304809d090a18ec40e80c90a8617447a54d7b9b2236046bd8d871ac218240538d7d8a461212682c1d52ba112ce6828c5b0b8e2de42d482dd07420ff41ff8da11f1a3a9caea8309049e209c3f2888f1da639dc69a807104f6163cb2084b326863c6a259c4b31afa371cae84e779a0a3e342e38b790b520e8462d8ea72baa0c24127881f11263b4c41088f3104e223c3ec93092bea3d0c2e88da104760b740308e6f0bf217ec22180891e361ea433384a72c7224947b14da19a0a3e3414e8e769aef0e8462d96292c4a0e82682c62d0f321e24b0286a305ba0e84ad48d052c1d350e1278d2da6ae18da62dc2dd1a5a316c25987990f12581425786a31a0b0ffc1fc8f9898b73dbcb0283a12b52583c62d8d2d1a86171c5bc85a905ba0e84afa84a125b2341440f8827104635dc79f8f4b261e1f944808da09a7b12140648543263134161d095a918b6350c2e38b790b524b647c38d3d1a093e1e2e38d4316f216a496c882111e6209c3ec85d100c217e43428f87011134f64118901104e1f9440f930f05ba34b42508d430b8e2de42d48d3d1a62368698c86091b413e1e0848f5787fe0fe416b4c5b9ede350c2e38b790b52) (ReplayFast.packedGroup 6 0x1b6c10e81a326b60bbc17685430a5e0f6c0ba88c71196216c43588132aca018ca584b379f7a16c49a1888d121222443fe8887109a1054a978d010ab62cdc7cd842308563acc12086ad1f5214046eb831d119204b436d821d03860bb40bf85450db905fe2a8855b0aba3354668817f2ae603cc405c8bd10152cde59b8fa89dff05dc11487a5284e159259bcfbd0b624d0c355888d12123bfc59b86dc9dff16c49a18887115e1aac27b812f2a5e13c44468eff166e234448485b10a8e562c36a56698732562ab33c609116622d444f888d090a0004217566580e64eaab31c7c7111959866328b692cbf15046314eff86463bfab2ec12f02ad59662808dd6acab165427d4e3f9c7e2242b26d395094a3e2ab24c0bb055959162ad855d0c5302dc314849eac831afc1825633a8fe128c7c5560383aa3ea2289c5150a26130c26093a681e703bc07987bcaa5f58ccb0196411f52156c5988add040e083ca9756338a1a58cab20cfa90ab6580c56e8207041e3bfc0f7875705523edab19cfa92c063ef42ad8add040e083c77f81ef0eaa037c59856318ab653b2b17c01f093d58ae2a08b2cac4317149d25603ac421e3c3c39602ac5304fcb13c385074d58863c787870eda3bfc7d48207041e375c0f681d70cba2b6a59ec017093d192e32586dc966f1d5477f4add95ba588459b8545167958862a085431681587e0b481ecac3314346eb533b8ab615749ca8497093251fc6c786030b1a007c7db93ab1eaa105c2d6933b2795530e07a94c2ac2f156c659853f1971583e3c787872c1b1bac3b55605a9da1442b01c50d0ed557e611195f5a8861592af9c043054a3882a46d3bd02ad4dc63d9937101ea19bca4655e7825e1aac9db55db8fc21f52a39c7b3045e51caa2ad4550815575632e883aab571ebca159443a8861a42acbc0c50fc21f12a2ad45510fd5286afc808c8283050427d52ef865635ea6f5cd8f0b4e35bc6f58d5500824d0c44887fd25de362c0eb815d06565282977c55b025204bc0968d851ace1b2427d4deb9bd6363c6b785a7040e083c28685011b1607bc6cd8d850eaa1aac9779343111a242436e832d062e356c6b3952d827e3322977c043294137ae6c78d6f0b4e084c3c382070f2a4bbc02180411ab635546f583391ad653be9bf838112714bbe1848d8f1ade169ca778d6b2686224444487fd105223cc12a92ef1ab61c346cd8345067635546b3812d02ba075c6c554ef861235bc2d38deb2bd6356a6f5c309067e0d041998d551b36359c02086ad025a4d0c4438891111a21343fe8deaa9db108c21545c38b86517aa64c2d1075552861538d5a9af335e42268d5ea8ff156c2ae943b8c3a125a977c5a70aba56ac6bc844d25de357a3b0c7a50ec14eb639c81b9079900162d88919124221344478005268535de2d68d76a6b71ad438f82ee95cb137c26c4add95ba2b9456f53238f6a4d6a988c1ff28fd35f604e8d7c9f570bbc97995cc9f4b15ec27b4f9d825e075429195d109ee22bc3ee4f8da65613dc45787f29f0f1e4c3514f7789ea002c2224897912e13c27b9c32f03a64caa7b7c72d0a693da619581d31ec74c8c12a4f4b8c3a126a7a1c62909393cfea5f92d89e4f02740624ee3883604dc04c87bc9da7027475d4ecb8ba201842214ebb8c12120a756c32f0b8e074c49087fb26553aa61b582789d4f1cbc3b44ea38ba65512739c5d10bf539be1b583029c7f1ff40ad4e138f161e0c374c6e90ed1383605a80b7079921be12a83eb10de208a700c03b006a3f226e3c291036a0f1a63bc13906260bbc63b82549927371c2b7824f103e4c244268c929b8f0bacaed8853104a09326d9d43b2685324e17582e90af600341444bdd815a0e846498bdd1b8e20dc18983191b65371e2da80431b523a4c1958255104e1fec7008dc697bb2f7441b4e0183ae3ab26f5c9091bc30bbc46483db0db9371e0ae812f09fe3aa26c0c5b51af7010c12a4d578f5a101c6a8c1150e212f765ee8da906623aea649c0ad074235c474c82511b72324c1aa942d1d89324e0968319007e0aa4799829b0b5e3b9c7348255075e207c42682e898f316cc356825505da31de426881e98bb0884a764bdd86360c646f04b7582721adc27b4b17abfe23b256ac00d05dd20de2da82de822b220c49740ad874237ec6ab8115015a58c213dcc93192e15045c140ad9bee37cc6f78309106e36741a18e290b621ab456a8deb04f602b471186031aa12c16484890295ab37cc1a18e290b620c246fb8ad5075e1ab4177884d12321b743aa8e18906f20dc6f7485785de215c40d4a9d909a21b245bc7ad0e2224bc441840a906f04b418488370ade371a41bcdf7061204b441b8deb075e01041778857116d20de13d8e230b5a20da45bc891085e3172031c23d013e018c00944b387f60ff41fc8c7318f20f845b941159bde09441aa8d570f22083408a856f0b5a16c47118e2904f637acb1784b3153a2c146ce85071c2604e46c08e190a720bb471f88551c0e22dc58ac52309ed2c16096804102b64eb41764a9d84f637ac128835507f60ff41fc839b153a31ca259c27b1bd612cc54ec3af1bed12ce1fd83fd18ed04566f784b31b3a58bc08a850d1c522a74356825106aa0ff41fc813905da215442688b7123213dc36e86db07360e240b48b750a86386208acd9d022a2b5609c8a9d8a02)) (q (ReplayFast.packedGroup 6 0x24242bd853f0daa1c1c38588e711da235c54f81f70ad11d0612987408c2f19ac25d862d0c2d2a7e45584c4900f201c47d491b8af615cc7bb474b89da10ec3de474188e23d92129c515113e004401e80650b4e4d0c44388af0af615cc04e86090c2a148c27884f700161d047e18e8b054238b41298d4f08e23e52129c88911e6224441487db007a169c9e782530bf2246c04587a9073258f23a0c57b113e1454008803d00ca169c9a18887115e148c27b813709e205ec094800b261e0274240888911e62234468890911221f9c2b980bb0e821d2c9e785a726862234468889110521f6c385870d166e12dc2728a9f0a8e1b4c1294a9f8aa2156cac58a9f01d608b42b4808b11ae33ac3e64b378ab632ecac58b2c8e97027405d855b0102011c3a5870d08e212dc65d94a316591d2e36a86db0e960c240b681bd01861524450c0eb28951d062bd889f0a2a004401e80650b4e4d0c44388af0a4613dc0948d3d111a242405d8207041e228402387410db60c2479847418e1a1d042388e109143227c28a8011007a01942d39343110e22bc44488f30ae617ec032870b0e1a1c1c2bd852309ee04a469e80bb0e8233bc59b8d148e83081c107874103de33223a0c339067e3a3a008c50100ca3c5c79e8f250b4a1aac3a08f711f360044304861519ea3cdc73682a11bfd004629184191afa228445188b51032004427b4f9b8aba174c2e88f8b9c8211347884f7188e23c7a67ac55119ea183403287070e1618443bf89110c1215cc01d86ab0b4a34ac59b88b111e61a3c2fc4b378c1a154430888ed117e237c291809d0ab6157427884f7001605ec09b851f123615a42898cd0923707440868b3701851d0679e85011e4a1aac03285a519ea15447c58dff04761d042b98f71260a246a3a0c5230d56169420c8d7d1142228c48488b510321b5427884f70b9a173c2e887410e9605eca544f8b8b4a148c355841919ea15447c584f109ee00440bd8f9b1afa2284451890910321b542e685cf0ba21d043a594a89f37182430a8f37054239b27c5c8af12323dc636a8f558eaa3baa798c1ef02d914a62948527274d38862ae8e5b089a3d820a0c55b0281200e09f83048a2b14542808f968a2b3cc444f80651f6238842858f2b0b4a4d0c44488f31eaa1c34385851508ae3e1228ac065113e3ec42d28dd71eda3cac9a1888911e617e46a088910fb6221c44980bb1e9e11dc0308ecb088a130428a82e501163dc408681930976200c31693469ee3157417285f902121a142734f5580ca375c2d285fa9e6311c47c24e21807a142c7954dd78aba174c2e88d059c9e11347a74617898a22ac30b489f80ca14346e98dc5013a34146ee889f0a0636f42d3803d268622443f38e20913f374c05d8207041e07ac6eb85bf0ab63734291889f1b561afc6db81d917221974377489f9a7a22e44598829113e35f430a8da71e620a846cf4f319b1e3a0e1898db69baf02741848dd71b3e00ec6c788270fca388606481d91b6d375e6eb88af067636ac69e84ff1b99375e04e87dd1b6e0764064803d1195363e2d4934a9a7b148c5ba4d05813a01942d186091a0a37342818dbd007a4d0c443889111164c3c3f38d3c9a0b182420c8d7d261e221c9e588cb8a1236f2322c6bf027e0cf4182458183b20322032c0652c323d543228f311a0a38842da85811b1e00f446593429a0b3e2c7de8dd70c8a3cc42c08d8f007a10540328fa909fe3e6c46593cb26863edc2b7963305423dc47ce8e82919716047de8fa91bae19147988d8f007a22443f38d0501923a0c04e88ca9f7b14340324f8b80ca58647aac5812c06363a759c8910fce0322682c5811b1e1914798803d1a093406ae8950f085d16060328fa909fe3e6c7c58b3d1ee2148c7c58b3d1ee2160422b8f54967b156c2ae84a52729160603284ff1f361914798850d1bae01047d48429110e22bc09784f70b0210544488b3d1d6610ec00986b30ade15eca978d010aa2029c0528e83118e0a8c7db48c79116240444688d1118e15242a3821d0e9e144a463c229118e144a759c06509fe3e6c3228f310a1a375c0208429110e22bc09784f70af63e2c987855b0aba32c423f84a51ee12cf62ad855d167a59347b84e53925223aa59ec6451e6201942868dd71f5213fc7cd812f0ab6148c2798cb32cce3edc2588f8a966f576c04448cbac8a3dc2463c7af0f4a18ca45dc06b0bba110a435c6ab0c964caa032c0651e6219162318f8a80cb019401e95f31b1d01964358065029613a4212851089574fec38a40659f7a21ac3558b370b624d0c446890911221f9c03284ab0db901964638dd71f7a21ac3558b370b624d0c44688d1110e22bc4158893082a54bc680878f0f0e15442ad855d06120e643698fa90a4614947b8964526763a0c465854f037a087403284f519ae04a43b38645167a05b2032c23f02ee1bdc27681930ffe22ec3e6851f013e01943de48cbaa5e562ca9787ab045234042a8855d09ea002c09981930ffe20143e6892d0e2a1bd437c84451eaa113472982b104d1231e7de886b0d562cdc2d89343111a242444887e70daa12ae7d4855b0aba148c2a187511ee23edca3f84ab0c3a127c6c78095019121ae59b8fbd0b624d0c4468909110e2134448952f1a0215442ad8f9b084610ac759965900c71ab43fe85b1082a0c74464812d0dba) (q (ReplayFast.packedGroup 6 0x372a48dc0430b524d0c308c61111211d162ad86ab0d5a3734a768daa8e8308fc2d1960683a31e3c3c382a70eda0a9c00881d1054a362c6ca87571add09ee7e18fb10eae3c2a0e8c1d10022014c3c78207041e156c15282991b160f346b181ef1ade09ec1d78d670aff04fc19c83050b12096a253c3950326511c20343458e822eb20e8c011054a35520bcc1390d6e215a008c0110afe0d14a3f84a702f251fc25384a300ca1d143f3889103a23c7a3a2c55b0aba187424f809528fe128c7c285811de90d161a280112c8a369c48d80651ba6182c30b85a30e8a37942848dbd007a4c7c3ab8db68e8b182c11f8ceb0ea236f427e8dcd08361d121a2c91b0afe00441a280652c8a37b470e8b9b0a1637fa5cdc60b0136168c20a803d19d638b42808e1727961efc443889111160eb445787e712021914064863b1be2150c5ba434592360d1400846d5aa124f3a1a2c50b00ca168cb228345173639fc73684150a0239ec9e5888d121233bc35586d499df59149d18e8a99a339c42268e308dab1d4436a4b9b8a1601942808b9b19a233b62868f3c99a301942858501173633b42d18cd10d4a14347d186b70f7e3afc1d6813f06720c12676c0650ba6174466fc50d1c41334620a860b047e33425cdc60b047e168c5cd841519d6375c7cb86ab19a350bc9e54b9b8c1608fc2d18f251f362e6c79543458a1601942d196450a0214341a28e6d1e4a3e6c7958f3d047e182c5cdc41b0ea21d16355934e868b168cb228479007a4d0c448888b0fce24041a28e7f1d161c34731833f0ab615744a28603093e025401280c9037a33221a2c03d19da0d14305809b007a168c2a8855b0aba4c7c5cd93430e9e1d1437988871122222c98487e71202573414395d119e218dc1f985430a8a03a43438cd1295653121a2cfb1068a337a676c03d0a0233ac7cb86ab173533ae20a8e7726724f2a66fc60b0b464c7c5cd873d0d4a4f125cdc60b047e168c20a9343110e222c40e89010bea18da54fc3af04f5246e0328ddd1236169c2d28a9f1e6d246e00896450afe389c6ee80bb123600f45cd8f36923701940088ddd0afe389c48d93431e6e02ecb228b9b9f5e3a1c3c78787040e083c2ad93a300aa3f0c3b38339079a3c1c0f78eb7166f0ebc3aa827a953f143c7e1491b9236377253ac6ab0db5246e2868fc3111223cc44385011f3e106cb228e87047e246c68185510d56207430786130bf617e43d4870729b1246e2ae85d30ba205ea456c02502d9227e02f8b10900f22443f38cf08cd755c4240457f802215fc335474199be1504672466bac8a092cb24457f807601942d4866b11224d0c2bf466b80760194308c5a92c2915fe2ad80110aba187424f809528fe129c01d80650b523cac2bf860d8fca209c96c457f807603240ec8eea8abf04fc0b645299d664d0a293c84d05d514661d78faa8a2b174c02f8264890316a496c41d18b4e4d0a0bdcf5b089a395a0bcc03d054e37fa09bc5d30ba2030e6f4844d1c0901a611787b308164dcca02401181760194103820f0aa2157444f80111ba6371467681eb1bca106404e85a5026e36f401e9343110e2244444882b261e1f6c3f388f30c2e01a4242857f0c1a18440bd8dc1089a117c6d18d0f00be030c3de93cf0116099c0bc87070e1a1c2c403819282f737946e98dbd0b4a00f49a18887261e027405d8207041e07ac03484850c2218342bf857b0902185c44984190986372c0e8817b088a01842388d0e82f7169401e9343110e10ec0bd87bc83a313a4288417b82f6169401e9343111a23444848ced0aa2156c6e68423085636ac09a81d10dee14520e8c51d118222f440988eb03a2157c2a440698c2e169401e9343111a24244438893083233b42a8855b0a46149c6e68423085636ac12086ad0a521c1c385881d0c1a11ec47688bf0cd6146428e8069088519ae2ae8ccd0a822e6a30bc55d0ba617446d1844d1b8114a635685158daa0a863aa8db684a72e5c2a08cc4826f118c6e540118a16145444f80bb00ca1e3c3c38501002210542d3803d026e094c7b38f790d564d0c4438483103a08ec11f8e091cea0a843b384bb1eea1d4453a44838aba174c2e88e45089a3d02129c03d00ca169c20a85010aa2157404e874119fa3e8c335894304a6221c4488889112620ac98787db0fce23cc24284830186149c30b8f49089a392c2e9805f1d460994ac685fb0bf21be433481750e1614a230bc5d100c2130430b84448e8300f46be889d268519ae2808d3b08e23df209bc501026e3d9c30486151f3e0a7473d46178bf6022c383870b2c1655ca129c03d0b4e4d0c44887e7115904de2bd8515113e004401e80650b4e02ec2a89343110e224444988af0fce094c67d8f790e8234cc30b84f7001a04cc09b891b0cd6030c26288ad82160312262c8ad0989030e01e81d1021a030a48dc55b0aba32c47658cea8c2f33ec01e85a72686222447988871056224c2b985510aba1c9429286171d963d042268e4500be3a8c132958d0bf60b942fc86f90cd205d4385810b021a4e9a30bc72519f600f42d39343110e22bc44988910afe105405d8551166e246c2768a9f01e6026c30b491b923632d4675cf4108ae12da54fc55d09da1d2c0098f4100be113472246178cd633ec05d85510c2e3314383870b153e23b259bc66b0e4a00f42d39343111a) (ReplayFast.packedGroup 6 0xd9406181d1006602342e284ff1ba63d3c28d818d1af20d0412d80170c220e9c1b585768c2322bc2ad855d04821adc69e881d1e82180c24f451b8906055c0eb857881871574061417b8aba05ea1b2c5f30a361d141b285011ba50d962f9851b002234cc2928dc5006a16a411d808d0836184471086ab101619ac3018cef06ca3d02405c51b0be60044699855d089a0aa43088e210d56106c2f9851b002234cc2928dc5006a16a411d808d1cae19ac3e1c6030c1233bc72246118836146c2f987450c22143c3a146118a4a371401a861112851d0e2ae8f8a8a37120c2928dc5006a16a42ae874304aa207c4138825109a22bc3fd888f12124ddcae0815d0f8635e40c2844d101615dc42e8dd310d6146c63c84ff1c4121ae4ff894309fa3c4228dd4190a35217635b82ed09ea55dc37f8e369017157422685251b8a58c41b58dd30b3a106c4a18f110a1238841b486dd09ee150c7a74483825e04b42418dd30d9215da3e1ce430a4a371401a85a904aa209c447934308a239023a1c32b0af1185e01a84808af3157468b452588be11c47a344838ab604a409784fb1ba50da62ad86ab0d5a374c215857686cb18543048e7105463d6a0c5c3412b5d04de03880ef823a024a046c5f30b96174c2e880ef011a3714b32818b03a21d1409b83650aee0c6c66f43658be6172c2e985d1011a3714b32818b0e8a0da46bc836519bd0da6b328e3c8317174c2e8808d1b8a03bc18485cb1c860da409b945f2b5e16247108329063a35e40c5857686d30c6419285771c7235e20c5ce43029f0dac18180211d5102362b585f303163e6c01b808d03a204dcace8da6811b17442e983691c42062c7cd803701de33e42e7856b0aea154418e9343110e224445787fd0fb615dcb188dd3029e04bc27a815709ee068c046414f8ba617441b48e2101de0c742bb96311ba6062c7cd80370ad64d0c44388af0aea053c27b81890ba2174c0c58f9b06d23884077832f029e120c67c81850aa2173c2ba80370ad64d0c44388af063a15dcb188dd309ea147c46088130a4a375a2bbc55d0f85120e01b856b2686221c2bb857900b61ef404f80a10906591473343698ba2174c0c58f9b006e33e42e7856b0aea15dc2bc85510aba143430b84ff2686375c6e98887025e22bc27a84f70a461494241964506d206240c2851f1182204c02d87bd013e33421b4c5d30ba213fc6e98dd70aea143430b812f03163e6c01b856b2686221c45784f70a4a13d444887db0ffa33e42e7855102ae0236046808b043e017402d880b0a3d0d9607785f3064e0ca4731418b8be60d9422885d10ba6062c2848e20831703bc2e8832f1dd903be2e885d30be603bc7cd846b1b8a062c1b2c50b0e89062e01985d10ba603bc7cd84fd1ba6174c2e880ef1f361144776818b1c4215ac6eb827983ae1d54435418b81de14247cd40ef9cea01042e885d303160e1c67c85cf0ad615d42bb85790b9615442ae83651c424d0c4438891115e1ff413c844d2756117c02c8dc506d238d4b1883371ba604bc27b84f5085a05743de81a302ee147c0c48c6b01de202a13cce75008215ac0c585d10ba60d947109343110e21341c385cf0aea172c721874327c237141b48ea10d7e0cdc181802104f10da60209343110e22bc426812d085a0bb40c2836910ba13fc45f8dd30a3e13d23a1c35306d63a8409682ec86cb39d40208eb3026e17442e9818b0b9e17342b585750b96504c38583651c86115c9ba436580824d0c44689090dba504c1c38cf90aa21574226874311d6216c77a8ea106ca0ccc1b58bc69deb01049a18887109a04b4176956508591d0e2ae844d0e863bb267cc55d19f211346794eb38ad657aa73ac56b0be6074416f81369cc7074409b4e3d9c8638e60388ea89b8700fc0ad4d179dda113471e47c39d42113471a418b8ba617446bc8d172c62062c6e287c30066374c0978dc29ba71574725844d1e911f0e3e18d958be62e6a3e1c5f30f8636543a247c38ba617446bc8e210e1a062c6e28033031a370c00587c30115062e2e985d11af215ac2ba8d950c2e374c0c58e210e1a11aca098f9a8317345c2e88d950c2e374c2e98d790ad614247cd94e72c62174422f8f491ba604bc67c85cf0ad615d42bb85790aa24d0c21688871122062c0c388af0ffa13dc27a815d0a3e068c460881301e631ac19d8255026d31ae2ae8c6b0a82375a6f5c5c50676517a6e9c04108d63e6a68bc5d30ba235e42e582130f2a0e046ca86171a2e390c6e9803327c234ba6e9c5d30ba235e46ca86171a2e390c10987950702172c9f08d950c2e17442e98d791a2e3a840968dc51b8706342e885d30ad615d46e1815b1f361fec2848921095a388268bc5d30ad61574226845f1c6a345c228812d031a10b47cd4dc58aba34bc2268d169b2b14346ca4da78ad64d0a6cac5f30296074409b85d30ba235e42b585751c421c342858f9b0086504a6bcc55d1d9a113471c4d338aba35e2681c05f2bf533f61548745002237ac2858d7499f71b740219410826f157409b4b9b8a1a1d1248dcdeb1ae9232e1b583008e8b00446aa8745055237723a2c0111aaa2e6c0e88d9f0476246c4658de50e8a019430b85a9083220644478dcb08c636f467ac043268533be2ad855d015e127a48dc6090c163714b228da6919707446cf80651236232a5cdcdc5167a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8e9ce89309e8f4fec2b44f41835a0f2a798ce530e291a2e34587151252243a42cc8591ce13ace11881e89d5b1ab409682ee9d3f05141814e7b83ae2d7273ac12d0d6539c649387108ee309143b84e63882a4ca20bcc41b02f1350e2d78d4298ef1adc63b4e5b84525092727c2292785392e2d6931e895b16942564e47813616022e3c32f0b8d31e618d8c789c8b16ac7564e43807e56e271ec6692c7138e6192958e9c6f088caba4e358f6252422b3c3d90acd38c61ff92ce9343088c4d048c1845a23020f0c54103c1380601d92d88a3700fc28d4dd78b4e508a6e9c3fb2645371601c8f729b4f00f49a14d958b5a4c626c2c3f72bfd35ee19f95c295cb19dc5724d67808638026b1c3db2b05357e110948294cb10549e54925847e2492470c23b11c122163d9888494b7052c0e844df89be53ca4e9ca651abe296c1e989d29abf0f541f089b894cb291c53283db137934ce2d389309a2f026c30582869a1308c4a81448b891603fc26a4cf98bbe17843ce4cf38a8a50d21b3c6f906cd337e14593ac898f1594a9984c699a306bc29c4cb1841208040f5407780ee0862635c23101f20862598c6c306092c561138192934315042b2499f933e26842cf49ff919e22ca4a1d10922fa0cc495f48c78cf2167a460c0e92a9650aa435c0eb0cce131a42ec7850f1a1d9a405c23326fd07860d181e08f87088c0ef41e1844607823a7c7ab2ac11af67bc96451d151ace35682ec8cd71eac11494e32ae51846198831d1be116762ad8541196515e629f8b3089070cec2414577825e2c52292c12f025a3aaa28cc55b0d7a13ea1b4c6bf0ddd070e01f8f6282ff070c284817f1bfe16a46ca803f25b2209c3fd803f09fe3c940978eeb065605740eb8f2a82ff14242f981d10296070c27f806301863c94097817f1a5600cc1b48ec9031a588c3eb87f902b60c84775436983a20d04215804f1aea052c103820f1dd607a40e98b47062a0e9c1b58e9c839b4ef40ae41c386d2070c0e680c30b4e105c2f9857904960744020812f0a324d0c44388910ffa1f9c2bb8deb0a4915de69285771a1115e61b481c3039a36542d38041025e4d0c44887fd1052146c6fc8d5b0aef0c84af44519806e030c2d38e9f2c450da62f985190a1a1d1402080c30b4e4d0c44888290fce1ff444381c3039a018c20b83690a4a092c13c8d7a8a4b04bc02085251ab637e413c95e88a4b213404682a70532149474b8f071cce1adc3a04525825e010429286b7062a0bbc0ae83af03a6358a292c0411ace4d7472f4519838607342d3878f041e17cc6b58011007204bc9a188910ffa14646fa85c51d86074c0ae8309062a096c74780190d7e0c1414c83cc8a3317cc0e68d6b002200e42d381c3025e3da476141c3839a169c27f80630be6361400880392686221c44893091052146476d85f30022169c27f81c31c2e4bbc77b41c38682070c15382991d563e7c77b95cf1cf514662f980110072030c2d39343112220a43ed87fd0072588c69d851b1c2e56bc6f583091dee3aac0e99366839b169c27f81cd1b2a01049a18891105214641528e170a370c9412a4519839a365402085a726862244414806309fe3b6c1528e1704aa0c2418c81c31d55120e02795ac885717141a0825a86cb20743018cee839b17cc0e6850d0e8a01042d39343112220a43fe812f00c60a941b28369866e070a1b2c27902ba0954146ce1d03ae37e213cc2791be20cac74b427986320c546fc41c38f1e083c35f836b06060c0401081c2826f011409b41cd854a030c2d385f30a1a1d14020934311221f6c41492d91bea384423896231a29018e2f980630e8a00446af81d11bd2140472585a90476030c20b808d039a396c355850b1c8209e49a18887103a1f0c67e8e56839b17cc5cd80639c9e030c1b28e410be609e42d3934311221f9c44388af261e018c725828d19e6156c2ae81cd06d2391424c9395012a4ccc6af43698aa2156c2ae852309e632ec27b8cb10af61acc2428b2d197e029411487ab0a25073606183651c8217cc13c85a72686222c48088910fce1ff444388af261e018c725828d19e615441b4842b1c8a148c27984f70af61acc242847f014a391c2588e57118e055c0e685130d121d3c319442b80c6392c1b285f31c8209e42d39343110e4c3c45788910fce0da459e8e4686d30a346af81d508560da4722442b8a463e946be4369ac8a5744718436588c6391a031c06309fa3902031c0c3082e17cc2d382792686223448488910ffa221c426855b084610ac71a824109d20a34679855109fe393c72d831d0d5a018a146c55b025e04b472594ed1c6909e6020804303a237a20e1c273057e0f320bfc24309d2084c1078795009201c40c58deb2b5e3bac1c08e9d02920c242ce82730d6e00b414682a5054e39b46ba85191e6d05ee0199622818705fc2d1817b06ca0a9c061417f8a4a37142f9836501860744019855d02fe070c71084fd1ba60da42268e4f04f215e21b4cf4f1dda09e61978278838714240bfc55d02fe113422b8e4682ff1d0c20a85251b8a250c44689091122221c2f9836501860744019851b1e9e38843fe884d0e861054241814b19f215442ad8511084613a421583690aee090418e80639192504c21686dd05da070c0e680630a8a05fa28dce430e8610542928dc5128622443fe88870be6) (ReplayFast.packedGroup 6 0x5a842a656c18c3a127a2f5c5eb0f395afe12282c8a96f52dc1c2532184561022421c6690d1e210c15e417f8cde549c0bf82bc9cab15641fb866f1caa0af20aac03f04aa4c840aa56bd8cce5992b5dc65d0edd5ae63128496ad6f17f42ff9384ad6b1bac3b756b388020b5aa01c14b280505fe455884882bf05fc032415982be000c0ac56ab8476017cafbd5f7049957e63d795f8a3ff04bc09691fe99530f545a54c83883e5aaa5c3cb8719060f6c65456b1969a30241ed8bea97130f545d64b7f96fe2e2266dc7af0f4a32ba5d2ccdb19ca150c5d256af9862150c5ab45c78b56171a722c0391c895a7e148969ea31f16d48c751b18c5a46c2b03c7ab2c0d4f1619d93c499571ea4655552d867254b21b3c39306cd528639894a09e831ccc7a04faf8bde3eba289c5590a2513162ac84c48e97105c3a548578482215a32bc4dd0cad5ab63758350ad57179c2cf56a9a672109a403c80726855a9e5a78bed07a62feab52c5df0d0559fe038967ead47151cb50c8cf11155a7e0da83ccad3b010402190a4a82316c402094110dbd5a6e15383508bd317a413a54458f5e5114347569983a6572aa27d44f2cdd5a5e1788674ad2b51245ac569382d6015ab48c78d0f0a1daa9afc5a900c24d7ab47caf117f60e3c5ef568d8b7a52aab45c231262207bab32d467289f513cb325471814e51c2b44c3af18ed08d611a8410ad075a0c1d451918b624642b43caf1182a0e6c5fd568586a25a0e1b5834ea31f16b42d3918ead0316a42d785b5252d59fe2f49382acfb17a41639382a7171aac9c5567b8d5a1b72b3cc6ab0db957d63d795f4a6bf00d49af8254a367018402f91b2acef01049c555df8136577ab3ac03f1fb559ce2728126a9a3182c04d94d1018946c62d693a0964f018402f91b095bf2b7c56c8b26822b1eb408a840aace3068c2a087c28c1b16a4306566f8f62102ab36c5b52b4159ae0968c78accb1ec434754498f5e5122a3ac22f192f1ecca3a4127840208440934adf95b2089c1108ade96ff325c1ea83e116fd325e64b83d3175152be1459554a67b54fc99e94aea86716fc1b44e9f879a3a7c1e44f478f563d1c3a753d1a8664f4208ac1150e2559660358266ac9b06143e6531d82ee4c74ab0563b8f1a1e14ac0563982d207c29a6c7a126992ca659494ae8dc71b8c1a74b8d87ae0f645c656078f5a581ab19c1152ac1588e195910eac33186432f51e9a1aa47a418c9146ac2b08bc2b4560b8cb2167a51cc90b0eb106663c68a390ca6066433940cb8dee032aab5c2f12ad60f2a58ec71d0e3e2c72065c22d01951126224807e9abb00546ae56078f4232b238bc03b0e2d51fe2a2947eac070bc46e34c85852202e2311c0b30c452e265c48c8507b632b2affc541194157ceaf98b9907aa2df2af9d38907a6323aaf5d2110626460aaf4d15b23e60c6c93555e18f1a1e14b06436382ea0d8aaedc82b1d45570635f830299571eac3d68caa81f303e403f55b98732524256cc22f044608a456c559d8f321e5c7b246238c460a5a643c31523d92e2e6578b8b07b6321a531d22921aa0c748f44a398dc64fba4ccc99925aa2f5c1cd8992933328e4531839913312e0e1e883dd07be2e0a593cb27043a2e22ac7c78d0f0a1db2ac1c54319754f1635f93c4815702ac0548218aaef005400b8106aaeb0bc49ee956b84120e02594cb292b35559629f8c62aa5f15040d19326aa3b1514a288e369e830be47a0550984920e12a81c58f0b2a1a0aa7dc39517ad2a7654e83eaa9e70e041bf8183270535461cd95570da63542a73c6d30e9d52463d082232921538e026816ca98b0bc41e554b1848a09241bf53fba7f61c4aa48c3e30a8a1b4ca488564a957177c30054a9806a4d7c30b48c78cfa231aa50c4f919a11dd639381a70a5d1c5e2d792d88e271c5c3ba8712a93f041c10c549191b62364494890b0e221ddc9e85419845205d4a0c48118e3a068c3ae881103bd520e0bb8fb6a8ff53ecacd53c39252242c36993c2a89704bc0e1543583423e2aa17d63b0e21078e0a981e2a84f1eac2b45425804a00840835419a84e158a0f1c3e303c5504e10e87a10a8a53ec3b053ff8f561b4c2a2953f07c655aa9f0d3ff0ac94f3e114822515754f2e3d58c32a7871d6c3bb8710a73b421c386908a9ca71c7472953898a8a0f84255537582961442345c7a90d154d9e17893dc86cf05d41b347c18fa61f027c0c7ab1f014d7637b851e9f0308a47c0534b8f5e15a29a3c17503254cee3cc87970f260e141df8218a6671be41c98714a66310d437685c8a65300d4a505323aa3a064a98ed31d032d49163ab875324894c7e39f88e6a60b00d430b806126bd31d663a881ea5db1eac97652f7abc2208a976c22d0ad24bb408752ef87c224da462c8c510f5183601d860d19e14b3e01d860d018d3ef699884848dd300fc96c41998f1a1e143744195833207d40ca41e38a8a54fc9c481e28acf1e942b34fb7844e527a065c7ab01953ebe03e93829f53017c1724fa58da655827cec2290df205d43d5856911b6200442d892906ce064c18e87109f371e8436987109f171be40ba93a69efb01c403783849ef31eac11485689eef4ce42174f75a5ee099244cc83311324d927b9c0331fd53dc6a8784269ed304fc1814f65827605b2255d40526e62212065c4ab0ad1031e0658001018d)) (q (ReplayFast.packedGroup 6 0x1cbc41d4b6580be245e2d382e490bf217c48b4b3d835e4dec4cec2a903dd266e33487af28865b1a478c58d0b2a0c14a794861979a0e6460a483d866a0eaa3a6c99d133600b2358c195044e53e2309c1392d9d183e2d4824e8a77187424e4527848e090c15644ef896e5b0425e44b38b6a16a491744058b5a169c2d892cc8807169c8c840c180760954ae480c087df16dc32f83a58b1a161c300439d8b22162c300435b848e5afa1acc2f306f90a0ea6f81e884bf3b9c1d28309080637ec12883fb07fe097c7349611053a0a6c7898f331ae218242d793eb0a7600eca3c88270e7a1d4c3f28f391a8203246dc81bd07b60d0c19e84b311e23b1212fc3a50612100c6fd8251047a0fec1fe825f075e3a64af283a11e4214ec01d841b05063ce43228db9025e0934b55881f1a4e1ef4035845f1e190a0e201825f075e3a641d08dfb00760ff41fd95e51e420e9418482510b662354355881f104e209441587fb121221846e28db9066a3b1414183590e1a3cb423a845d1a4e3c342ee954486b313bc1ce4283880637ec12f83af1d320e841fe83fb2bca3c8401d88d5104e1fec6e28db9074a0c2419a8ec504a22094484881f26121aac2d9841b0a7608f43588283103a0984143428387fe0fe41408bb684bf0e942018dfb07f60ff42938e992bca0e84790803b04be0cd45bc883d1b723ce441387fb1b89097e1fe83fb0a4e3a64af28f210836100c6fd83a1007614ec1d2830904a208f467b83ef1d8a093440f8827104a4c243f2887105060a2415982b10c26183c12f835b06b21f247718129060e1afc79c8b3d039e07f447684050e9a0f9a59ec3eb01820f943a6822b274d183e1fd83fd17b5149e1d28309080637ec12885270c1e3b141aa824f0ada324a307c527074a100c6fd83ff07f2183c47e883d007600d46b88bdd1a4e0aa408e83431e660b5c79c860b0d0a526241ec3a50612100c1268dfa8c1f0e9418484031bf6213441e856d0af6095400182ee8a4f0e9418484031bf6094440f884d0a4e183c762452786aa149c00182e88c1f207c307883d909a4c241d283090806312c1448bdd001a0d0c59e82ee8c1f207c42683a5061209442bd860f0c26182c175835f07f20fec5f58f3319ee0fbc41e8bf50d363c6a41ec7b129b11ac61ea83910dad100e62d8e991b1633dc12883fb07de0ff41fc8b651d8a0d541528d71054e0a6470e8ee71e6639a4639830b2b9e100c20282b3056220f442982e905d604d409886b50d624e9a5b2cc5b1d3235ec6dc812d16ca0c241a08f390d5a316c74c82a705320a9470e8f331cd23eac6b84b659af636e462d8e9907f6081410682a51c3a3b9c0f48d71062a074c5b24d8b9b16316c74c8e1d85323b647734c5b87420a9c7998c5b1dcd362e1fd83ff1769350601c81d3019134162d78d2d0e2d316e1fd83fd2bca36fc62d8f211e7239146dc4cff87f60ff419a82fe967b1ab479c48f186aa3a62385c60b0c751546213940f09590bb62e983550bf623c4415884d04ce002c17644c3aa1e10a2052cf85014a11c46a040a59f0a118c795846f00ca169cb808e1d03a201049a188871f2e105468280a51eda591459e8e7f1b16130611f809b0f7902966828f8508c63cac23780650b4e5c0470e81d100824d0c443882b1f2e023420a8cff0aa213040af823d2b1a09943de82e5030a0624074809d014a536a260c8910ffa118c79597011c3a11bc0e88a5b1f62130446496fc89833ec423797011c3a0744682846314b6130418e96fc89833ec49e1888d1212221c42688932e02387423781d11f2e019404684631e56169c52d8cff0aa210b436d86dd043a1c2c28884572c623d3c75784430982130c9ad82ed286a0bbab80d66d1e56118c7c256ffaa2224c2682c55d00be018468256fd9d5e58c428855b78b6656dcb3c4f97825e04b47cb53c38d5a1aac7cbceaf2c623e5a49bc7a7072e24dc43e93c310f53dd6254805101c115aeb7e856d0ad63dd414356fda5b231d440f857326120a1aa5fc5a90c2e52fc7394c7598ea4b62b7dcafb16b2054c5ea56f9846607b2b7bc545044654a29b9d6c726e659bab7ac0e929b506de11880d503dd06ce0db81b2ade716fc32f56f1890e12d2b77c1b90e720f2ab76c38726fd5b8e21085bf2dc506ce0d9802ca9371cb429e531b8372526a39ad33326360d9a398c7310e6a167ab75c5b30eaa0cb4b3c56e98b62369a07dc0fb09b15b9e1668faeadcb186c30e8534adc718742cf4d59854e0aa46ac56e180762352b6fc32909595b5623f96d52db5398e72c88931cc55b766c185011aa527fe2aa85570d565b6c4ff84f0adb715542a987510a8d11fe2ac85550c1211fa72cc5590aae3962b6cc2a71f8115260ea8548adaf15542ab812f09e55b5698788ccada7224cada56d180c211026ccc2a51b31069698480a3051206943de56cf8d6e0bb2b66c6090909594e44d88290c2d53d62e9805f110e594c41595448a3f4d2ca7a851ea9331d4c2d5863482ff03d40bf4f43a8be1614a43452786aa0934649881f0af6149a362c64329311b0605b8f428d771b14360879c8d731aec35c879cac6708ac3d696330815510607a9440ad970f84b38560b8c8e582ab64c6670d1d4d760bb935ca88f511cb3756c78f5e55e23bdc7a92af2236c46e892912221c3c3bd8690ad8b0e6c9e356c3a65e) (q (ReplayFast.packedGroup 6 0x43c4fa8ad9280a236c46c88e31252242c44181c113a22a241f09708838307044c3874d07361c420e0c3e125de5c241cd89a2821f26cc21184210a6a1b34087870f0f4a070416893e50f7e25b44ee80e907ee4c9a3dfc309083a061c0c2900720360d043acc8371fe51c3e3d289a3130e26444d0822303a60b4446e94bb12c113de3d286cd0e3213dca9289d50baa1c3c4d189871322268411183e103a623744fa92eb05a252e44b0470f8d9a1c642ea89b307c227d450e87a50d9a08a42b288d912161d643df870f07ee27723dfc6f714011c3e114856511b624a446b855311ce1c3c34382d314291d3637b89c489ef1e3438c87a50aa6107c210819b0416136c3a68545130e27444da89c5138608a41fb81770dee13da3a6c7190d9a17543a689f5280a0f8446d898713a22714494839b0e9d1d3616882d3143a263c4b689b313ba08a49a6874d07b627b23a6c95308261fb450a44f78cde2c5a087c41d0842108c2ea87190e3a1c6c29a8a891392268ca09814d24a6497c936966709ed008e0bc814b0f7e008a014c1ad2df1008e0a5802b004600a400e81f101be1d343d282290aca238c441814b03e2037c0878a732df25b144fa410f8f4a08a42b288dd25d6235c0a581f101be02ec7e68553033606b4525897707e628ac08745d98336316a087d64d021d05e60bc81690bb243ac3dfd4150f7e29b606f81f094a758f453e4a39947223622ecca53061207c4a0a84210846037c3df9111220a1764866829f0d6e5c1485d4a5383e2505418493c501be17643dfc53f14d9176620e971721ed05e628681788bab5bdca948229130d05e63d2841f0842108c0bc90e521c636c487490eb0a8a525c4c395250a6a08a40cd820b0e321e3426d89c50a26270a0bcc7a50d9a154c184841d083e108421196ed13aa444487b910521fe1efc1d685d5130e2724114871d0aca235c46c890b02f21d622eac41f21fe1084882841d21ee108c88887a50d9a154c111856511ae236448581790eb21c7450241799b9e0c243a386090b5a20dc854833b219a09040bc85d50bb2239a3dfc41d13aa43dc3d286cd0052165cb8c89951376294c11481a307c2268454988d9052e4e1c48590bb03ba1efcb88571993aa107487b80290b2e0f54549829721760ebc86693c52e2f20dc85456ed8f4a1084211931b2a4a14d40ff87812dda0f6c1ea898713a227144fa817704521bdc9bf8387285d5bb63d28a59132a26ec52786f702ee08a41f0942f2dda27d2b8ac2d113e95c4e35b9704ae231d6438f871d14a55c3e1f883f7152628c2b86c27d055929e653c9427146128ae07580e914555c2e1968836ae131c743d3875c988f027401d85b50c2a4d0c6238886aa9f553c6b15707841e1e726d9c0430b6a36cc69e570582724bce1d782ef25e623a2b81d663084d5c060d683c6aae30c7c41b4b83847616bc304957104a92dee5bd8b82adfb4cb429a56cf806a16bc69692d89a4f0bc41bf837d0f16349ab66d6d3110d299e2da92d8945728aca138a66ad7f16b431b933912615a067b1808aa937526c54356598a463932b25c5dd2cb158d61fa83f7144d526e21084232935574e074954b845a0442545c22d2a9615924ead49715162752ae4c399143956f67628eaeaad308b4a22556382ee2a02a88c8ed0dee25eaa87c1ff26fd53e61169448a9e308cc20854d9a5be0b22549c2cb13e92a2e549854115153dbe21084231edd527e3339448a92f525c2a18545150d525e4e6853f139151e60b48510a8d30bc41a4546387b6566aa21c22d022650d697588dd2d8d509e340841f0842041426d5421841208040f6541f81be12eaa0ac1af2a494f0e9ee872f067a1daa968c10525a14ed6b209337028a1f2a9d2c1a104461eac4d088db11ae23644948863270e4dbc0ef830f063a55829bdc229269a55a41b352fba5f630425bdc3e116f52e0e5bd8b832ba54d6e9209183063e49aa97ed2fd065a3aba97ed2fd215e0c5c84d52fd862a0cbc8a24b2987b62ca297dcb4f2712305a966c2f1075532160da8c84a323088c2a093e0a31f0f54acd5171816a127a8a0c5330a21186630c861b0f3942ae0ba83932ac53ec69c48aa09f5702aca4f4c9b87322f2a5c5c65b0c92167a5c4c34307552e065c58b8917020f8464d4b8987a62e227cbc5872c6905860b0834e9f1b5a048c791710b4645ba595cc3307322f5258dcb2b07b22c6a07ec3ff01fa02d410c4ea78f6e3a9a7c2ca65007a54427b6c1d3018d3d3e855831522813ce601e8f338b4e174ca0a4ad5875e2b5414446ff808250820e6c12d039914ae23c86ff292e147421b852b09b619844734b8d83462e32796c22d284d3cae356831105d93c86a0f81588dab1b546994dd99bb2573278dc4e101f5225e44b95b49e2716f49d24f0d85320b22773c3cb2c213b663fd81589d8b0c6c196833121853abe7578319065647ea757d0f10626434a74cd2fd2d9939fe0ba964b06cd39a61e994689c8b18ec97d88e8971b088c2a093b529e214ba5bdd5bd17062e345bd4e2f81be07ba2c0c09d0b0138761d787be9bf7162432f4dc5a5ca589a6dcc6ab025e38ba6c5c5b51b4d35ee2b78f8c9ae30fd40ba88128da31b4431887589a4f08241e54cf78f4e068c2a18c5c992703aca314c738e020e0c1c282f50755316e2b294f10a61312e22b84da96f3) (ReplayFast.packedGroup 6 0x165c20e8591083e267c0508023030e0e7423b4187950608a43d58f7911ba4bac4888a6b083a108427284dd12f629dc07581112d9202eca52402388e200740118a6b083a108432e84b4814300740118187014229aa0c3c4e314d505461eb8541274900764c78023003a3dbc502401d941a008c00e86eb02ee1074211822902a21abc0e08387073608d44fa4151803a061c01182290f561bac0bb8557083e10840ca814b1ef219acac388db11ae05441c3839b100222f446181a30a824c1c54989f503224d743db841103fe080c3b593c30e321e3448f84db03ba54bc289810b12f107761f983f714510656375841d084614420a8c8db10b6235c4b28151032a1f3407580e91386509c4da41958336069c4dd93dd26ce0b641b389b682a30fc41fb8a931369007600e8a3d02a207720c3c01d004606544c981870046065451e81dd82ee107421187ab04523d1cac386cd26e9065620e84230dd651e20c3c38729e22662071c50d03e100ae15481f0803b263c0bb83990dee00744fa87ad044e00ac07194f682fb1ed4a6540e3873220044948193065e1c42015c2270f5a0e6420e8423080e129c43e814b125205e4388401d8612008c2cd802b003a08cc07181ed284207c40d6830529e21004549817d0552534a071c023003a0c2428680e282fb501cb1340e38b3600ac3db876b0e5e0c143c5876f29e2100454982a9280e3712050c41d0842194425a401d804600740a989b2803b0b440718309003a00ac0b681770732155c20e84230326201449680a10e9e05e6366851081430b4407189cd2e1e25fc05093230336068ca4d40e3843a08944b24023944a10f427a8023135626940bc8f9b125a237c3d09491130e50544d1853f0ac1008e011843d09ea166c2c586ef083a107c2118a1d0f421b4c071822902fa5054288814b14a658f429f8565254e4a5446d88011252065438996cd1a6505f6015841d003a108c0be40e38046166c2c586ef0056107400e842302fa10f4209818713ea28743d084f507ee505428f866903ba07e40718a871ca63e6a28fc2d31519077621e8a1d0da61e8401184f50b36162c377841d084614440a580e32ac650ba0c3c187004610f427a859b0b161bbc1ef81dd0a3e27420eed55710fa24a43d386d32ac207720c3c41d0b36162c01186ef08460074015818689eb28741cc898e882710f420992d5152626441cc8a34882710f42cd858b00461bbc27a89ab146a104c549451fa82a2a24548853f095513d621e859b0b16008c37787a10da613d41ef851f0dee55846a8892f110622144d2451f8b36162c2cb8591133e07761ef87a1083a10846a881dd044e1d3449b862d283e29aa27ac6d30f4210742118a93132228c4517822926ea58f221ec02313c5104eaab888111be07744e894151522541454441dd8056107400e8423030f06f40bec16d0a2105e62cd858b0b2e164437b899e82a357244f1414d85e20d1a011c0231419039e3dc880a81c71bdc54040a181d603a453c402382fa28940bc80230142038c4fa80e71409043e1ed940081cf15143d282230aca23649c3841d0842108c98d85112a4a14d40a5819b03fe1e040ef83db149e4dfc1c38efe81c715143d282230aca23649c3841d0842108c9c4839b15124c6c52c94030a2102862a287a50446159447188830142357c4fa40a188022a4c0ee814b02a205342a2871d0f4a088c2b288d71186068c297936911b622f42a98413087a147c0c39635021e038c0fd80a101d203ac0738957144e28b4009937b0a5622e472841878a8a1e94111856511ae218c1cf834b05b20bc46b189ec821f088c2a287a50aca238c2a98d7102a2053446d8929082658d44ac932702ee05cc0c38185021e13d445c92ed013a004a28fc2d112d910f62008a93146a0fdc21e80e905a2261221ed32702ee2a120eec5450f4a088c2b288d9270e104cb659671152627d41ed81dd12be28d452c82d1130a1fb41698a9683bb1e942a281a30446159446c93872d962a4cb38871d13ea10f40ee80bf11ae230c9b4809d07b614bc48588db117a200420982d30a3e05dc9ae84eb09da0644041810b264e0fdc3be8957146656aca2287c90da2174430488188a3f104c4ae8a4f15061fb4517443d887a0b441698982887b1e942b288df0aa60b444b783f70cd254420beca2502f215143d282230aca23649c388d71186008c18489ab0a3e268c38e81a326d210f4297896102fa5b2cb8a417d935605f41f0971482fb1e94111951d007202740be451f883a1084211931b132a14441ed81a10296077a21ec5450f4a088c2b288d9270e235c46183090e3a068c9b4852f0e1e02fc05e817d2d9659c454989f5132210f41ed8994887b253c20987ed05a626a20bec94f0a8a1e94111856511b2242c0de8413025e074c0ad85d50ebe4cd43f987f70d9e1824457881d0f7a240427a86f502fa10f428f93488e1f15143d282230aca23649c381a30a4206f4a2981dd07c22a4c38789f48d5f200446d8f7889ef3b2c9ae41c1a6ea064a0bcc023136610742119478821f1abc36787108047289436687a50046043c54981790382261c3a6839b0e2224b446f96148383108421183e1271215142ea839b0e321c7429a89a282f3108421189d107c215142ea87190e3a14d4544410f82f2008c3d286cd0842108c27b853513aa)))) (q (q (ReplayFast.packedGroup 6 0x1ca744027849209140fb919905b619441db83b506b60a0450482210aa60fdc0788027057a21240ed81fd01da05d4169899683b7212442381fd06c21dfa013c3cf06b603a4013865d14ba0b444ba4027848a0d6c32880f5048644741e7873d004e091c15691ab0b5e18ec47e8907261e20a4a388d8104aa469c8d280351eea04747fa40f1849209140fb919905c20b8c32883b7076a0d6c13f82811412154c1fb87b328c20984440887901d203c440788e70dfa0d748d58245048644742d78a09044219441e7873d04724d3c4a881db12b50d761228243223a0f3c11c865d0552414c01d895b2b2d0986a309391057907de328835b050228241108553079e1cf41fb8249048608e415982b104c20d7489a875f13e21ecca3088790efa07dc0d083b90cba254447391f90df616bc9a7477da8c221e4431835b04c20f3c1dd87230efa19744fc477d8492090c89a83cf0e7a08e48fc85af12aa4d3a3afc35b04420f3c1fb87b705a626bc50881a10f4e05d44c5435d86b60ac4159855307ee0ed41ae87b301da0ad616989f0844308bc1168223137a0b444b140ed8f561ebc54a401b80361f0c52f89cb14de092453f85570442091c1e7867514aa06841ad82430cba0ab406c897d01d203b444093210f5a2a3a076c3cf06b60fdc12482450fed006e3e18249048e0f3c33a82430036066c07681f70cba0ab405d80d928c222043f782b51372258c0d394eb138e51ec4e042b58336092412383cf0cea06840d1897114a253aca3d8a4c83ef092412383cf0cea29240d089be81db291c0d089bc80371f0c1ad875f01d2006c4b982d50efa297200dc24506b619443af82b101d21f0c1218027048e006c076896305aa1df443d862d2352361c15640ed86b619443af94611102203c43c87b3056203b407880e903ee154c0ed82450ca20d6c158824923320ad412383cf0cea0fdc5248a69076e239c37b8a7083b70914121911d049246641e7873d0472091c32e82ad235602ec06c860b0b5e076c4a6863b025a00fc48087c490f708bc43d835a8ebf1f0c3af494f879e0d6c15782490b26534c3b794f311731bac1d5487b939e19a4b32475f879e21ec16a875f13f121ee4f88ad90aa60f3c1ad83f7055e092412282d728c2194c44087f783fa05bca6983848f87092412383cf0cea0d6c1fb82d105a627a44d78a09142227f44c5896903421ebc0748e4e8e9f0f3c12482430e9d1efe2a0891e8f4f1ebc2a987cd03fa2434434868f077618b438c876c8ca319441698651079e0d6c4d78a0914220b4433487af12d24ee4424938f11be24344d0868f140618b4396883a8ca327c43b0865107a626ba328c761141208bca308881101e19444fc877d8ebe0f3a328c247048644a412491b7079e1cf43428653055a473405d85af0c72241c41489af049e068432847618492091c1e7867513d11d7e32e894e8e9f1bac1a4461f8dee05dc9d345978aae155453d452787761d3c1de441f806a5aaa1e7c3cf083e149c51083d513d1107e20f85278efa27c220fca210efa107c30f887b1216165c1ad82af135e28243fb89f90462149c16b461fa8c228222cbc7a7083e0f3c1ad8243048e165c3af862d055a02ec9fe8a551396035430f45978e3e4ff452a441f879e1df40de89d31442107c0d08a4727da295220fc77d079e06f44e98a210b2e220449d8d5f14be107c3d282230a8a514220fc243048e291c52f871f0f4a38dc3df841e8b2f237c3be83cf037a274c51085972a7e297a2cbc80f0492090c1238d5f10f6242c45c8a550a8a38dc3e180bb02960ab431687610d9a0d3c51b8ec50b2e44d245cc8b90a8a282230fc61f12f9253e1ad82af0486091c7cc82ac9173357c43d890b0f4e06841218247231e1efc62e43cf9442092412383c7035a1df445c83ce926f1adcb0e8c76917327c41f089ae879f1df41248247078e06b41e48719079e090c4f88a03135e08842a18cf70f7e52b23bec2d10ef9201606f87c1846653723bec2d314120d6c121824712d22844510822d0cd21df44f487c1135e08cc3fb88c10f7e51123fbc53f140627e40d78e2e8f831c7c121824707b615140d08cf328ba1efe31696488efb25541ad82490472091cb8087ed2a7e26ba3a7c2810bb51d3621884ba86b727641ad82cd12d10d6e1ad89d9059627c21afcf7911b624a43a78177063a56221adca09045a325c1ad89d907a60f5451089af13f20914123963b01be53621adc9d906b627a21aec3b706ba0d7c9d3470f845659ba1adc249048e0f1c1e4820b0f1a0d6a368c21105911abe11596bc8cf706bc27746518632076a293c0df0caa149a2eac88111be55e22cdd27722be0c6c8fa459782960c7412482431d5e45921e7c1b9079d164612482470ce9162e33d82c88ac3088c9a6452f8f161e0ca8783ca8a571be40ba880110b624a40c983670e22052cab742eb84ce15d4175451f815e524a289c5d30b5217ea276c04109d913d6020812f09db52349a144a78ea610f63058423806e392a210d07124ca075487343cf8492091c39c83ce883f15143af441d8f625152209c5b70cbd101e113944716290fc62d89342873b08b43f8423584024dfa0fcc3e127f9077601b968083831e2c3b541958f82022a0c8c2272cdd061e2fb934e81434c347394023887213b49db401d943a283400e859b0b16) (q (ReplayFast.packedGroup 6 0xfc4bc87c788621f1a4e4c55b1d6e53b47cf47c78a2258c430882df04aa3cf479b8e9d104a1d4435687c692f326041548978938f2604032864d137e271c3a295a10a163baa4e3c74519fa26be4d7850b138d271619689c4938f271cad08f3c938f0cb416f8f37138b093c4128823121224044e0c6dd0af64d424dfc98100ca25e44de89bf0e8a19340468e2d1382270c6ff841505360aa46f693db1c4d270e35286ab0282385a4e0c7551bf126fe6ff8e2d029614446eb9631112237c43fe828d119126f612984af1c2125e64bc89bb8862094a4bcc0650c9a26d44dc8f3d1aea00440ea814b066214440e1963112f126e64da8065136f1934ad049b59c5a37fc6ad8011029624ac28889b3ac6237c24cfc7870f1e1d9c4cf8fc2934f009427d49a584a61e3c3c389a69303094c3c782130f0e1e544c089a506820e8c1c289a7ab024f124d2c7950426269c52d89a50ab653b419980550a2126be3aa827a935734746998e9c935317749a749a78f2a084c4c58333134b0e144c083a8933f1e3c10783cb0ab63c1c75b8b371d0d1af63c7820f0796156c75f8f0b04f62a7c35e499da65e010471f498184a626044cac2a5086211bc15384bc931716f4129855b0aba015412d8017009e11bc277498184a61e3c10987950ab6296c4c0839f070a0154a7695d5278a14424c0ca5b0f1e083c1d389592df20d0419982530862074415382a50532260479e8ebf1e163f0c6cd8e8b0082075cae5498193023bac6b7892b1d2d26063aa8e7a92ff01940af8579a9ea34ca297c05d0329094e129855b1822267c2bc878f0f0e1db4103820f1339094e60885790f1e1e1c3b586cd1316081c10789810a1a07b4297897f131e094a4c0c55b1966269463145799822081c107855b130a585c0f6814b0af208a40bb89810326200446d934b197a0b4c1b089949303156c60889850af2262c4c08787070e0e5440589949317081c107960f2c3e262a4d2c6cd131e32fa4d1d5ff1709267eb158ada933305a4b7c499780be030a4cacca10a7e329a4c9cc170a7e303a4c8c1772b1115e62bc8b2c931f08a41cc8f469317156c4c3c985198e32ec2a18b92930b260c5cc853f1721260e2a08545198126062ad896192c231a24bfc55b2cc125f67d183311c2d18463088de51b3e0c6c6d546118c223afc18c8e2c92f7075c77b4979825a3a724bbcc310da630ba326c5a50b5238b22ced6311d3914be2ce8b8e846b0e7c297956b07021e0411a46418c8219342cf4975808a53f24b9c041085125c635685ab0ea6182c36e89192612213456a40a1814256d24b7c329031a36e24b6c5b519f525a62d887512cc610ba4b2d3ad060d258e2dc836892c35594632495f96da150c637495d8fba57424adc0e912992046726930f25fd085e0ba8177102101ee109821700fd01de03d8076837306e439c94c492b31edcb06495784ba4f7c2f2815e92ab459418e913492a7040c0164657aa3e195a4a8c7f70526384c2cf494f8346088c62d494d845a50c231fc00706d21afc3a787b50c7e1db2463c2cf2c2122662d78891111620a44808d810e160c2439e8f9690f7596c22145938b2617942f1807f0059215e11d95f690232264b2545eb8c4e167a2f3c5e70bd5007600e8b8a8fef0074b054731803a1cc20d9c01d03650a0e00e82828fe30074a6f47c3803a52723d6c01d2d6d1b1600e86c4833300740cc47a7803a231a3bec01d1a111dc600e95668cff007433f4657803a195a3b0c01d277d034e00e80d28c7f007431f4673803a19ca3afc01d0ee11d3e00e9384827b007409e46fd803a4ba2016c01d0059167e00e859e8cdb1d4431c46518af6251230fd4952a7d165e2a295aa810f16b40434449825a1ab442b4403807a10a21e7c20d2e0d09861118260877310045bd43b1845e4dca1cec04314cd0d863d9961486bb16d4201435b8b52146a1acc0af1ee906060c0835885c71ecc66d42e1827e33fa16dc01d055e0d6ca0442b587ea3e2a13fc22327c109863d2947e8473150c40842218076577a0f1c21d03c507de081844881e30e647ce401b8b5a18ca003c007003603541218247055a18b416a82d106b628444f8866901e2513c113898a81e3001c1248245070e24e4972837c80370f3c1ad83f70486091c00d876112d203a4078822b03ee15540d38653055a02eca6d898b02ee27f20fbc3cf00361ed4a638a0281e327c4169801b8ec228444b48007079e006c11987b7167a28643d4835b01d219a41fb85971316089450189fd034e1c9c30f40ed8f5e0e72013cf79072614ac46d401b86b60abc16b4007941203b41108553004e0b4400d80f1000e19441248247079e19d41ad83f714ae26041d883af01d22a5473f89a683b707643f84027804e27c200dc0070492091c1e78675056a006c4d740f1879e009c07881db05a6194c4a78a4081e3009c0038249048e0f3c33a8a551396290c52f83d701e228ea0edc027000e092412383cf0cea26bc0768a57148a29841eb8a3f01e30e7c3a740ed804e27c400386510492091c1e7867505a225a43d7835b07ee03a44f489fd13160ec47274027935e091c1e78007049219d400dc3d313d1001e00d89e50492091c1e7867513d219441e7873d06b609241218239048a0a040fb9199223a0b8c16d80270cd219b45088653235616bc31d934f120e) (ReplayFast.packedGroup 6 0x1776096807b1d920ca40a0943f1c82177403583550d66213c41682668a4b36f413d803f1bfe0d2ca2641cd839a14946de803f007237fc2ccc2a51ae9149601e8041008635541528d9e84f709ec02080371a1d09ee6de80331a5507360e6846f1e3d07360e6827a88a711bc708427b80f609ec22985251b5e0c7c6db4525864a0cac76144539bea367c1908df884f713fc41b845284f3370c0ac812f12f5083e70b8f5d1b3d0736107842911221ff40e6833b08de22443fe82791b9613fc292815b02ba06340eb84751a4909e603d8ed6839b1e1c103807b26fe13fc0e68389134a36bc2cc8ec2841f01ec3c3820706124dfc0e68389134a36bc76183151d1d07362dc807b04261e541c083830bca18fc9fc416d8f1e1e1c2ad81bd03aa2b743b682ab1add050622e807b1d9a3c440a0850d09fe37047a48041025e05b40e688910ffa056c1908eec839b11744b98dc082db11740c6816c82831174788807b1d9a3d842d881410a223704b18932f06523a84443888d025a1ab44268909133a39d41c986da828316c422e85011e9205040e69343111a2424b3c87551dd9073622e803702db11d4697414180f63b341918eec8187011c0b6407b80f6050410781cd01860c241d3836b04f1030e0a0820f04f613fc061845284f7073403d825d0282057c2dc93f908de13fc3c7879b0f0e255c1298431048a00fc13d83090dca0cdc320859f0a4a12d430196450c2210a420f81d71e0e226473346119e4a3a747758f371cda16bc1d7893684f701ec12e814102be11bc12984311e3e050427f81cd00f60e9c1b5852506a600fc1078429110e224442687fd04f205740eb8ef70c263a5a0e6c141041e01ec0618d9f039a0c241d3836b1d0636aa107c07b04ba057c1a0898a839b030c1298431106e36f20a0c0c30c22094c218855d00f61134abd81cd08ee179448d84b5097a05046779383059e0e920e6c0c304a655ec274820f08b211bc3a280652c6210c41a781cd074e0d4c41b803f1e7a59ac74e420f818611bc3a2825300f655ecb1884310f1e1e1c103820f0ed607b415282a7053212ec4cf8479028209ec35e938305960eac18486331d3a39b44b88eea8c671d4402089690af6392a258c1d50dfd09ee2ad855d0b1a163c4d3849e8283156c2ae801f0042595424f40c38a1a052c129814108de296c008827b0962094c0a0850d08de296c032864d0862030c6ff89af1dd5030e03d81410a1a11bc52d814b002209ec14d825d00ca030c20b864d011a109c44386331c5a270c6f687411c4d18ce0328a5b136d09ee1298431137235d20a0c07b0a1a184412984310aba11343c7820f0ab611dc2f28f13123612d425e9645015e127c1e68603074a1a140a0833506d654aa0a0c253086209ec79e8dff1d3a3bac79b8e6d028225c213dc27b1f86389c0a0883684f7094c21891b1084e222c48086330ea209ea48dc69727511846129843100f6097423a847102be1844288814b27ea004408e891b0979184603d825d08ea057c238807104a610c42748501026e0a363a2806504a6156c2ae84bd09de246c00b809503aa024c08482a70c9a26d422c80c08387343cb2e8d3a80f7070c308825300f626043c789792baa1434103820f0e8a07b42ad897d051a2d745ab89a98a7e2d524bec253086259b477581d706562d1a0e6cdff1be20a342d38427008207324bcc3ab038701ec19b861106861d141848065130213fc129843108a614942d482df0386075c77547c785920b5a308c46f13023844237966d04a610c478f45998a4a590a229c2530862367c6ff8e17051a04bc20fc04102ba4ef4214407b80f61664109879505a220f41c283a880f725e4237807a82830c6c1968e9680f701ec4bc82a9137616640a08453082e26041298207041e156c2ae84ef002e025401281ef0a0205b418483351c2220dc7208e9d1a563c9409c841e8283094c2ad855d008e024c23981408b3325e423789811376144427484591f2a3c7c70885b305bd11662ad861129da25f46e64453937626042298f611c0a3c442d995a088a701ec4bc82530ab615742f184592756050600f82a909dd01ee4bc859900f611747b0407b8b321f1c4bc807b0282114c2858dc082831174788407b8b3225e403d875108ba3d6a03dc9a90b6633d44468909084a16643e38979137e0504288845d00f5050612996311d4236ac22c89cf0282273425e49bf8b660c6cb3d459993521f1c4bc8437082e26ec4e889d30b6601ec6de8da30a2233d42ee84e92c6226fc3568daa80f7094c109879508ea11bc03d84bd096a01340578cef0b3200b40b29628937f16cc11d8887111a207448486dd06362724304860b137e591472f49d3935226ecb368f3c93a309ec4d489790f8e26ec4e885b504a6010c9a18887082e08ec3a88e571bba17742808f9f08de1aac25e83650969274679e87511e6d26a63e38979130237a44d48d9e939f273c12949a99c5a389c3a889c30b5626a422e8e04939b165467749a9939a08f44d447c792f226043e38e2d1bd2389c2d5823d0ea227344d9845d1c0a26a620b89a893671aac35689b31c2d273e229845909692736304860b1c1259146f647c78f8e16bc2d98fc2939755ec12947c7807e052c4c087c704a5271e3568968937f156c75294ed1ecd25e64c0825300ca19344df89c70296))) (q (ReplayFast.packedGroup 6 0x17ea032c7531c95018e00a952080230294031850d00c6029c52d80650c9a142c280801100f602346ff8e171c5a1aac2a8408d80f6004403185010a16029c52d80650c9a023416f8f3d1e4a1c3435581410bf501ee00880630a16029c52d80650c9a01ec6fa82df1d910046053806314b601ec0088df505463b92008c01100c6142c0538a5b00ca193404683990bf623e444784271bfe0c9c79e4141814e018c52d80650c9a23e447b888f1212109c2568f3c80c705644e58157014e1d1427e81411e7a0ca403141418022029c0ac815f139658c43a28157031a01942d38dd700820504146845f0541018e00880a702b2272c27e815f2c621d140ab818d00ca3cf46958e9d0b4a1c3403186ad05d9057e0ac89cb2c6213a4053807b02ae019422c834d0c9a2f5c3868e2d09fa0b7c79e41598f0e081c03d937f0f2a084c053815f04ba0e0c49c815782ae029c3a2807b13763b240ac966d1be9056603d84ff1db604bc03d80a700ca26ec7648dd711221ff40208ec303ae057418a89a51d1d055e053874500ca01ec4dd8ec91bae223448488910ffa169c2ad89cb1dca58c474788c912560c7435681bd1ad6252436e8ee108a60aac1a6401182b2142403d816d02ae029c03280110b5200fcacf8ec8802305b403d87950426029c0ac815f04ba0e0c03281570b5208ec04687450022143c28392e71ad63b2476d8e8f082a33d46d986b7110e0d94768416d814e05645cd80a702b201940ab85a90a360c94ad8882702521fec28c827882b3029c03281570b5226ec0ac816d02960c94721851105be16720b6c15902ae029c3a2816d064e0c7c785416d814e01940ab8159137616a42ad82df1e7a1c345eb816915c62cec2a08b3e82b326ec053806502ae16a403d8ec91dca010c67a889110520564b008e8e82b3029c03285a900f63b2467a888d12123b942ad94ed04f5055e0e6825302b2055c2188d2a82af029c0b681d102b201ec10987950386057c12e8383041e02ec0ea803902ae1fcc415850908be029c0af807b1d92097412182530f2e1e5478885f12c960d5474e86bf003a11c425e420f838614240b681590b31070e053816d03a2296c0ac806500f626ec76485111e7a58c4386832906962f5a0b6c159014e019403d8df51bfe142471689bd1366356c00881d52dbe0ca476c892082b305b402080a703a201942d384ed084d055e0ab8159025204b409783090a325704755416d814e01942d3934311221ff40e6820f14b607440a0855d0b8a13fc0b68f2103860c24a2f416d814e07440eb816c8abb029c03285a7039a01ec129957b2c620a3422f82a11dca3a3c292c31d28190a8644488f3110e20ac04685fb0e1a3afc7b083552c950a36053806500f634846a78d1d0e1a3caa0a0c0a703a2296c212807b04a6057cabd806302823482031c0a714b6094c0af957b09d2019403193e900e211c406c828c841f029c03285a7268610940e68d1509da052c107815f054226d2107c07b1bea073468a80a700ca169c9a1888911e622443fe8887105602342fd870d08be38b470284ff2c960e3410744ed80f637d444488f3014e01942d3808d0e8a17ec386850d1c590a860538065026e018a0e6c0a704a607340e88431054237fc01b84ec8543029c1508253086207343a2803509da149402f959119d914963a1815f00c2564479e44ed814e0194150808d12fe34cc36a958d11221c3427642a184a610c4053806500f63b2469980372b1a22441508d7889db3884150c7db2c6d07360a581cd054258c4053806500f6094c21885251d923a3c2d3812d09da075c761452584a610c40a581cd054258c40198081014e019429287d70fb61fe444889ab025a0c3c0ad45258066022c0bd8996854301ec05389cb1db625fc2848f24839b029c0a5807b09d2272c0af825308620734ac68ec8839b029c032814b09d2272c0af805f0066022c3e8823d025e106c3de82530862073429182a12c8a4ddc4bf8dff1cda026c2cc42a1814e01ec768897f0a123c5a0e6c55b15ed029e129843108ea029c28681cd1e7a14047928d2b0a4a0c241508dff1eaa1572150c0a7039a01ec1508ec88a4b029c28681cd1e7a01ec7648525064e0a846ff4525839a34ac053850d1e7a140479285250aba4f9c6ff455d806a56da292c1cd014e14347aa8f3c88a7257c2a2853f16d50736b3681cd014e114c150c07b04261e1c103879527ce0ce4a7741cd814e143403d8ee5039a0c241508d21289a37d4151c32d1d850a860e68309014e01ec15093e71be90a86053850d00f63b942d88931111a2424280827b9db65bac76141cd814e143403d8ee50b62140476d84751a4224c444689092cf21d5476140a788ea029c03d81cd0a2258c413d82a31b5e37946d585b10d5a0c449a1888d12120a8436e42a380f605042378ed6828358c40a08329061e3afa0a0d6310ab60504094812d09f6347475f86a5031a16c49978f21111a06f44848e3315b9050615181410fe6221c0ad932f031a353a151cd1d1d7e06344ce4141909a0a8c35681411ce90a8e6a7818d1c7e25ca0a0c5b1265e267444683931891029e109807b0f2a073428896310702050420b855b0aba3b246de8f3d1d3a0ca4120812d0d5a14942ee8d2b00c206340ad87f30ff61ef4490809512923cdcb608f17013a029c6ba82a31cd9) (q (ReplayFast.packedGroup 6 0x1df23b8d4b10ee11b1632780070d8a19cc2f844ab8956581c66587a5198912ae56f888509563274a2b8ac894930ea4626800700924fa45208a4898b70cac19690de989b005c9cc42fd83620bf2624d1bd244e182c5434bf9a75a53b2315c0070c552e866a1914892db25b4acc49e593ca30424fecc1513fa305a5cdcf7d14d12e460d0954097170cb418b913e9707300c5e9839515f12cbe1c094b10df91586b438a54895712ac2b0955c910b32d46519483165d15864428fb7110205dc46f8cb9196e15845c745eb8bd60aaa5bdc37d070609244e647c3a9621f0a17ec00705fa0f325b5ca6704312cfe0a28218961f2c3c5bf4b3d85f20f224f2c9e5182d2cee2868348966f2f341ef8c16961f57cc5874b31966e2cc21c8cbeb17b60e445fb49dd93ba2bfa59bd6b107c20f4c5fc4b3196ba32a45a64b2d85ee0f1a58bcbd318620f8c5ab4b1597ba28aa17ec29305fa0f2a502ca05069d18ae339862a961f32045c283db194d0ee61dc96b094731e9451c856495c75b3c8ad426187b6098254fd13b22f645e4897971322b52a5e3da876c952b17fc2cf4a938ea6408a548cfaf08ed2a3e39682aa81af565406b9310951b005c29d4a899fd220dc8044a878b5a5aa431b4a85a46220dc8a8427b807609ea541d2f704a90d36128834c950310645c14a7f8f021e343514a7da012487c0c690e094f7001c0f781f1008e1fc253cc1b30a6d29de10480b90df929ce9ae8bfe9327264c6084a71878605141834a6f879a06c442783c894d714345ee4a6987fa1bf40168219028a0e12533c1b30ebd03d607a8e5494c34c447594a5f95f2300c1c78be294bb2bc460a8c112b16303252dc041205929661ae970294af305c5fd8c1515e230343d0948294ab4bec5fd4a53982a2bc45ef955f182129461fd8218949f1ed4351878d0ed929363c487990d45292e3c18f8694930e0c1c283330755291e1c192cd070929160218f3294870dc41d44a418dfa0ea251fc0b50366127a4b7c03312dd28f61fe859f139a12b4a794a3b97f630446059371177128de6189475181128d693e925721de05b48fc4a3395d22bbc1cb8afc94632f6457f8399186d28be5788c11182a0a845fd47058bc21c12516c07f0fe128ae29284ad069d28a6363834893672f5c58594a318c925b64d9896d064e443a265c0210996041a513c9cd0709154629285508c5718ac2cf4a258a324df2510cbf30e3e30c250ec7ab0f42339250cc5b10b6a46c48c94a158b7214943774345868a151429f8ba093a70fec15582df85be274a508c165005928263c58a08941b48ac386928e941318ac4e64a05abca1442501c5f10b3d2806292954693fb1b4c5e649f98da6263a4fac43108ed27264e48bd693e301e413949ed939a0aaa4f4caf1169e054c5e649e5969e4cf45f649e3a08e20dc83c49dd871e2fa24ecc223043e2aea4eac23707520dc410c49d38e66167a4e8c54516d115462a8851081431c3405049cfa58a1c3496049cd8e061c042cf49cb8c4a0aaa4e4cb0f18da19ac63849c3895a2c62325c64b02b91b0e3619226937f4e7483549bd8be21d3a4ddc7050ab926e61918bd6936f097412884ad06f215742cf46c38d8649e24dac20b040607b24d9c96d214926beb4183aa93570bdc01649a7a4520cc486a49a58ba2556217ec2fd0b3d2326464926a933f44a48af9159226a4574b2c93011a7926761949164932f04fc016498b9316413c2d1904c931716a42d790929303082c108814892ff1d3c3b3497d8e621fd2337c66f2a6925ee05a821892f30a4c31549758e6214d24b9c0390ff61f94a1b496d864a0ca48c1495fabda09324abc7570eaa4b123f1c8710fc525569ab866c92835614b0849378d56313248dc6091f7923de3aa81d916b9232619890e6909f12b418147f98a160d2a3fac625093d1f5e3ab86388fa7182c722479da47648843ab923e8f3746048be875722b50f161e282968f2f1cb40dd45778d5615da129c09d04a51e5699b946b29d91e3e0d9848f01711e1e0da8761836200b23afc0b509391d2eade8955213d08d617882348e8b19fc3a1c2db059101e603c807504311b6e105939325c219e426c46c3a1de497480a817b0fb622443618dd724ad1b0e361846b20291b0e36d86c30652142493e46db8fea1f4c228817b24b91b0e019818d09fa056c09792708d7b495c41b91628d770c7473a46b991924ef41f8464d8e5e1daa320c98500d118fe11994168c670cc441b46198936126431285388c2308643f8859c80ef16bc1274011802201da2f3c01112e9177600885e68b3b00447b240fd802203f22ccc0111f55157600886188ab7004459840ab802202aa2a8c0110d75149600886b88a3700446354519802233e2283c011278113b60088dd2895b0044361445980221d82229c01129fd0d960088940869b00449ef42ed80221d7a16fc01126d904f6008813c8277004409d42ab80221e7210cc011043103be02280ee854700440f28f64818b003400180c485430e6ca39428d80e2521213dd5dd1b1d09e60e980c084a74fac01d95dc84271aac4b6420f8bca246a103c82111e639f20e8c1a32321073615f82ac83871624300416d8b6214920afc6ab0e8105660068d4082af4fe41c24141825a107a053d485059e4fe2052c893047a22ec23e874a811b00d4681407b9e7e) (ReplayFast.packedGroup 6 0x48c047809107520eac05a80070b7e088407d87932cfa34842458a68844311d423580b50b7e18b4160811b023a048c047877d15be001c1d5833706122e241d480910212117c1c386990c3a273451f8219078e0dc437286eb0b3e17c43308dbd0442354234cc2cd000e046c08e810914ee1a641c2957f18e61e2c3fb801d07922c3c6e046998b7e59f4a43858d13da12dc32f43cba3e60c6487342c1816a001c6268cb305ae0eac19b82c10752011409b829b14822792160c46b08ea02d422f82d7000e0eac1d483cb05820afc37286ed0d610f2e1d5833706122e241d482af055a16fc37281f10cfe1a64164820b04220f2cabf8cf72dc6367a34cc37304da28aa349cbfb28e6304226fc32d2c45045e464915a816b0eac23a8117075202d4626800708be0e1c3498a4b107a1a645018045026e1bf45238c73069e29fc9f7846b008a024c26f829b026e29fc52580070102172433986a30be21e7c2cf862b0a2213a4a76848d110a1b14a398c8907aa331a501c46b0b920ea4525883d070e020425e8a7f27de001c156834f05ea0bc4339961109a607c458784aa8d8b2b2465188a119391a6616781168d27045c05a845f0d321a4c1d480070c86193c4e6883d0d8a0d3a442c88528ea329464f866b1649221666296071109045e23a811688670f545f64117945e02d416b83a919663134003845f022e012c21980930dfa0b6c0388c730d6319fc164828f139a280a08bc6b1016a0b5c1d48a670bce045a533ca670b170a6c25e41178f76117c35885c9016a0b5c1d48c4d000e554c1a7968506de0bd433f82ab0be225f42cf948b0c4e162c10181168d63117c05a83a90d6228ba5bfc7f70cfe17c2533ccb3189a001c02393f5066a1bf44f2c2db296d1ac616b80070cb619244e6883d069e5a1417a86798cfe17c400e41998ca606643514495a51220dc8be42e3991a522465f4213990a00b205ac0b5075504e61048385057e4d8ca4340b58272001c048808f0246046c08e8db3005a02ccaad8123023604e4048808f000e36cc01680b5023a02dca45811b04fa32143b789e4827302d408e82ac816b024404780070246047405a80f78fe207ba05ac29d0122023c003811b02460eac6d9802d06120ea41a9811d05aa117c1c3846b016a03dc26a80fb0cf212545338d212bc20864b01858906da13ec09c8b0f22b503de05a846b0122023c003811b02460eac6d9802d06120ea4171873d01ee1404358926b249e456c109926281ef0d3c1b680f72c091ac61d580950612047408483350a02502ca1d8db9106e2a7a171c0b508d6024404780070236048c1d58db3005a0ea408e8109070e580c58783091b8102d62358091011e001c08d8123075636cc0168309075218b408e82d50212117c1c38081091612dc05a848f04320db41a783c70296370432e8adf17022dfc17186b1293e2e1a358c0690d622b726e0c22122b536f65c0944916fd36e6947928922d241e42d981d901812d86334866716c136de301859e9b6704ec0a1834e9b5f0cb41899206844320dc110474ba5fa1d2a63ccca922c1184e8f7861324a1295e5988a56827320dc598925123de49648378139007631e2110d1c5044241ba6d5cda320f6075c81b4da383b2074c87b4d9f9b3e5a9c6a8d041226a427c8aa8d5122bd367e41b96a7124b49348709253238a41bc49281d512e620fa371c2f50dc5366e998859e93db1d943b189ec94570914b428d9b0f76363c515801c9b371b8c3fb4d8fade61eec2ae4489888e12242cf45e78cba5ad208bc20b022e179a6c3c32b1b0128263c98a089af31614a0d4bc797ae2f1c1c98ae89aeb0c14a81855a967f00b40a1c143167d35be25a84d922e135ae24681ba90c321845784d5b9ab62be211ccbd315f230b46188b57184e1e8c10e82389ab72b445748aed0ace2bfa6aad09f2cda43826a8c1d5028101ee2d4807a97cf2f2ca398bd294a305140a18a5106010e2e1c58be69a9f26446124d3d84da0072547c7b7151d272ea8185248c4318844e54d3b8c3a5bcc2df87b70dc21d8c3d389ec9a5f4484b3691ac9a573e5cb794c9b862e0cb489d4a339466326c1cd94fa9937326c603423982a608e2627c585189d34560218d1493db0ff44f64d25a4ca42140e991089a435784b0c49dd93ba3022660cafb1982301268ec83714b700f452d4d15807600fc81b4d0f8ea65342684c4d90f261e3436587a69a07074c4b94d01ac2212e20e1c58f038533fe1ea8bf299fb16a49674cfb800e5b8c00e92d109cd33e610281e899df2d5c6778b5a99ef1b94b7184b699eb2d6461a8c2d04c22fd2677cb492abe2b42676c7a709b1336e43a83e499830e6c61943cb85e20f2c3c58a46997b1cec1a64cbb939a1f0a65ccccb194a0f845cb4cb78b2a37ea659c01927c532a6654832b0626433a654d1f7063243b2653d13721420c548aa483da7ea20f2362c36b095a1b124d9c9b318c205dc5854ca1915e2dd264bc2f1079120f6626804701261f0c41e8f7c84f30cac13c494f8a82253a63bc31712e10d7e3d5835e8507001c14146b980821ae2637c5af0e15259635f896498db00f4680457f80a615fa59ec733167928763d48a1c8c9b1edc3264963866e258a538c6c714e10d3612e834c98d717b41554c63806e5bfa1afc39906bd317630596be834b08fc0d2477d800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431264dc03d208d2e2e64d95ea8987130cae8475f9716463418992168c3b18743af4a5194a20c0a63ed55318fa295a6fdc39f00dd2dae30e84c916d537e68af909f03aa410226fc1d303ae412a08bc11709be460c19790a4992f1cdc64b479784ba094413a827313e20d3400f80210f2d37be185831f1bdd37d65e48b4707a62f2a29ec7310a7937c610583c69bdb1d5c5ae4de98a1a1dba188cde906520c448614de9a1e20c3c8fd4de59eee18e26eec63926ae01da6e9c13f0ab525be38685a512dd373e60a8a6794ce2bc200dc751003528ae17a8a2a9b9b414441b907c9b974b940f792df145937160d7873a9b83008408381429b7b37cc1898e8c9b73037c25e4db798060f7c618451f894a147a6d9d24524921d549214a77842229dc12b96929a973e443a98ef09a03348c6a587531a8d317625e8b0f244128a65148bc68037006c2174a97955e2b0455f8a9b15761e841148a96981b2aec5508ac104c22ac254bc027152d2cde5598abb1f622b0254bc0f115592a1601e8d7694ab182c6bb46df816212721bdc2d30dbe0a9c152837b2d0e291627184bc86f71b7c15282d306f6295454249aba6724d0a36fc2d306f626ac51986df0d360aa460646df85a626ac519837b14aa3034342837b05a626ac5198a4514aa29fc14d8a970dbe2cdc5fd46df94aa29fc5268a3305aa1a1406f80dd046e2cc41e6820b05461b7a4d5c37b05a626ac34d82a90caa5a1c606c685247a452c2d48d011ace4b624d5c2d314aa26aa542c68518b929562718a2e93570b4c1bd8a4b08ee26ac49c9687181a12f24d5c37b0d0a31741bd819905a60a6c4d54199800e1ed40cc49ab8d0a291453f89ab14aa10ce5fd8c172aaa10ca4d5c685148a11dc53f8309000e037c06e8b3113562cf422593311b6e2a126cfc21114ed34b65ad83931691340641088f30bf2174c8d04ce384c22f124d1d4731345317691e922b23423ce48354b25870608241c1820103dd2b8e18b832f21812a263c585f0950f058c0f2801100591b7e36f8a890c162a1c91546dfa38646fc36f91949513491c91891a30dbf1b7c79941f386a207ca522d147244a487c522919c86f70b4c34b869f06f61af4b43869f0d2e0dec35e85f305aa032a51ecbcb17d60f6460449d3854a07c235ec0df28c9184e62e91c886f70dec34b869d0f5a0b4c2b0437b86f617f416785ff0d2a001c34e82d3127228f434b869f0f5a184c49c8a331a4e180c184868516622a2457186bc86f734b416782d30d2e11742ff85fd0d3a1a5434f86850f5a0dec4e9829b1a01274e1dc8b2486f7001c4e9878b05fa12f43c583fb0536034406e83c9079a00b4256830306f6338a696c6970bfe17f434e86950d3e184c18480070d0a2a14301859f0dca0d2425e84ad01760e8254cc22d04462a6200dd339003533762a18cdc9a434dbc5a54a7d94fa20dc7f4818d213d2f3e9158837229519be5eb8bcf17622f4c55687ab0cdd340e9168837229926a62a289a88f5b001c3d6876c99f7451c41b921e93575a7c4d583c899c7082c03f4cc5859e3eba65fcda129c532aeaa594eb01d22eea652c0db019e1f0a64fc0ab01c13276003874f27dd32362d78d2d04a93126149859e978f0d24b1f835087170e2c5e34c0d81ba03443b8807d0f852f7e02793d692ab16bc4aa92d881972ad46088c15019630325d0c2a506a12e1e97b92d8950b2a145438ba09703487cb36914696a3001c1fd89d30f1618ac25683c8964b312490f4aeb8a82303a572c4d902065212565c9cd07052af6a4f8b50956f2af454d8abb156e2b269e7949e94af1a0452b4a6787262f7a524ca490591295e08282c8949308449cb87030705291e37e807e936f09b44db4a43882207fc9ea4a2b939a0dfa508c5a70b5a491a36fc03700823f5a36cc6df0ade1b62501c16b142127961969220871b562c610438b87162bf41c68aea87170e641c549a78cd251224b9c9a7228d23260a18304910b134c26a87932a8521ce1b9967f290e0aac2c68d790e5e1d8ca664239962e08e242ac7a709a520f6b798c4f0dca26ea3becdab24a635540ea906e8d8b340c43983e48d3359bc2058cab19c519ee92791c924d231b4838406f88d6012c0c582a70ede012c024806f07560cfc15282a7024a048c0478283097a1582320c753182d184e15284bc80df012c14c8049054e4fa4049806f00da0ea41d58a49066652dc16b847508e2292a025c04b07fa0ea2255c69b189e33ec16b404b88e2012a0ddc31923dd06e633d81ee82734a4441b918881f701a45e540b5967a06ea025c0fb016a117c025829d07560cdc5c483a9070e020423a846b14fe0a7414d82cf05aa001c36686e50dda1bac33981f1097a04e457284d304163b9a025c0b508be03ec1d5833717120ea416a838700960ab402280931efa11d4525404b85aa001c36680810b7e0aa432986550c8627347be8093009613fc0dc42c1a2b6088641b924e837307c4184835305aa04e4572820b078e2c3c6a8883721c2184c837925310aa07544b9413989562c3c65c81b92c0e1b143208acb2c6632d207dc45f058202441d480b507560cdc07d808f02720e1c08e877d053a0244091811b023a001c040846b0dca1bb437584bd19da18f452b8c85052627345cd41398246046c1b98a430272086207dc2c1023a0ab422f82c10236) (ReplayFast.packedGroup 6 0x103c16882a9009603b4589865d054e18b41d38a710c9a1dac3948a8d18ca2b0c6338c5f045a527a546c11710062e2a538c0070cb2191c4e6899f8cba5a445388a8f088e134c26c80ff0a7521569fc8a908d971974349c3870d2503b607686e10dd6191c32e8659000e22e416884e70f4e27b41d3431bacda31c418d467587ae2fb20dac855075103b632e8659053a1b2c07693ad0cea4f5410581b50a76001ca6484e708ae0e9c26d82fb0f4d132e00381f125ca4b7c0b3957f04e21842076c0070cb2191c365865d187a0b441d389cd08ae139c165840f081a0fe4237829d054e0aa43168a710ed6132c4de867d0e5a09c41b88a8d09b64b7c5a78ca3195a1d2c28080ed063659b44cf40ed87ae07646458c89188203b45624cadacbe3192651c45317992a365468b6a98e359b46d74c3d8d960eaa2cdd47318e2166c61e4a05a08259b483746cb88de0aa450286cb081a103c165839f2c7207043cb84571379281614e82a7275a19d44d1c33518891b2e15389a30e52070436586e314091b2e28083350d953116b02834e9347001c3fb86470cb20a9c1549639195a14440b58165038211bc32e82a708ae268c4de87850be107063c181c09347001c3168387075209c4136802d28165a9c3e789a31946330c6228e35172532b623780070a022814b4289cd2bc2115c2f8415982b22a82589c3ff1625272e1fc82cb1395311e334866717752fe61a687f696270fe45894b8b971657a2341c34d0d05225e3558896953f0b04529ca9f2cda294a5cdc09b18c52dd616b8a5709cd2c4e9c682d6960f14649d44a71800e19643a7876a863745548f7831b24b11b1e3639554937b001c32c89bc94b708641e188c894b31bf41c249bd8ed61e344de48bb83a642321aec35d0b6616a494c44d589aa32b4a248cae89ab51cc26a4885a2ca59b492c4873997a4e0a42ad3bb05ad132e1fc80070cb219343b5878b0f1a1ca43a7855b119623242f8802509951f7e3a182d68f9f457cb36925282af27340ab475f906e494a3a2d32d19a11b265838b1307aa2c22337cc3119fe300a2cdc669289d15465f18af9185a300c0ba840689f306bc29b44d5a89e3392214d62508510bde17b874488a71d7c2cd442984ea27c4538834c86d34eb4a9d428197aa2f4c5568bb104d319a4a7c41b987ee5bd20accac107b62ac205ac35d1b4d012e05a82a7009502d60ac80b51bf60ff415382a9070e01bc626840f059621cc1658c4d19660204003829d054e0aa4238845f08ea143427f81f1037226cc1348f4b098659041d6828113d24292140c9e9217240e48818c4721e909a62df8d3b10aa1afc44241b9855216fc1fe8007053a0a9c32e864906d235e44e68bf9027a296c18c84bf194e10a4443889111261f9c0dc9157117644720dcc4f91176446418a909682b311c405a806f0596103c2068401189a32cc6fd83fd06a6020415382a9070e117c23a81590296030c9fa93f308a614049e9805900da06e436d84d5136635d45c58221a49e59b48ad41b9837a001c14e82a70552197432d81b9097e33b4352826904422f5c50e8bd31cb62ba2134c269208244a48aa8403007a58b2134d66d24aa41bc8e2924b007657443ef8912844308842a89173225645bc8b5916d22ce447c2d2823f0ba2106c3aa891310f6226c3e7887504d20a041f4455186ba109c443889111261f9c2a89045007a13e22a8c9131176448a27cd177208a391c8964221865a59b494c91af2506244c98a964a82b302d4037840f1bf60a7415381590cba13e46598081070e088227cc7290ed5056605a8cb31bf6020414e82a7070e056465b82218a2213ec9d693370e9626ca0acc0b500de0b2c207840d196637ec003829d054e0aa432d8649139a056428884b709f611e49d68487266e1d2c337415988ea31342c794870d4a0ff40038511096e154436484f9093e13445cd874b005e05641108d5082b32dd48b481591b9a412c3aa8a5896eb07c441b8dab168d249637087630bba1fda05ac2a7016a012e168804a8d8b0abc164820b078e1b145988d508d8b20dc5988924816b11c405a41419aa2137c0a090432256428489b83af0d89050668e8159205a050481e4a53a39e47f47029284816b0e9c03783f9081a34541a1833527e6114c0b484750a0201b40398c4d196602045298309053a0a9c154865b096e02d4277852119de45a41ae8427110e223445789091c2238246aa875522ba2dd489a4e09a30e451435b8e089c2344fc5ba91849c13461caf8914499df20dc927849520f2076467740b5800e121c05a8cec9c0b5c4c94346c583a61b126ffc6eb10793556b3c917a9a2b11d422f806f0596569c15383a706120a741548581066e13fc5fccbf91aa245a468e842911221ff40ac902d2092591c8254159885222443f38d1503a6056420f4d15a132391c8544bf99a2a20dc5fc924b234a355483791c5082e01ac8ff809b10ad2fe668a91fd25164a1c8e785a92d1116061a7851117f22812261ca5b0632329c21488910fce130c8208df91c09130e52d8ca7085222443f38581062a130c0eb913e863337fc18c8d549bff0cac6ff4e05aba2032404e91c689bf36ac41b8d1d085222443f384df0b03428c2c0902c94b7345452d8ca686330c64b3691ee89870cac18a8ca7207a130c89245818b0242a26ffc3132cda)) (q (ReplayFast.packedGroup 6 0x12c218852a89a7111c33e84d28dc737ec1d440b9835602e2295c6e30f760a74153804b0b820e1cb0c865f196e2754500861b140a1d2c2954a0593f20c02500c6e30f76012c2e0865f13aa0a9c1a789f90751186e30d83fb262e29bc4fcc3fd06de1572371c2d70756001c4ea82a70096170423484510dc60ea24eac50b0095272e4da80e0939303fc4dec7a710691b8e32389cd2d0a1b8c5bf44218e6610824bac9750a6e09c40d949b38032267e737858f1d5125de8ba88372501136610584d9147d249607f84d8921f0fec17f4843a2b6076482347cf8f6e07044de407587ba01d23cac3c11ba51d660f38a868d171bdc345473383ae076481c43cb87960cac18990c88e53307c4bb963c8e2b0b2c14046c5943a26a42f7468f99ba339a130cab11582098455d46838d062d5a2f7c5ef15fd1a0e5a9958b15a10f0e61b8c2f0a8a2d6a076c3c301d919e655c8ac1157e2a6c4fc8aba8bdf353c618452d976a30446718b4489ef1d6480d42e38f521a3a0a8c01704b503c62b188db11ae237449488631186244427b82e30f5617740a880f10a5a0d7cac58153065e2ddc9b78b728a5b17bc63f41518f5614b458095a516722b840a88b208a5b2cd4ad28b0289ef139c25f8bd70f5615a446e891111ae230c46d8929117a177438a85a509ee59e436e89c90d5256942968c3a89ef2f5c48c889313662c2c27b8c608bdf569461f45dd8f561c422c0c03700823f4a299c9a718b114ae6338ac318aa0ec463244db819e036c01644cf87a22d2a255cc4b09cd11862308ea2889b4eb46e3849c86bb4f24aa3431b86da0dbc52d83cf04310b168b0883724a902d650282c522c244748aa8fe91d46118405a42c59ace0d744cf426d96360f441ef8b22827b0c5485240fd9fde20dc80c40ed97320f645be407587c63022025c0ed054e0aa403a813d2c7203f41a182c5009506d6003848719da37c439d404b855209b403a804b01fa001c09e8cf7066e192432d80ed053a1eec58983a9139a0c6c23b9379036a2c1a18dc3a9162617bc2ee81b5836a0e12162c2d1073e0c24160830913c62a5c16281d316922d5c5688b5b12a60c6a162d0f52cda429207ec13d055258e4184807501da0a74153838701fa0e7c2c0814b05821ca44f181d916ae2b445a98953132103f607687bb055209b403a84b7027a58e432d83090096001c14e82a7075203f4162847705822cc459e93ad2c06122427742c587522c4c9d48b07058a0cd4abf81b5824e06d2162d141188903f61d493f901fa11da13bc66911d909b60768c4f196e04f41848075000e0a7415382a9058209b4b71833709fe294a136d639070e14cc2b040fd800e09dc7d7807d058a11341b89685059a20d40b2816b046e03f4016413d809601d4076829d054e0aa41c394c9074e0eac165826d0cb6192400389cd070e09b420783fd096e12aca0e8d79140204f42678476895718b414082210e5229c48238fef225e460c8b4939b1c8e16c47b8426d8c5a32dcaa3826c87870f8c1eb8c8e84db27a43b5407580ea064e272814185a228ba03ac46f01da0a7415382a90c5a01d428681f10326128c26e826d156e100420789cb2a8e0c2419b839f028259b43be8b5d16ae2d245688b5b0f4a0c6e1168026832716fc22b84e72c32578c0c9821509b509b615481f10b7e03b4003829d054e0b5c1d583a9124a0c2419b801d0cfe09b4362419388ae32dc2559547081e0e7c6ff407588ae03b4025829d054e0aa4316838700ea196c32484a309ba064cb1c8ab706360e7c2c0814b078630bc60d8b57185a2be45f18a1d13b25b24295890e8787254c11683c313221a0c610866718310f0e5688aff105e0984576431b8c92196c0258007053a0aa416b83a9139a29dc18d8c730cf10c6e00386490cb60ea44e682d707fe03b43dd862d156e0aa4b1c82a704da0b1c162826b2d0a275400e82ab02d606cc3998cf516621f3c51b89a918061abc60d4193800e0e1c1d583a707f2103420782cb139a0a0418d8a9f15224f3c0c9836d0f2a55ec0a5855f027e55dc6ba8219275a0f0c155866104721a0e4a98991289230820c9c3850e9605bc104814b0a02064c1e38537100233d446d934b047325dc11c431b87560b2c20783f9074e0e1c12e836b0d060c6c229874b0e32052c56287c116d6210c6178c1b183e29745e04b6b95fe2bdc29f8af8958b0b2c548884312ee2c5c8b2484392a656244c881fb177a210c6104a91905e356a52ec6f7143a03d24a9ca1d0f4a1ebc67446838d060aaa03ac457053a0a9c1548387152201d4299c39f13d2160207fc0ff12a501d615482a7053a115c54882cb081e10340768cb7189e012c31683a7050201d452e85110e96051c3ca853309f529761c389e98296297203ac457000e0e1c03a8a9f13d2297203ac3f927060dcc1b5801500ea0aac229874b2b3a1f044c94a9f9b96059c0f84a9189ce001c16b83ab07522dd41ff92d12c725a140b5837104d608dc5b549258dca0eaa0dbc007036e059c3f846cb98aa2e141eb8c8081db1b2c3b287630dd603b40258007074e0ff4583892508ed29c6b36832d251d267e96c966d103e49548d295db20111ca6944966d22f91b2e3658729073e0c2420782a9009603b4589865d053a0a9c0e096910b0225644cf8a8f0a020cd4b5c8a9e8ed7045c14047298d96) (q (ReplayFast.packedGroup 6 0xee2331d68f179d0a8e10682a289ab1d4c26a4661aaa21872326c9830d6117be6f78dbc8b230fe454745638492265a011c41b0045149e3bb8526843f087ca1e4551882e21ea151c1ff054513562d589c4889316444a842c7863a1122130cc0d19ea098416344038cc6199440e42f998521504617428185022e9c5d7853f17450bde30e855f25ad09be30e8f6925ad09a66cf8aca83b70bd44e683830cfe1b42013c2a7004d04e6500856880eb2d5c55e8b58804f135403a830904d2197415480270272114402582f700ea0d44280845d08a2135418481da8273009c13782cb053a0aa4134843104d2196c324865d09aa01d4184804b02722f3a17bc64d19f6340c47b856282730d44184813908ea14040edc5ef092a20dc9458a0d078504e61a88349000e215409f8477038618042e5830912ee34bc035849502721f3c24783070a8a15049d68c2a827334bc18483531596099c0c188331406223c4f18221080602540ec855122d1009e13782cb053a0aa4134865d09aa01d4184862d09ba118c238846f0946012c09c8cfb016a193468181db143a1d5411a882f16ba2fa4618821d004d076e05a864d181a340c67a8a1d0eaa2d745e289d903b504e61a483510cba0c24316850102d60bdc17c848f016a2a5c3e78f2d11ba4bac65581d902721c3494a88372319123e6968ad085f3196c324865d0c5a001c11a82f5139a29dc00e838304e209744ba88730f3e0b6c130c26119ea276471e8bc1293e2eea17bc66101690b6e0ac8cf5058f38f45a2426f854e09a432e87bb0a56196c324826f08ae114403a83490612001c16b829d058e24e45e742c785ea0b1c6418a4884df0a9c15480750a560d441a4813f04d21354218816b091e24e41378309179d09be218865d0612128c67d8b31000e0b5c14e813f02d60b6c32d82f905ee321400e826f1405123e32e87bb0cb6192400383fd05e20bd400e868f096e19f49fc8b071976123c39d468f88de19f600382d7058e19f2341c0c303b2075c81942f785f20bda33cc431009519865c082c50e1a22122f7d16922fe460c38687848aa300ec4af44d580ea09a4210c0df2c710f6600b88ac835706ac0f7436982ce058c01642818d1e15142a08ce08473108469240c3a1aa488c0ea906680eb09a4218862d00ea0b2c14082a700961444153804b25ae25cc1b48501027e01d4165829d029609a432d86490cba18b426e84a3018628dcb7e82390d8a02d2061c62d000e0e2c4e680c30f0214d411c8a31016a4ffc1cc8ad081870e2c1fc862d26fe35d410093ad0706097411c895301850da6153804b25ae01d416582a9053a25cc0a582690cb619743168233101626143cf87830f02555426a93f510aa13741b487c1146e2e042f780b516d60f649e7872913222fba26ad2e307050da631684dd25ca0e0c12e80c38cf202d41cc8ae71c7a2bea05acafd183a30cc5648c2e80eb25cc134800705ae294c32e87bb14660a9c154829d0296012c32d864925ae04fc4ce80c30abe28dc00b80b500ea31f41b484ee80eb4b5c3dd89cd058e01d41c194ab0da102d65198a3715be4b5c1ff87bb0c5a11bc03a884f06d2198426a89a90aa101d696b8353058e02d41e180750d0526764c289cd164a0b1e16389b6930b04fc7b486c705fd25ce02582a70c3a1c56316871514a525b606e805692b3367c1c047cf985e2f8c1c98af8828b0c0c180814527a9158e8348837207d09a6154856313aa07c41344785a08e45ec01e938a8cb3163c38094f28ac7158c296816904d1186e8c1966d251d158eb4d852d84d2186c153852c85db097412882ec8a5b14b4316871514a614b61348563196e14b496b8803053a55543c0880b145d19368a9966d2465166e8af832724ed14ce2cd8c390a66315a30ec61d0f9e19344ce909e8c9b0c8c19090ae8c3b25cc62d9153065e42722b1c2690ac6186e4ea802a8ac709a4a788a2e8a5b00ac134451193ca4d6c191832722b509a629682a7053a28bc13485c10ac632dc32f96190a222754207861b140a1d2c31687148a2309a429682a7145e0b2c31685108ac709a429682a7145e0b2c316864d0a23142c231896d050109a63168a2f05963044288804b0a5a0a9c14e82690e2a4eb44c28861146d1446025852d054e0a7451782cb082207fc9ea85630c5a0a0428892d68ac70a74517804b082207fc9ea87b70a5a0a9c16583f90c5a5a446e992d7050114b6296864d196e28bc1cf8c4f081e0fe402585c11376197a296c659054e0d4451782cb0c5a142c30e878126fe086c101878d0e320c2460882690e7226142b184790a59187632c82a706120a7451782cb0c5a304413483cd275a07fc105861d130a4dfc3c2852d89561252134cc11181a33d4134852c8cb30a9c1a8850b145e1044101820104360a745218659054e0d4416589590f161c643c6872d14520e0c9fa8855095611e43dfcc110ac62bac5a745639822158c46b88c3169e1efc607495992b228ba52ed3d5060d296e5738bc307362eda288d3370a21294e5198be693cb4d6c4f2914a947f0a2c4014a37a5b6488a3e7c325063e0c9c8784797941a4a2a3b5d22d2cda4532188c31114c51936153864d0a562754025862d0596118c3b5464d8a561edc326839f0096114423487cf081a0b2c3cb4a01a79e2a62358d583198d19f616d86b08a57) (ReplayFast.packedGroup 6 0x7c400e8de88d37083467c469385321f7a347c6530cfd06a610581a90b2519fe3da87ac8cfb16bc5c34679ad424d0a331c0071b95195601d95ef1c011936ae894cf0e150c6e18d8a50829f16242c2814e82bf106c0af401185aa0042325c6ad025a192a321c2270dee0e6c45b462b8c561ebc9e5462b985a1ea461746278c160a22294c03d0a5117fe168806e8bd7553c6af40fb81f62f4a2f4cc1f16a615146124533806a57ea18ec31d1d5903fe10580fe845f0b54299822f161a089c62b45c18a1612ea2dfc50b08ed15f62e0804a845f08a41178b088ae3027404d91d88ac315f42b8863a8a77174c13340cb90ba032a1e7c5af28ee1c5a17cc2f916b50f161aa8bda816702cc1e78627078903e61b780f88a734aec80f929d26be45f2296ca19274101f6122807d005903e607c852c828b1afc0a2452daa1229a226fc40509be4a642d5929689bf168c2d2929a895712ac87c434da62e0d32261c7892a0d12ae197929a894716ac31d9339265d06ee0dd9154893f31a44e88c6488970c3441b442799523d3c63c43cd99d649ea1e5c5ad17350e262d8966286bb16a42d285a323250d3659e859e863307542a7413d879644ec09e915a860f371c1dc41498d0e4c7a07fc211029203fa162ca01279e2be2008c011046f0b4c1d541b98c162a120b2c2250371032e3b48a8912fd015e844910d03a649a2008c01d000e0b4c008846f08ba1a7434a85fd0bfe3274065805701760a6c11b80df01ba03441838319066a0594492897d07920b1218ccb15188a12342cf430796a20b165988220846f0a6c34a869d05a60ea411b80bb07fa001c05782c5162a0d3c2cf836f0c4108de64e82d307520ff40038a090a0e1cc44d1834f02d20c1a02bc01108de007402b40cb802211bc00e82a500af12f400885f3070e032a008c2d307520ff4371801d070e001c1a685c906ba0cd41b582f505e60bc41b7805705360c6427189f512da037c0688a7f005a08dc22580110c5635ac2cf40578b920b3c1698057055a09f44638389139212e451d43898ce6115c35085f10bd50d761a682d307521b8c167801d000e0d7427189f5149629fc662838504120e2406e80d114810e2600e948b1dce0ab21aec38713d20d3c1a6c01d054a291418cc2d30d250c1e4c382dba4ca4afc95e920d18ee476a162c1692925086e2d3842683d7086c0f58ade8583243c42742758c3214da134c415082e49fa130c5530aae156466641dbaa7a332a0a6c2710ee1040e6db8bd281fb0f1c6e3876081e309d42f4873b18d502d61c48ec0804f058c176401d803a009c03ac6550cf1009e00e807505a6012c284802680eb007415483ab016a1bac03a40b5803a0aa4295865300eb0eacb1c8560803b03c418482a705520a74003834d0caa58e4013850d068e007416581db127210c456f8bcf0c5a128c26e807509be33ea00ec34d0caa0a9c078829d05521974324865b004e001c372801d0a1a58e421883090c5a02d408185e308ea25b407e8239091e2f3a07ec47529560d1c1848007029a0bcc4928c0d063203f408689e2820712dc1a38309000e0984626845f020632ccad38965060e127c3d387290be2082c3c583cc82070c24130845f000e27340a68103063208e49e78ad0820712dc00387a7090e1ca42f8810304ba21cc3cf82c104720b6a130c477088e278c18c8ab7021a03f205ac34d0caa009c16b83f9054e03c414e82a90cba192432d86e50a1a0d1cb1c8431061218b423784a309ba11c44b680b5143a09a4130882f279e01d426f8a7d19f5098605a8a1d060e09840128021020e050c10d807509be3f143be8cfb0af20b12134c007029a09a412e8260869b0d3416980270a120aa415380f1069a0b4c01386eb2c7216fcaf196f3061213fc28696e5169e193426f875f1bf10d361ae850905520a9c078834d059e1a6c34b835d0da23134b1c8adf19660204366865306120a742868347095624e44b28b810a76137c65c8adb171e581c98e44ab86120534b438b0f19f50d761a686970d36190c167864f01e20a9c1a8850b06a205ac18480070da231349fa8cbb0cc50d3607882a705520a7401386eb0c5a14343dd9639068e1ac416b8b7515be295c18cc23900e9076e32d864903b60bd469e40f1854e03c432e8655004e0d34165954728661964218838b170214341ae831922660c5484e435d81e2195438a434d81e2195432e82a705520a740138a33286610c41a681f10cfa451c90f91e9106d0d36286802685930b244c0874281e314b42df82a705520a743168007179a14341a683f905960b4c695873d0c8e1d8c3b28411043607fc1008203079a13fc34786e10a722b2c0a292d309ce1e9c15586f1071607c4255847918221efc07887790d065a521a6c52d179a143415382a9053a28cc1a6865328660d740f883b923d10d36519852d179a14342df82a705520a740038d2b05ae191c3b18765107a1fdc33f834d13da14247188145098520f60f886bf27925a9c8f4459b946e166c191831f231909be330826f25ae0fec2564729888e33b2296c52d0c86193c34b869b05a60b3c153829d14661ca430e8be68f0b02c46764729800e142c368942927ea31340238cbb130a4b5c5e646d188ee3ebc1bd46c597922f641ea8bca8d6309741288d8f06f220f2347c6e10ec61d945fc467d86ba)))) (q (q (ReplayFast.packedGroup 6 0x48c08e82cd2b4e0914048811b2b52023ca43936304321bf405b8291012a0ddc14e829905a203d423a810908d612e4308823107a2419c912914723d209ea0d9c24502860ddc4bd802c83031e1c9ea40f585a203d457a82cd01ea2bf437b855705aa33043d48aef0122023c08d812303020a5412e8007146624e41c3812505ea296ca4385850bda1ca43b88af306d25104141938f15a221e473440f58122023c08d812303020a5412e800714660b546608939070e04941b78c070f520b3417a8a5b290e16143948bfd2882211445e8bff0dee55cc07a84e90e3e1c9c6048c0103661f2a1b7c39b044e308c0bb82d519821ec4048808f0236048c0c0829504ba001c5198939070e049416682f514b6521c2c28729183a5104424938f1b0a21e40d0840916b60f540718c36852b0a545fb8beb07362bb214ac007146624e4b2787870432580c37e4181927228cc04883870302023c003802d2c060a541b78c3717ee0b3460382d519821e8c57e822707aa102443c83871272308c2ab811d0246296c33495a30de20dfc16c85eb14f62d6a1b7c091070e24e45198181011e001c016829505aa330408e8123024a046c3d4836f15de2ffc60485570dee0b34b018a5b17d60fdc334871f11da22fcab9935d0872115453d8b30887310dc33483f70aae1dfc42389f313de24e41a986310c5e5a1c2458bfd01ea530c21c964b04fa20b43c788e509d6300222ac71f0f52568c48689350d1a1c343ad436f85aa33043d48091070e24e45198181011e001c016829507362bd42ab86f706d32bfc51982d5198224e408e8123059a580c52d8aed0cd2568c43c8e6914f62b4214ac007146624e41c382950b2a162451542959466578449c8475052a1fdc3818368852b28cc1c395e1052a024449c8181011e00b408e8475055a0964295836f0dd64fc21b7ca33055a09641b4859f09225a1a1b4c45f0be10a560488387127228cc0c0808f005a578408e812508ea02dc14c829d052a0da422a836f0be2366a1b7ce1313990bd617a865886d312e4b4342c18f060dbc16040f7800e08cc0b38369019e03da1e8c6cb0b422df41e88b688b430f4c1ee8c508a57367c5048382850f48442d09145050e59b49034287850e113c905428790ba0a1c8cd852b103e20acb2584652436209c3ec85a1228a119c80094bf0f8e081c0bd87a90df221641b3452b8a56486c2d0914508ca0e74903452b8b4245141ce8617240e119c8004287850e1efc90d42878f6a0b3441e87f920021ed415f91bb055e16848a28617103e4c2416582870c160a141d691fb06924b5c36287431be90a1e2d091450ff240042d487b5057e46ec1578ebd1d720b3c16682cb0c2e14ac40f921d2612224c30585c3050e0024051809f0a6652a4112921129b605dcada845724151fe63da82cd0ff220f600e921c8ff31ed41668071057e46ec15787f923da024c2d09145008a011c83290d3064a4eba3fcc7b5059601ba3dac5a1228a1fe48009211024a119c9fa87b5240d1fe641e87bf243616848a28ebd1d72213c3fc8617103e224c01a85a90476105c2e88061260a52fc3e38ecb2b6a043408587a90cce1bdc0bb886d122a23b4b648607103a1c6c1e7486d917e07f4771851c909f16848a287bf2436185c40f8893006a3af475c906505520a6c90e91bb0c163ebc905841700c24c143e38ecb2b6a069411280eb02ee536a41ec7bf243616848a2884f2002081c3fccfaf2415081e2d482070c2d1f7e2d482070dd11f1e2d480610a651efe23792108f6b1d2c41b45c3855e0afc3e345a18b420a9483245a18f6a0154903803d0f7e40042e1921d28be16848fd87df26851846308859d0412564a3dfc299237600c48fd82a7243a1fe490385ad0f7d1fe602a87b5907a481c3da87f8907b0a94832884f200200c4153921d0b5a24c4445883d23f5217628590d290ab0b940048c62909f11c490847df907a222a3e3cd1723751ed615387c7109e48743ef8f132436168c3da9001006e24c444582a523f60a6483287ad23751f7e3ef91fa909f015490347df854a434c90e906503a6213c90385ad0a52026c3ef484f80aa1f1e19f82a50f8d20f63d687df853246ea3e3d0d323f6419490e876f03e2074c6f692168f6b487423a921b0b4647ec3da920705320a948dd9065007a1efe3d6888b14c91ed623a921b0b4647ec02a833f054a0a648699065237600e40e9864d0eae485a3d6c09b25e21f8448095cd01920f6c385477d8b4617e447f93408ec31d841f183e117951d865a383df169910f643883ea81c71cc4329802b01c648c43af843d10520a941ce9150887b2244ab682a522a1038e3a180e303521cc4015843d245e1cf42d1922b054a0a6c2389149237e400c38593570c2d10f6398875f054a1cf4b36914b053611c4893843d1fcd1d7e07187438ca61dba188c31115c6321c86f4731850653c45194715994a2c92371d45b27711ac6984886c8d4311c491542838ca65ad2118c2310122023c14146538ca600ac02594f10cba28ba015c50b00561a82117ca33045d1a86284876e8d1f0a6ca6b41b7a7f63de20d4c1b705521dbc286868f036e035406d876f0b72033ca55860127f211d4a1081a903da080c119859385361f1a0dbc1b70b6e16e43b741b78d1e07c496f92e502ce058c3508475036e007c2c986008d43) (ReplayFast.packedGroup 6 0x19c199903118ee0a6481743b5876a118c09a82a506820cfc0ee80670ea616ac18483870dba2484491891d0fca234c43a89010ea6442411c866d018e153c1d883ec876b0cfc152834103ba019c3a9862d03e21dbc6d18b5c826b0a941a0833f03ba019c3a985ab066615ec35686ab2062432c31d8905111e299427e90c482634c2442686ad15a9019e152806708e20cfc8734067867e019c062d0e108c6439a033c33f206a0a6485b8fd900620d040ee833321861ab41848969018a0edc1da809b0b5636c46da8c63021a042c04d85ab082a182c01886ad048224c472585291aee221c3a481df08064c244048d17271e1f34473893f00ce176a062c33f206a3f64018834103ba0ccc86186ad1b6236d4184896914ca221c448884d0fce0bbc0068131018a04d4a5e810b021a20522d0c6dd281e34ca2c4cfe11ffe40ac35c901c8afb0dc44f8456b827a2f322aecfaf290a11da299c35d214a00cc7f7452b8cd20af2289c59f0e9e15743b641c9813616b420a860b039206fc0188e4b1aee24c463187a3110e042c9848d170cd21a4448a81fd0256017426044d99212251a265c3252b6112de47486b107cd12ce197812d0d5a4bca170c2e113850606003818086d316bc1b444918b5a4d22151c20b05450dde32e837685831e4c160448b870e1cc20d8c1b116591066327857c84d3106413441b58b0a06d221dd6390995008e21d802288ab082c6b7444da78e1a6221cc04d0eb110261848a8c87ab4c5c22643d1893a1e1424b437d8ec230245ec83dd16b9030e34180c320da074c86d411b9172046a1bbc14100390d7601a803f1fb90d161a2917f0b4e45a21a2c5a90b6a4a2a173d14b2cda48aa0eed10f06ee42bc1738fe306ba43ec1be91170b5a11bc22b8931222a440444385d100c2224c222844306fa445c1ae90fb0b5a24c4445890111221f6c4438037082a378c6ef95590daa02240ee86890d0e1bdc075822502ee0f443048d95068a1d040d2871b274d0f461be911706ba43ec20a8ddf098a0a6485f860b03490dfe2d3885486fb0a9c857837786ba59b487d436f8a4620421b4c09d0e2e246c30486550a860f3a1aec463221d0d1614c90be86371a141838e7c86230b4c037420780c200d429992d9162252fc1038225103e1ea4b1e96d2860f23e4447956c85cf11c4887426d84da1b22171d06b03aa436216dc96105b50ac6a42837a852b0d145d2418383060df2148c60b0eae392a141caff17d20e4c61b427ba3f21d448fa40b5816a14343c883fb0f120fe47ab812101aa0aa43b3824996623bc205ac27b0d0a14343c8878901760a9415487690a16097c1d080ad016a570c1848d81104624041418fb91dfa0924a4c8fb2816b0fec1fe83f90cc20d2436280b485070d7412885d32c1109ee128825d07fa0fe423a850b07520dea124cad71f65091e035801c848b36cc91492230ea2489a118c7a30f620f9a117d60705a6287210bc72305ce5452109c12d0323075c37f418f831e3f9c8a7914916ca446a0c7c4b32cda400c44f919e82474884933870d24d5046e15482d5023611a4025411b800e191c16885b700d60b54153829d26f2070c08d8acb08de4c449ea8661178e294a08dc06b08de049a07ac5b10db902e609795fc80d717fc03540b7895a0c6a035c06b01ea049422f923481230c4c41b408f807633c2035c0b901ea04948d080b7054e01ac07a811d011e0244040811b207e417416a82d1053a001c833905701fa0ebc1898bf515da2fac5e48217044e06441a3887d0296552208dc06b01ea04948f580b7053a03d409291c101ea049491083af000e01ac07a81251daa023c04882cd05a203f45da83f7023502de23580b6823703d408e808105aa2fd45da8aed17d60ac410b8227032221f4440880103fa063c0e2814b04622d2a05bc0f5023a0494835812501ea048c08d808f012211d40848213048e02dc0008095013a00b41178a11268622443f380c7048a04ec91081d321b10916b098ece845f03d435040b7821202da109c109042602de05b922a8427026c8e0406b88be01aa05bca112a2501ae03580f5023a04940478091042641ac91f811b024602dc0849237013a0a648a5803b2bba1c5a05bc2492c2602dc59f4213853a01ae1098475024a047407a80b905b218b4153914b234248d4835923d238216a401d806b01364b642b5881f10420acc449882b11e64d94b2585131cfa548c42f82e28427047407a8213021211d4092923f20d648f48e085a3045e1e74a68422f807a00e491590d906720152109c0f5023a049423a8109229641ac91e860d238106ceb20861c817309ec08e808f024659f408d82cd290e17b42c7858d0b0a569c16895a9048a03d404880b91e860ab40d98b2f0c2208c410991e9062227b418342138c5a08ba0d9c245028606cc10988c8817311ac0928123023a0b34ad38091290e17b404787712c060c2413d811b05a256a407a8283036602e414882a7096e5a9c67d429189725a9c9104283824a047416695a70122521c2f6808f0ee2580c16880f505060a9c148823106961bac62e429181ea04740928123059a521c13d8faf05060a9c2c6808f2cfa024412295a70bda256426c87712c060b449d181ef0ede317213dc123059a521cad395a90236023c048829926c608641bb827b05072cec1a3427b824a)) (q (ReplayFast.packedGroup 6 0x82c341416d9e2611bc886413580362f7c789846f00ad03ce2378f1c80cf0fd437c8f3080b71d4c2d586ad075e182c18e813110a223f448c92f10c6a1b5c31385f5001e0b1a00dc2a502da016c0338197006603cc184801b0b561d4c63b864b026a075c14c905a8037006c0b6805b00ce0a9c1a0833f0ede1d9c0f882390eaa2e6211cc05b01e6019c0b6819700660c2409682a70ece05743f9884d063a0ebc14c91e282db016c0338197006603cc096801b054e0d04184816d054a42540e98241056e08e427e876f25964b240ae89870fe614846504239a12a074c11c929a856f0d04153816d08de4b12120c2a5067e07c211cc4df0dfd05b6152801b00b6019c0cb803301e60a9c1a0833f0ede176c0f8816d0d8a42420c4c189030a4e9a02dc05b068208e4152907684730d0402d823924b20a9c93e85ad00ce03cc0968309096249da11cc34100b6118c935405b876e0c2403380f3032e0adc11c82a70666016c1a0833f01761dbc1209252876f0c2403380f3032e0adc11c833300b60754929433384720adc07982a700ce495c495927484730a9c11c846324d108e623185ab056e02ec0338197006603cc19f830904721ac493242b7854e0adc1529074856f0adc1529070856f118c0798067032e0c249d8805b8d5a00cc4b48efb0b561ab40198389265e59dc3a4873f110e016c44442878b5a1f4a120c1f10de1065e15383b7032e40541a0902b01e6019c199833f061240940eb87550b12090414f8fcf026a169481484652041090615383b7202a0d0481580f300ce0c241208ffa832f03cc1db806706820cfc1848197202e16ac8088751054a3f1c7e280390c95065e00d83b7054e0d0419f8197054a1d4c3b78fc503e22e6213dc041071109061d78758832f019c00d83b7054e0d0419f82a51fa2074c3b7902703e205b63ab8b98826b00e40e9864a8023004427340f386660d04143801b054e1dbc079827b182d03ce15383410ede0ccc143801b01e6190490a40f386660d0414382a70ede006c033833f0eaa075c4e98b9880370c2403389950daa1a341538341080a04d400d9423111a242444589010b85006e1c3830900ce0edc4ca86d50d1a0a9c1a08405026a03cc02083331d2a47dc748816d0af61aa435391f50ea2006c3b794110f521a1c8f988e709ca235c56096c7186105b619983870612019c1db89950daa1a341538341080a04d407991f72846221c8f9841508ae47c42e887410e6103cea11888d121222443fe8887109a222402086ad07da25a477d86ad01ea1cfcadf87a1109a1aec37c816d02ea1ae410e831d03420fb420a805b202603cc0cb83bd0ffe1c9c3a0405b8d7205b410e884d063a068435d86ad025a0904020841501e60ef4305881d00b6193c2e682b480b7016c04f87bc81e71be41fa8175025a0904020841510ce21a4432885b125207f44778ef5266603cc2e686870c0a0adc338413586120d041998067054e0edc34684250daa04d48fc86b9082a01044ca84052846221c7828f01202a04b4426831d067e28d410e8185111a242435680f52b7e1e8436581a12b3624f4594893b0982016c0fe4135932a0a9c1a0868d080a019ca11888d121222443fe8887109a1b541db833306120fb490c8fff026a075c90a4135a846223448488910ffa221c42683ed00824cac9099215083e04a43aa81352d861a9429084fa8d1b1b544ca83b7054e019c199834106121d3c346843109be495c80e92050eaa075c3b6468d88621b543a787510b56019c4ca83b7054e0ccc1a0833f06120a94364868d0c96480c3c391ee8e9f0a943a7806706661e143c781d30f3a118c830806703a61b54184829912e241623cec33f1b551e3e21892528f0b0a9c3b380668e9f10c43a74759953a0c723a7c2a72526019c1db868d06661d6490046d5854e019c1998341050e1e140198431054a1d3c92c929b20fa074c36a47878eae1dbc25e84bb03e2139427184dd08f22aa45d68ba9173e1a1c34495348e9f0a941538341132a10c426f806706660a1c09683b706121d3c36486fe8e9f0a94033878500660ccc1a08287054e4244965874f0d8a49da3c2c341076e0a9c815901706660a1c03382a51fa200e40e995cb05323ff23b8c75124c91db6019864a8ecf1d9c0eb81d3211d1d9e83a81d524e91d6e0eb92888eb3494c83d95cb05324742362d5cb0d891d3e2ed92768e630a648db47278b9a568a391c0bd0106004a378c75116b91b56ae5829923a51b2e15286c983aa075c346906f20ee41d44e3905e8d8b0a648f246b18ea2192a350c6a103ae075483946a1917649ca346c0390d191a663a98639160a1b62346c03300823f22341cf0d05ad196611981e88c9f35c449793328c5312f425d84dd0c5118462d585b124ad0ede15283b7054e11c423584bc8c1b41e40e9924e8bd71374aa945db83ae074c84845c38ea616ac4e045a1825a00e40e995cf2a2e05721f6c5b1025a1ab46f043b7867e11c415283b583e208e45a7409380d6024a1c4c38907e104d62d283b480cf0a9419f813500ce0a9c7f0903b006243bc19990d1068207741848299217a0ebc889875503b2391c3f183ea876b1d542d0413580ce0cfc23882a72219019e1a0833f03ba0c240338753026a0ed41db85ab0dba503c53243b7867e0eda1dac33f076a0ede152834103ba) (q (ReplayFast.packedGroup 6 0x4f5c02a801505610c2e949883723150b8616c86cd0296083216fc0651aea00946e042c783ae2d1a161c0652c82509405b414d8bda0532160c24517b109de3c582de84bf08749a3421980ca0cd409f82c11e260adc12f836d053a0a6c1618277058e070c1d2880307820efc51282ab0ed20864a5596a50b76134426684b913fa186a163c0650d2a1e5428342c3866a532434e840f038628fc16b425f866a097c20783a2856f10341d5427780ca0a2c1618dd284bf2c6417086950385094e24489bc84a3137425e424980020a2211cc32b007e21ba0a7c01b029e096a106c34f00360d2a086c01b28bd031633b955315c90276062808fa1ce023c2388fd8811f023c87785ad047240d4498888b120222443f38887261e224c01b8db11b6a08348728609013a3b4c79384911b2a121429480eb0cce04343d1854303461c740ef8809101a229446187cd11ce244443594390a2e56d4348420d811e43bc2d68239206a24c4445890111221f9c4438893261259b484f803708f208348588299216e345c9a08cf10e160abc074866902fe1e8c7d782bd21c64e3c120cecb2bb10836873820d08de43b2106c08f21de16b44988887105659b484f94f51d4643541a9820c847359b4152909e841b006c1d3408f841a43b4153909f04723f6430b88270fca0aa481a829d216e023c084801c8473439c23382a7213e0aa481a803b041a43b42d492d9104e223c6d390e0841b11bc8734205863e0c2c190909a83d310041be419780d659ca0b6c3991f4902d61fb827680cb01940cb84c3016a05b41fd8205041a0fe40f68248832f0aa4032c16d032e0204589816d032e02049c680650f321e2400e84690d45065e0b680651a6a01ac236819700d63d5a0cbc01d149905b62318064815b1be42ee40918b4e542a032c25f032e0194048964f015a012c16a801c815b0aa46f98edd1ad2010c2408827111e362a048c2a700cb065c12f806501223bf47d980ad054a0a646df8d8d1d02387475840ad84be59b470f40918122019412f825104ba0fec1ff83f903d229ac05d82ad2c2250b41bd816d015a0b5c322810906fe34446918d310bde094a056c5a7015a34ccb3688911bee367470387e7042b02746a040ad9a22348c68580ad1a6107a61fe83f91b7e07a400d83a283d30a641528239053207a468f821502120dfa0f4c2510af2346469181e91a3505b61288d470af23b7a048c065032e097c04893a31b7e062c0b641e9875e09020b6c299054a05b47408d8d1dfa3ecc6ea8eb1007a5a620b6c205041a0a940f482990b4e08e401e816d058e3c0c15b81251de10b1e1fd83f9058e36a475a81d30c9a1cf459842c7875e090476f96991b59090612883fb07fa0f1211cc25107f60ff46b68d651ac235a41aa83af17b505b612883fd1cca39746d28e6106aa074c5a4409184be090412f806514d60ffc1fd80bb055a584404884bb02d902b60e9865481230fec32280ad1c463c0c0488eb4815b0fe403783fb0c8a02b47608df708963a4a056c3fb0c8a0fe403785ef007a20dc70386091c961d5c70c4065832e097c128806507420b1c0568bdd008608e2163c7890f221da41fd82a5053235b46b28d911b2e575c6b04239816a35b46c68d651b22365c156832d0ba61ab413e8a812c35019612f83fb07fe08e4b08829900ca388c7df970b1e05019612f803d2cda381c6fb8e290c120192120d66d1bed08e60cb825f080a1e243c8876904720b1c120964f1dbd0b1e01e83ff07f20b1c7328e890ea60ccc16b8685135618e2199c3fd07f217fc4ee8e60858f00f415b8109024a352ca6842b78c1600f41ff83f905ae1a146bb423981760ab412f8197080a1e243c8876904720adc01e83fb07f208547408fb91dfa1d4c32681bd1661085601e825104ba1e6410a83f91e661a1434142b7880a1e243c8876907f60fe47818e8501362cc40de85288473101412881090472017c15b89171f650ade01e837f1d023ee46878efc832f11bc0cb4239807a34646a38d010b5a53420cbd42d032e094412e83ff07f208e416b824388ea0dea120c3f900dd08e623a938c832f02ec05a82a517b905b61fc869b2d4d04d600d80548173006c21580192c81005e00d805517be005c09a8f1303e202e4949925725361dbc255875516e102e600d8055002e2f7c78981f124ae05b409a93d7002a16f40538197240a0c545a34017826a006c9eb802f00322f7ca2680171f9e0a647fd9015204a026c72385290fba15b42d89309051240ac1d683af2c823ffa00bc45d00364f5c00a8019002e267c8d995c7082a05b409a802f17be01542de8299032e5324076840105a60b2c207840d0c02070cb46855b0b9602dc1d693ad09f655dc25f82390482425495491e72592110c11f809b01710906997832f19b6224211cd27d20ea18448e681a9813614a2076c01b0755005e00d94c908de04d45ef8055289a17cc11b8b132d1a0eac20780170d9a28540d484bd17262a945cb877b1729005e11b801b17be05b409a82390ede16f4300801b17be11bca268b1327ae00540538243074a0eac207851903860a6409a801700aa3c4c12083a72afe082410883c70e5212f424d857116d214a407685b124d5090632c863f1b8908de00d82368473418c35c9094832f006c9eb801905820a64b2089632992563c5bc93d509da) (ReplayFast.packedGroup 6 0x122223fc2a708fd03ce42580f289130a4481990db08fe435406187570c9a0a6485a448583e22d3a23fc473213a59b486b4291a1b611cc86b82a921ba0a9414d909d21aa42d4021829088e7118c86c42ab8eca0aaa073c38701ce0a94b1c8a3288db001c37286ed0ce5119e95e8753257d119657f839b1811116e34e838710161a7c34b84691b725a1a115c22b1aad107e000841e88b300d4b3a444f915e15da225c03f11c2209c3fd881f115e0cc4adb93250a864caa220caad05a2294a21fcdf5087e2d341eb8bea887f0f7426743c5a67231ba19ec33729910b8e171923a816b0f1405a81f1067a0e821e2c6bf04661edc9bf8b79066e535418240b58d1e19144da86bf016a0f1411983a18756038a05ac33701c5000e00180b480cf000c0334189800606220e4c0030391059600181648293000c0a4435580064c4a18cc0031ae10ad600182b4861b000cad14261800623aa0fec003102d075600181fc82c7000c3e641258006204a090c0030efd03ce00188fa8183000c47640a18006239a027c0bb0e99004e2dc83a10b3d000e001804f1e8a004c2318f0e8027000c02780132cda380a027c01308ae383c050966d1e39004e15280c08007000c009804f01e611c469c40f3800602840098f2301820a9470a83550895004e27f8012809f004c22780038142000c00983192dae22c444a80031e3a03cc23881208007000c4438893115e5b5c09240038aaa155c02784f309e2000c2b79342809f22c444a804f024b39640b1844b024a3432027c8b1112a112c02781d51a6e11bc6a241d5809e058e23884751f11030621f844102c6075422c843f061a007406041d588b2154c00e80c11725058e0b185570aa632d20b1c1630c5a109413084ba818304940608ddb03aa3eb222cc12503e109862aa85570aa6098465a848719a910fe21f81251b9110fe009843f089f13fc7bd443fadae22cc46780c10aaa154c2a48f82863314346dd416382c6155c2a9826109ba32d2186c5590aa613745ce41638026142478e41258a1a004a090ce5908963512060c013018214346a940c18026030444388af0241030600980c1116a0486b6b84ff1b0503060508d73008210bc6c988251ab216d437440a18a12004a027c44f1bad004e00984630631004e0928013006e02840098125006e119c152804f061a5c2c77d40a1861a16c49a1888d11a203042aa855308ca151c3aa8f04809f03041868e1b08ca3892009c1210632004c060830d0aaa154c6b98f351e521d44b6a8f15015e1294050881f119a152c0de851f01c236ec02784588143224c18c812508960282092c31908da049409080070632030423f8fad1a7e116c6e882a51c36010c21f8f6b015e147c0f281e702c60d2a22dc319061a010422d8f4d1cc611cc7d3447f824a11fc152831908e2344a23fc31901820c34021846508e23522092c30d002603046c98d8913fe119c02096dc824311fc0908013024a0c62090c121063111fe18c801308fe1212232c5b108c911fe01b847f063112160908d7288ff0484233c30d0b62004c0608d931b12119633c96da88b323846fe443f88fe22742174319861a03047c780131afe3e0c21f8f1d2db62344446956d063110fe186846908d63e242aa85571a6e13f42288f7b112e3d1218cc2a51c1d004e009830d01823e3c21f8f7b1f061d442328f1d08b20c641978ef286331d442a9831911a2240c46989210ca2252221fc9ff1f05004e060801308c63cd423784671f69004e231846f061a15642ab80131e5e00f422b842f1ea6221c4458893120210fc2b989451f4d004e233801308db11c4694401388da004c30b8dfc88db207c4498e590143115c787401380620c342d585590aae115c78784171cb21744050806111363b1c420829900363ba473595cf047e182c04d95cd1d36154400983ad0d4a04a4182446788ae0c3401e80c108ce398c7ac4467807a10bc443888d1126234472c96db1e9904960928d0688cb15542a996a32dd111662828dc8889f4d4c72c40c1803a0aa418682a708820a740848d7f1cf2383c779809b0b660cb406081d91f0511062ac855309c2306a1aac893110e55b2186c30d1f820d541238d4c86ab11047158f9308b23d7c227835488b311947dd844108b238aa232c46f1f251166b298e5888835b64186cf9308ae3d7c1868d4d08e23e4a186c30d1c5636642ac855700c2110444988871f2600c421784631e750c361868354889715642ab96d0861b3e4c18684651f750c361868f930ab2185c40f88931d96113c7af430d9a9a0c341aad66d1e750c362338f9285d70d5418682ea848719a4074862f0c62154c460894d285600c446b938f10c64ee42958dd92ba2017cad187dd034a149a062c45d08d20314121444387ae2e4221dc5af28ee4b6221cd4d30be20ffa1ddc1a10775107e74c8638880b301ca398c2e80cb01942be43ff80ca144a1fec065142902de03280b681e3019407843fb80ca327a1fcc06508710fb6032843a878b0194464414380ca050a1e0c0650c410efe03289f080f3019403c43bd80ca16721dbc0650b310e8e032855a8157019405543a180ca14921bfc0650a350dce032851886cb0194283434f80ca12b21a5c06508b10d0603283648277019409d42ab80ca0aaa19fc01d055902ce1b982bf01650cce03593f48563))))) (q (q (q (ReplayFast.packedGroup 6 0x142402541f9881e01ba0fbcd5f118a51f20fac93f2a1a0aea0f3c4dd09ad066e37580692c0e001c37686e50b3e11b416a86cd166e079c56c81f511b6235c46c88e31252230c48588830bba55843bb86f90bd2066c2058c0883372b6400386cd14721d743168b31048607e417e829303360bc44b2419b83f2540415182f1033611e42988be083eb2b642b441e796ae300c6188c1f07c21bdc11541e5925209820abc8bf0fde14740fd81f50221033665d8acb019a049a06ac3a502ad033e4a086c0804f12249354011802205a41d5401181aa142c2868501054a0b4c025852d0ede10040f394d5000e0794067834b07f2136c01380df02d201341d386fd03ee186413a80110b7e070c14d83c105e60f0c1d6880308120b6a1e1c99324ca45f48ed92ad065a12da179c99305e50f068f092c5257249ac95f92b30eae0dba1d1d0ad2132027484d90a3075e0a1a1b0c46111ad0d362ca870507810be6386918285471cdc4bc42778b5e4d02121c78104ed088e01b8f3280cb082403241338b0a04ca0fcc737074502d632980b48087010c22c41b5809a0a8a0d5c58f0369032e00380ca82931a240a441a783560f620bec007069903f600380fc8267163c3944069985e04cc03483c3186e2d6c0be8bf7034e07e4619822305a22afa111c71f03420f6c3d2945d19e6159ca1580bb0c5a2f5c99e827f11ae236413e84c083f30b4c0d3cc07026601a41e18c3703f22d6a0bec13300d20f0c61b8b5b02fa07e4603417d82fa2f0c09980690786286c50b82d1157e11fc1698c3282fb01a409982cb099d01a60998b5b034e090c603817d19be0a2c17c806927fa0f745eb9697127105f6121817d04460b5a121c1a70e5e575460a422385a2301c0be813316b6088c0d38243089a220446f836084870b441c38a33127255d4b4b87030e0211220d3cbf702662d6c0d0817d0c5630cc39e81a7180e0b4455f8c150bce1974aea8bd70e321cb41eb8c2905f207444a7945d24ea052c23c860901760f3c25d80551bf1069e0998b5b07a651d20bec13316b60b5455f82d3180e1ecc0be8bf707a61754a304133837a286c50b8405186e1e942618c3309160b441658abf178608b41fb80e90cd230544028c290a7e55f4460894d2bea55a446b87ed0062168c121938f11862fdc9dc852b034e1dd404d87ad00be058c09987c48917101461b8c070916108460a44c3982a0b4c6038405186e037cb1c848b89862f5a202c48b080a08cc3db82cb0e563052267cb5b180e30dc61783c303f1130e1ef94748983218c48582ad0296358c9e6801b05b2595a011c4eb004512163998484897f0b4c51744b99822305c4c9854519a22d3a259c7a71e3512c62c683c10a7912b62d985af2589023e192831f011d12ae8d6964b250111fe3f6942a88c319a418644358a6e14d41049538882f17f454a43fb87720a2c15643a385260f221b8c69500250c3e1878043007641e2187cc9b22d1034e069881c860708341d542ff86d2458203dc5d100f50b0649b88e0855702748f48325061e44d20fec4611a6505860fe88470575050e3b182aa823f07c47e28b4e81f70b2c14b833e81f3007416a89d481e31e0c3c587932aaa0e8a069c6f30e361b3c3d080a11ce102a61dc8cfa80ff010c2c0405b808200fc7b940518e760dca015c03f1f42022a014c0d308d612b402880f1000e03e415280d30a121144014850b015201fc3f881ed04660ea41d5816109b500a607c82a501a6142428589af0466103c014802b0596016a078c0d501a5016e078839f06d6016a07cc50908c611ac23f850b054a1444069846901f213f407d874312c1046617f86c7060503ee884923b256a407c95d896f257d034e15280d30a1611ac28482c081a703ec08e80d281f7014407080951aba0aa41ac800708a2142427e850b2d6a29e42358463130e03ea069c45108c6014423485090b7e047c08c800706a208340a180d305a203344d78a4707510b06231811709fa014407c846308d21144b3084b101c20aa404a80fb8956105a02dc05108a211a423185bf0152001c21a84fd01f21d2c684939501f6114423484630b7e508402d80f909fa001c21a8051015234249ca829b05820e041548a0885831d2c1c582a900560b0202dc0f909fa118c0038451086a014423485bf0152342415b80510b7e12cc1d3837100b653241fd405ba72a1d2c14d82a90056258402d44b380a216fc05480070966508451681ec89674e542df874b01f70a6cb3080fb0963042429c40fb803a016a054c1190152272a02dc74b01f6442493292bb257e476c02d920c893f103c3dd40fba4d2483c8ef910d258a12cc95840f98a16014422882a9054a001c2588119023e035406682d10a121dbc07d83ab148226bc1d480f9041903ee30e8351093e28cc07d44b1800e014425884b91aba13f453c44b9896213f427c44b1800e118c22880af06b21b6c4da846308a213f421a94a119da09d2255d265256a45f495f86ab095512b62859420882f4a948c592cb258e444c8129275082e0184196812f007e215a255c947124620a49d988e11fbd126e01f832b1e11124601c80331f8d0bce9328753257905866d082f302c112263b8926888ff142c5d043bf80364f5a078c3bf035e03c2239d06b238248fc636922a852311cc86b847f21ba16b41489033007a) (ReplayFast.packedGroup 6 0x50aa0acca7f05ad04f657f83df15d104e604e924f24d23bbc80691c920e2072433d41338022538a08dd22120d648fc9209239245600f43a986ab071103fe165840d076d0356573899b15350316239906b03a64882057c3150b41019e2d78a8280b7199c106405180b64282009c46f0a120144009801d0b150146237800700a2163c2ca811b0385014600e80ff0b721bbc0098509096a11d4028833700ce0e941bd86250d3a0d941bc834c80cf004c28484bd00a2120c2dc80ff0dde0cdc18480070b3e17842f280130a1212f425a80af0a1a11d44b687c3179e36e4141848f0f9e151424a405181fe16e437780130a1212f42868051054a0d1a028c0ff0b721bbc0098509096a001c028937d0b3e019c9be83870a1a004c536819a80cf1ee41cf834c80a3006c28482210b72004c0628509097a12d42fe85e50bbe13fc22e858d026603541cf83870d9a17cc24f837300a21c640d581af059601a406b862b02b2311c3bd806717c5035600383a901aa08442c94133ab0a11541e340ff8026142423a850d097a1bac5ef896d1b7212d4057847909fe031400385b90d9a17cc33f937d29564fe42f0813316f220ec16585910e321fd412980ff04060b642088387027a06dc0ed80690e321c4c49688df0272249c4318b570776054c58f41db83b61c4c496887703d62d5c0eb83d7123e32420f5c713125a237c09c41b7813a06dc0edc1db03d60f5c5538b6313362eaa0f5cc431932266c56341db992a0f5c5d341b7870e1c4c49688df02722d5c1eb8bf2827b2f5c389892d11be2f4c09cc7ab027104ce1d582d70f86051416440c580260364009846908de012c25e40a5a032063487a401388de04f4237845d014a554c00e84690b721b342f9800703d6097c009937d29560e940e185e10266134c78d83d104160b5c2c8941d0612266424a8af103b606dc608401388de004c06242138cd208363d4869083d711bc00380a50b720e1c06293f926fa1784099806904220e0c53340a588de11d422e80a503d6083410985ad0a1a14cc9a188910fb608540478836842b3fbc8ba817b2149084e10681eb014a11bc23a845d08d24a0480c916900c216bc71c850d21e90836237813c83d70294237801d08d24a349349571230204f615293a307690296237801d08ea11a412f80a503d6090c91b92210c1248ac01b85ad268622443f3813d054a4e8c8358215052104f691580370b5a4d0c4458901084618dc5e7873d0d0a0c24a0e40a588de007423480070a1a004c10683b5054a08dc10983ab081e11bc00e8007002616e423a850d27f20ed41528469041a08dc10983ab081a13fc29985ad26862234468888726fa172ca55845d06e60ff439e872f014a20dc09e833d05960b0a052c8930a663fbc852917522fa456c8bc912122f656cc0eb80a50a99084e2d68309066e20dc852917d22b6084c89d4237a1ea45a494292890936493a009c50d08ea11a423786850d2a1a742fe80130c0608dc299826122d209ac1848c8c84d71a5434e83fd29a60d02130c50d08ea11bc2998d7684bf11a4237923f251a14348868017230255b444888291b0e49a2121c46908de48ac01b863d238216b4498888b048641ac15293811132452a121c7ad244108361d2850d27020ed20f5c46f200907a62db876e83831be41c985dc832f1dcc3bc8690831f13f48bd416ba51646b428a901882d3112c841414395422aec2a28ac082371a741b840b7881a02da08ac2e3169d03e63db823301f1035e57d8c2d01ae30d408d953f11b624a4400811500d21e945098a0f2b722f5430f8bf5046a2f9437c937b0726090c1708710822b046c06b8c35022a30120a0c4312de1046e5ac811b17aa05a45368c12823730b40348afb01ae30d4369898f18410456a598c2c81af2bec6098115185a179cb7d80d6822b179c07183ab081a1edc07cc2cb0e55035e0348b2b0719033638b86172581030e00a801f04d61f0a054c6670f5e54d2053c59505f60a5a00ec04b003901d625780288097029c02581410c92196c06c82d1000e065c15380a9159601ac218807481530504272806b014e5b9c4fa4075821224e40c7404b80960b5420c837701f201d432f82d129920ea410687bb13f1012e16a804a814f029c05482d1023502a605382d500ea0fba053c37705aa029c32483ee814f0ddc05482d5283a0ddc16a841301b202a405382a70c3a01ac23780d701b20ddc054843105a228cc0618cfb03d22d9a054c46f0b6e01ac14e82d50152578432382a7000e03340a18351069204fc0e193790552049c9888acb14b9033600387830bc2004c0e040a9855201ac2379311024e564c00382a7059a0b44184846908ba16dc2f9829d05aa18b405486cd03860e949bc84b31596143449c8d0319f607ac1a380c305b203349d68b30819b0b5414a8add05021ea45b08735022a1a2c63d40a9800e0a9c1688351019a24e405440cd88de16dc03582d502d60e949bc80cc81530c24234846f054e2f3a053c0a700d611bcb4540a7800e0ddc234845d00d611bc09385b705aa14341ec80630a02029c16882a7038652ac1d28a3307de1eec2598acb09de09bcac280a881eb1ab418b875301e9053e00d814f002a26ca129c25319d9090e1c9825e8457460441b928c83db0e6403441af846606bc3e0801103d907ee1cd80688097)) (q (ReplayFast.packedGroup 6 0x1ac02581930212443481c90b907963f72062c0c5052102be01e8806814f0104a1188910fce33c483840a5892e12642c38150814700743b7409f8a425abc4d4854116b9024e5788153169d023629680131f1901f614c825b166203f40be83c90202056203dc95708cd01de39f835480e3168c8c040478a16000201cd0211526403201ac59f069e0c0a015c0a718920c12007c36b081a103c214400180564a3401c8035251600048e791690536493c83c8717103e209c41587e5001e0abc15f8071235a174c132800900b206dc022c0470125003e00091cf053600ac25e803922d200048e7829b20f2493c01a928b008a003c67e40458002473c03d92852c220eb4015928d007245a414d90790e2e208c480924f0476011431c856100ee07645dc847f182101de084802b251a00e48b48001239e0a6c83c8717104a21c492780772d660fa2022c02b008a4a3203dc02b251a00e48b48001239e0a6c83c8369251101c601a800100e2473a03bc0390002473c14d830f22d200d4945848110462404342924f00564a343eb928880e30abc15f816a806b11d401c807b0bca46b480c85e3164e172c8b4803500564a34009928f0b66000463a924f065a1d4c03885f300d201dc06b407b807245a4009928f203200ac946924f0ea60cb40388601007245a400091cf00564a349278013251e0cb43a993b300e2207c41585b30be6035c034807700f60b2c15f91ad00be0234131835307260ea4915407b80264a3c927875303d22f1203bc669042624349c782b92772227a038c6851bb900ae000829d239d003e0ec92888003000400e928c800300e48b4860b00ee493c007922b063e00ac94780132516183c40f9309051200049448757087500ae30585af03864c24144800104aa314c411400f801e40640e4811d249e00ac0089429066a0d0c8fe8c77251d003e927803922d201dc01a85af014648ac96c881f261223a4038860b050a19a4144809f012a003c004882510e221344158893005601ec83c804d1e320c7c11880af23fa04fc05280f30aea099c8d6817f057a01f49c78241250103ce01c9169006a16bc96c88251212207c415804d04762074079928b0026251c94740f38a7617448d6807d250102961a992e7014902be18f8289013e0034004828515aa0ba417583570d6a03cc15e40a5807245a401a85af25b22094484815e814700e48b480350056182c2d7924f01460c2419a834304aa47f49478131103d028e01581eb005601ec83c924f0022013401c9169006a182c46a832d103e04c42af91fc80f700e48b4803500ee5734984881f0c2e4a2c009928f11aa493a038c03922d200d4305867d008b493c3ab9288805701dc305803922d216bc87a803f008a00ac9158325014a095440f930905120034265402ba1ea01c49458045203200e48b4861700ee182c40f93090512002414280a32b9a16bc927832b00562c440c2816480e30e1c03b860b007245a42d785f300264a3c19888e1103e2094411930910e22404142924f0ea6526411c83e70cd2072c20e4045807245a487a803f00ee182c2d78071070e493c1958255103e209c412882326121fec438890105120a1400682af008a17cc009828d251e46b43a994991b86057415983e7043a1072022c077007245a401f85af249e0cac12a881f2612573483c80450c160a14144800f001223a44158893070e4a2c09b91ad0566174c29d874100f601cc049407b8df64a2c01c9169007e3c64940807b12264d943ef87a92a4e229c454885b02421ad4a914071807245a487a803f00ee182c2d7922b064a095440f93092b9a0a2483c8009001a025403880132516493c87a875b007245a487a803f064a09544128871103e20ac0aa83e504160e3c29d91ac80e3001c022803922d243d401f922b064a095440f884d10564a3c057831d250e47f40a3802d00e601c4255835303e502be01c9169251e43d44708825121248ac19380ae82bf493c947803922d2140494496eb250d01de01c9169041a4a3c0af922b064e01dc41189010c164d44927415f8406076c83c815f027e0cd4099415fa1ea08349478203075a085494395e500d20d4c01c9169041a4a3c47088231202182c10183ad042a4a1c99b924f29321ea41d9881f109a57940d591ad1bf640644158f1902be55142eb86f506a9085601c916911c2209448485c7249d057e01c9169041a4a3c470881f109a20ac10183ad035646b42e98ea302be40649438dfb266d083610183ad007245a42d780130c8a1afc94590f5007e0834915833711960c1418091ad003200841a992d9103e20ac75180932031083601c916904060eb432290f500264a2c1ad88231202493c10683db18dd083610183ad0c8a43d401c9169064a16bca2584ff250d082e09b80a4840747f41d7924e839300e40e441eb8a1a4a3a0edc03901760726316970c815f24cc53a80a508ea1e5a01cc2a5054e0a6483c928d249e473c0e490f500721834057928f273e1d4c32640af815e47f419d86bf0b8a0a940e490f50c1a41e401c8299239e0a9c9468dd9075a571418240af854a072487a90790532473c92782a7015e4a320e4d3a3251e0a9c9468299239e182c92782a520f231dc8fe857f075a573498481c391fa4d420dbcd4121e906ae1a9836b0d7647f203dd28100f64a2a0cdd4592a66) (q (ReplayFast.packedGroup 6 0x474532888b12024d0414c846b000235dc2b9955923b9005600b801b002a0b3c3428005005e0154000837b053200f47d78d770c1647744d291d4805f0b3c00a802f1f5e11441bd402f805e005400b8299238248f400d8685246a17443be402f802a005c00d82cf000a00bc14c900d24ce472401885a300d208fc04d860b02460cec9d184ff23e60274931812d031a106c35b951b23523ebc92d8061032900be16980170332005400e8a4b14fe039c598956b1271006e00a8017003a292c53f82cf05aa48fc169829924d2477c00d803504b2066412b8069139e0cec9d1920f079200bc03e403580aa1b4200dc01d002e0054934923f003656bc96289cf1371006e00a8017003a48fc00d89cf00d1006e00b80150532007453f82d5149648fc1698199003655548ef926906764e8c907802f99620ebc1c0839080370964024926900d201f46f589ce802b0b4c0378005003a005400b829923be026c9348a7f005e4d6416992c1026a000408e801b0d0a40842948223037a46d41dc814f079100be00e8015026a000408e80052746015c14c81a923bd005600b81350002001401e82cf0d0a00bc215818b0532005452a800123ba3fe4111855d232d00be00281350002007408e803d0d0a0a640dc91e123924d0c99c933e802f17cc2de8013000e007434285fd0072005c09a8f13077e00040178d770c061a5434e82d3006900e6167847505620a6423480130b7a17f41678475193a00e4003837b27b20bd420b82d3003a031464b845b166204e201cc4750bfa16f4009801d000a4f9c19c830905a632740be84690a02000401e811b08b600e4598926b2716498a01cc01d0d0a116c2328b310072184c934404ba68a012c412857b09b100160668005054e0a6484490590c1641c4835805f018e029481c93a3211626fc63b875306461b648308919124215fc984888f075a09241f840a5a0e2052c0638425210a12f424240058036017c84380c7053241648388005075a02dc84080b907aa02940a785870b2a189482a810d1d3e3f2c1a981fc817300740638425097902de00e908900be421c063828711d21d4c41f908b111e062c6998fca814b0a649d68009003600741ea814f014a127436f8a5725ba38349b5878d016e0b5a002c0c700be421c2d3800501b2422c9d180b92072418409683150859036600e90890c1608fc00d80c700be421c2d3841518ee41840a793370afe415484190390ba61aac2c185c680bf031c02f801d1e26004c00b903921160a6483890590ea6182c251405f81fa41ac02f903901b23f2c079857b20e2031c12390890ea6128a079c329018e0104123908912d2421206cc0c720d6017c81c80d908ba41fa06cc5b11ec605ea02fc0132116031c23a8fcb006e017c9f390710672418406c8921111e0fc206cc0c701ea083c844405f818e11d47e58037000a415402f80d92ca2224206cc475018e004c8458fcb006e0fc2002c0cd018e109406c8005003a006cb10908b097a1dbc4fe400580d241ac1cc839301b2033406393a3211626fc9f38339003a41c48309089000a03d206cc0c7210a109400e84bd090a41c2066d0472cda031e83c850b20f240e428490792116031c8238469210e11ac7e584fd210625bc09a906a818f422c83c850b207241e427e8169210902be0978d7b0dfd029e1fb8160811b44c441b91d081130aac102829106560c548994087a2124afc8be92b50b660b02035c17102e61f22025c75300cd003601480008017443495b844b25790026005800900d6064c152804b1fdd002e004819300160004152800d2dce1174b368193021244845b2917e801b0024152800b001a064c025c00b012d00360c9804b00020474084917500c20b92005c00901b200a2004c06b0096064c08482cd010e029c004910d1fba16bc44f8b11216601847d790fc8013023422880a7032601ac00680870a660b340258109001240847e58717104e1f944a5901e8013012c0c98109001212b496c8b112652207c005805900c22c9c0c6884d246a4a8c139836b06620d4c35992088013064c0258109002602bc41387d901120024030929f20fe4a842d1827924b502be96c80cd1315029e046819300d6003404385330212411c85280a70faa1f8405740a780d6064c7f78109011201842289174811b064c035800d010e14cc0258109000202349a188910fce029c82390a5015f031c0e9915a814f064c04bd66d0001021e04383090a1a012c0c9800d0a1602341878001268608ac41b888d1116460c48489010b86456a043c04b032601ac006850b011a000416681272622021c2ae806b03260424b368fef1f524482043c37f00c500360c9800d0002142c0c9800d000210c41da400d8532029c0c9804b00d6047408480f327460034057907121123f2c253908a801b064c025806b023a04248e491df20b23fe48f08a65007a318c3a98887112222344458009001a025c04c8e4b109a1f9c4848901010e15ec3028607018e4cfc0de81cf2a5a46e418b86b30dae1ea415a40a78326012c035811d05320b44988810902960104530942311221f9c09081012846222c48088910fce010414c81930212029c678860b0e164d4439e876121162cc419d83c68243064c084908919e2477a08ec425273e16b42d38013258104068e48f6d20b103f6009908a81e7) (ReplayFast.packedGroup 6 0x22e07481a1033a07d2018c60b013600c404581950fa21f54984881d0f5a085c313416d88f202a20b5c4dd02b50036271800c82d30f6408441618fda1592010c8f1003200849c187c282bf007435e415b801a034a032c20100c9056600e883a82ab00748a14151810a1c8a0a7c30905ed051e0c684ca826b161c09a413189ba04c2057cff31fda3fc47f581d70a4602ba0a1d4352a95035606a8af88277143404440fd890e03f2092c84322f900be0179154815b3de446d892910b61eac1c9817506ce02b4170958882431e8437b81e502d903fe8bf82f92295023e1fb80e9024901fe03f808f229a0c848af408f86560c94911407fa1ee42a4047829080a3563c09040438616392c21d916c805701fc0218050800f001c0154009801203fa06ac00901a904e60048142826b001c2584131800e195a07dc00901f5049e00384da8247002419f4121800e10e208fc00905bd047600383fe8237001c513410d8012164a084c00714b1041e0048692820300244ec40fd800e29e207ac009058903ce0048cbe81cf00249e740e18012038206cc009020d034e00482d6819b00244b540c98012259a016c0070059031e0048aaa818b002455a40b980122aba05bc009154102960048ab2813f00245584097800e167a04ac009157501f60048a9a80f70024551407180122b02033c00909cd012e0048ace809300245664041813e30ac4d48c26807b04ec099401b8036007480a401b807a40240258fc70092006c80685a320220104250900b0c12019c03890170ea218ec47e8505261e35f48074071807a40242878067809602742488fc5201a00f480480410942402c3048fc7202238ec3ee87e7261e241c6be8945201e140c80b4041809600f4804850b023d00f6808804b1f8e007480a803d1fd2019c80b8ceb0081019e0258fc7003a405401e8fe90a1a3f146368040807b012c024801b007a209c4478d8b1f8d012e1528fe9201a01d4b369008809311bc806404185323fda01ec5a90c2e38047e3403b803a5ad201cc32b062a3f9201bd3d1296900d631780d2806711e40fb402f88c6456a00dd273005e0274019801b24a900be0199255005e007493c80370066495405d86a1006900de8399267006e01d492a4037854a00ba019c033003a49e2019d26700ea49cc933846b202600dc04e90730d4207c45a784a124c20bfc28484fd24f600cc9374037806e142c0179254806f0a94839801d24f24e8c285925524f6299444589010532472c73b9272806b31b401a4033806e00cc09786ab065206340ad87fb124225249394037826a489201ac2992395006e00d802facda458200dc2a7054a0a649d1927920e60f348e54017878a10ba00ac1b30111003601b80012cda007401d800d0026000400a86850036005c3a98de500925a7200bc00d0d0a456c04e8017053e010452a91c880370034342918303ba005c14f804114aa478200ac03d000a005400d8039005e00340098035003a1a14932917d257a012c95f403d807a142c006801300020a9401a8067120e20a41ce917c80cf007434280270c7100f600e92bd006b00d4000803788d2003201ac00d002600dc01a82a5003a009c3b78c1701be00742888bd905a6109434282212cda0b9c5989181230651a49fb8698806f00d4152800d003a1a140098311004e59b48c08fef006e379201dc049230100d60028015003600e4017801d001a004c0138685006a460c6ee92c4807300ec0188fee806b00bc00e800d0026009c00a8685007200d43f387e5120e209c336824d230100e600a8005003a1a140ec884312aa49a201ac02f003a005415682cf000a38ec064809500720eb401e915b087a00d201ec02f001a004c00e8685095a09544128ddd10e20fac9344039803a1a14463829722f24ac43018066806b0054002801d0d0a209448196e1267e4602017c01d002a0ab40068013006a1442006c00d009245fc933802f065a0cac961850d221500be006802f0092007496091dd0c1645fc3428d42805f0074167800d258201248bf85af053659b4002803b25b2208c480802f255e58441d6882510e2499c023910b0656074c1f587572575009e03d8026805f007400692c10d0a4d22006c071001a0014b36801d009200bc01c8e0110462404000803d0d0a4d0431c91db0ea214248f0400d801a01c4b368046801b003406f807d0be60b4c00e803900e200f434290b9013a182c6a18309149e0df2006c0712cda003203ec097003a01240178071007e4b6401c82d3104624042f9801d149e01c401e8049005e29fc16a868500fa09dc1ac84a90866472204bc09700e101f69a4827723ad00e614d803d007201c6024801d059e00bc342807111ea24043cd803d0d0a18e2038ce7d05ba45d47d7912080bf113c47e405791fa22bc2bb818e807b012400e803d230101261528014807b0124000824b003a011c01e910c8093092c024801d230200bc662801d236a1a1418382dc809300749509181005e0c6a01ec01d005e460401e8509258900f600e868511c218cc410800111e639f422892a0807300143428717104223cc2d785f90ae6341200dc475003500d608b8219171500be2d4807080370054002801d0d0a006c01e802f2cda46046bb85732ab100beb36917e803711ac0004015803a1a140028017003600542358001007a)))) (q (q (ReplayFast.packedGroup 6 0x2d340d083f3045a27bc4f9942b04fe517446b80bf017a0234047c001003502360858163030a04ac297408797f6021c6048a6d2d7602265c480e2810f2fec06f8069086210840f8804f14660eac0b386d3245256b45c04081803a02940338541180210c40078131010212ea03dc27d014a019c145807b176d02166018739014a019ca539481010305b45fe407f8bd605aa03dc6e32d8d01de3408105189620d203ac66b1e8e13a40bc406f83da013a035c72f2ba9017ea9f88d912164e1c46b88630a8a1c7c1ed85671ac6043c9e682e1009d01761cb83b0809f013c220405989ba0502027c04f17622f4c03389e113be022c574405787ee5b1c4cd88db11ae052449492f4809f0b2c52940479f021be41fa942b11b2242c46d892910b6200446b87af07260d9c855941903824ccc356812d010a17dc28a883310621fec484885302ba1b74177814928c50116317803f0f5e206c40c87db11460114aa68a8b01ca3aea022d42b11ba4bac46b88a5045a02fc7a8886b2c6e4d8201fc5f50cca57e201ac72d02b100a623c804e801719a42cb4005891a124c012400188d611c40008247000a002c25e4005800a019c037846b08e2000420a8af113ee03141658bb901163042002c45f08e200140ad955301022fec03380c518161ec44508c10800b00d41238471005253c45a780052d6a2182002c00524760764910403588d611c40148035247600fc0f88114807f091c91f850d24821d4460b40358002373c4308235061258e441b83b5169e011419981250afe060a014c46b08e20004005c2a52cda002c27f800b002600a41a2800108be1434b4e9343111a2344443889322fe429401a824722ea1744366917b025e03bc8be8059088a456c3cd81d70322153c4c784f4806b00a4000814b2d3a45d42e88090801700d40058000806b011c01f90a523064cbc4468909110e224c212841508ea45fc2d280671c1602ec07f87a90bea1c34383801d026e46042e491210d0e08f401a811704f659e407781f908be1aa402c80cb22ea0304222815700e1011e01f90a523064cbc4468909003a460408b86d90ea6456a01fc03f0a0245ea01fc2a923061aac22f9181007e11d48bf403fa2ea011c20a85d10436221c3a0930280531424005c50b001607741548075258a00a495f84a925660a948c1849b24d5002e152850b00ea00a4254800b261642948be91790b561d4402b9318801713f403a82a9001600a403a82a9095a12a426a805d007e1d4402f8609087611ac1ae405fa206112c955403f8476250c04392b51efe4ab4884824f0f52106c3558609007e207c201881d087617d437a807680bb499425482a900ba440c852910d220e1d444aa8523083d017625482a900ba4c2c8bc917b00be19b202ec03f0896255495b40318f5e268446e891125d6235c431938f11c6068c2a0822d07ee19a4074808f0a564ee4ae9895b2b4a56ac02e85d3013602fc2d1806b006101ce1cd81770c8655ccaf38406806752cc60d84dd02b651bc26b8033184d0036006817480db00340a14067801a035a032c00d093d01460068106808700343154039801a254a016c00d074900ae00680d2804b00340334019801a2d0a00bc00d19b100560068ce4801f0074b5a8017001e037402680db003a00541d58b7915e22d3c0a986750139005e05d82a5001e013406e80db004a598400a83ab0596005a00ac0bb054a003c02680dd01b6009400c96ad00561044165829b03fe4f5400a9661002d00aeb568a330522024c5f34025803a1cb43b796b5107613fc1d58a332b0a4ed40448be6802f003406b8bb1088223045e9400f801a01b400e873d0ede534cb5a86e70dc2004c01283ab074e0b2c3db8b79081a0474007805101b2005c223811e802f0034152810901a2111c033856a801f0e9c1d5840d05960e1c009829b001e3ebc0328271015600b4a6a850d01c21b3400e82a5086211dc7c6802b09fe12940218427002e00e403981bb2686224444588291202185c894870b22c501ce1958315227e44f40aa913906de449201cc09d00720e8c65340398626081c86340178056006c01c8fdb1fa63f8400b8fd480872f5c5a3810100e50096071801d0ede5ad414d82a50086007c01280d107b20604b2080891799010e00682a500da0074a6996b50ede004c07180e1053603d4286810d0e7a10c4015813b14660b2c5bc8faf2c824cdc23b8129094a09a4021801b00fe02340a280af03ae08ec5af8b6f00f62b4c0458b6c828b3f4c41b8fda811b0c8418f8fd280ff01fc27b4043827600ac0a2814700860c2c305808c828f00ac7c695bb028e20dc87c8de721e505167c6807f028a027418f8147a14e4264851836f215905160a3832122524574361836f22b104ee0158291170204ec1959127229245443058e4a82770b1c681410d965e02241c58291168e10c468181d7170103d600e876f0d9a5ad4a6987c300d203d40a2838b027601ce5e98f4717a101b600e876f002603bc09b807300da00343b786e70dc2563c02887b7021905363b796b52b59003600684be812f095c12c814d012d0366008855f02d102c605880d882eb034c15f80df0559050e66f80d2811719a407483f7045a4d2ca2189a71336050c46b88e3010602149c793b9127e182c04d806b034a022c4ae406b8632058c751806b1065) (q (ReplayFast.packedGroup 6 0x32007c0670036001c1139467110222ac5179475003a016c01f847900ce012c04a400984fa0a2c9dc8004800300245178007007601bc034800f009e00d4000815316aa2d4c0a98b571ef2235c43180e7003a3d1c1af86cd065e3a9c6904001800e00ec03780690086003c027801d0002027400b8ea7000e00ec03780690086013c00f83d716ae26445a9401f97de59a45f94017813a039c00e86cd2c7a2de45a983d717dd003e3db803b29e208cc00783a680230044608400f803a1d0c00780b50dc21b9ca6983ed023900464fd80168013179c00883ab0022001c027801b072a0e8400f8b5702a6002200fc007009e004400d83950742019c00f8153076202da00fc011000e013c00d83950011004607c800700222d5c0278153003a2de45f983d700020272008c01d16f203e400e8069000e01bcac794d30b2210c4008401985960012008c007009e019c0008011013a0b2c002801507ae027c4f589e700622fc200ac067016e26c44d6808a80230004027800701ce054c03a8b52800f0044165800680271fb4002401195e2004400d8af900262bfc09e94b308422b42009c06900362be403e8067007601740274011803651d457c4007800a2be4003898d1312019c03e803515ee00c456880f915e1001e0338af9000e001457f8af100fa26344c4801100262b44a9f805f0fda2bb2009c42115e1004657f806715f21ebc003801d002208cc40280df00b653040f78af716d62c7423c85d880232bfc033807d15f21ebc003898d13122b446ad854502c100260008290800f08b4114807c800b2f0401580c7045a019c4eb89db000a2d140348007009e00245e286d30a8a017cadc93ff07c64d545da8631006e2ee45df871b28da01140cd8bba80132b9c0028b4500ce1ebc01a8bbf134223649c38541000e013c2218bb900d62ed2003c01d000e5ad45e24007861201a40028b45018e08b4033854500be2ed411a8bb3008e2b9a002cae700d23de446d8929000a01bc0038bc5001e1d7a003c04f00d2539c5de400588422ee2000c00108ae001c03180070a16013c2868005054a013407980d10ac62e2a002c01d097a00743b78004800f142c00e8db90a1a1d0c002c027182d00060278015003a0064009850d00220f6428083ab056e0e9c03282cb00020824108836d06ea00f400282ad2b0a04d414b4001802600441d585010a1a006400a804f000200b40038005027e086401040058082114a000c01300220e9c15b83ab0a02018c285850d003200740008015009e16fc002858d0b1e1c0c003804108a604fc4cf8803026617c41568629003e4cea003c06307b2561407d804d036a002407e80f2800b142c00e850d0b920eac16583a70a02018c1ec804f2706001c2298385023601043c580050a69001e09f8007004304cc09140118026004416583aa8023004c015840f0466005400e8011055a00041d3816703de530433186230165007e26680248027005400c80130a160124015880b0f3e019c034801f00de28c403e882f15ce2be406a8aed045a4d2c3848360803f013c015850d25ae04fc40587810f0608cc00e80530a0203dc3b587450e2a12e400f827100f20bb412895310e9a00848b84053809e143496b82332a5626140d68e488027143402780150032012428582cb0036004c00e814b0b924b5c09f8055055a0734147828b0cc22dec0b78077072a09b4029407780ce51cc2038af880ab0a6c093811901e2030a009c01308de1442029c01b28ea2e0a025d4591835012602582cb0a02142c286801d009e4b5c2cd814f027e013415680530092261c06784350715014e3a689410c51012e285850d003a013c0158a33029e01341fd8b80803314340514015a9ca161c9d1805527ce0a9c15280530002052c23b814d003200942e084790096005412280ed081a0b2c01c806301620ef2025d4e50b0e1614152838714660e2c165803900c63324a9693832a6d00e607b87c12c5d006602982a7029a00049f3805508ee53942c393a309ba0064264803910c201261228c1680730a9402980ed081a069c1de81af0939006600093e700aa11dc26e807704d22bc4608801780ce27dc062808b1771005600a822f0072339a00ac01500f6005c0258cd716820894a479458802f02a403e89910091005600c80151322005a03dcb3319a62644667406d85962f1201fc4dd02bd008e33392f88037300c00d802317f600fc60485450a7e2d346008421010a28f201fc02317f60074040876f169a0224536402380ce0294a1588db117a01a4011847903362ff45778bfb007e01fa011cbfb00462d3400e805b81be1d32011c01b037a008c598843f0bce2fea01fc43714e5008e5fd8067014a01a403d803f275a3004a1588dd122227bc4f980230ef21c743908725032e061cab4402380ce0294034807b275a30044f989ef08fe2edca1588dd12224bac11687a9129e2e3423c81e717fa03ac33384c700b653ac23e847b0bee02fc0118bfe8037019c052822d00d21ea44f789f3010e2fac0368c01012250ac46b88d9270e024c5a681d10346078405f80bd0002006c77c808c81270294048808717d600ac116806929c252bc6048719006e2fec210804e8123021c5f5806d180200ac2a0853f169a53846044087810e2d345fd80910a8a0204604409180ce01a43d480a5010e) (ReplayFast.packedGroup 4 0x19c00d8bf31442000c08987e9002e058a001c3db01d219a41fb87a30106007c42488691276000c15e8021a66a149a00fc80f03aa0614087401b81d2019c33480e7275a09f400b80a6801303a45038a0b037a001c0738067034606740cf81a1184e2fccb7793ad001221249c787ef121a044408995a5017e06fc0e2808302a21ef404e8891103e54b45328717005d006607480670cd206f4073801d0082016460d8017003206840e38bf302221fa49d6938f0011006607483f7098a00a40b2401782ee307a009c2cb0019002e033805f003254fc46e891125d6235c9c785450f4619a4005895b2ba603a49dc95a5057a168c2e995cd107220b44798ea30bf60e4c37c8056801f001c073800d00ce304406289f713f654fc02f82cb00262fb2006c0070036089c0008067145e00340078c31012a282c5038b571abe0f8443e888110fe22f43f788ab122201a401986af192621ac9b080230c5e18c405e80bf0ba201840398c1e801f006c0fd801b044e019cb37888111be0ec400d8067044e1ec409c8564801b28bc00e801b0002001c033800f002e0254081866f01be0034387887d10f2216c9c780092e02555415681b105b20bc43c6825700a22f8c12e8362801b06b4a808f41003a0e1c0068a5e802f006c00382a100d10036b018d27012e))) (q (ReplayFast.packedGroup 3 0x57d4a2280090862002c02781e32a8202647c29252801708d405c80ad00d1002603386310c5e54fc46b80cd01921e8c1f18747009e028411a85cf017202b437d95188007003c03387a3037a001c073800d0002002c5058013000a19a407480190012005c613871d00062fcc00d8b17046a2f8c15a80688037019c0738a0b0e3a000c074866907ee281c3d1821f017a02fc047801b1012243449a81df0d2256949e693350312173c31787070d4e546200dc0e90cd20fdc9c788c302c64ee429881710c2a07d2001c0e90cd20fdc3d183db0006044c3f487eb271e218c186816312160af40b98020802f03a41fb8a0b01ce) (q (ReplayFast.packedGroup 2 0x5392000c00d00062d5c0048001000e01a400782cb1442002c03380050cd22fcc1f9804f0242307a007c2332a623042005c421182100260008008800700040018009986201c40338a1f1446001c006808b00d9000e0de800701ce00340008067001e000c04a81392a7e017c46c809f270e0b2c00283f70cd2) (ReplayFast.packedGroup 1 0x3800d003a0004009801108420022000c001000e003400182cb002a0012004c80501be29b4218805b007e18a401c82ad0b0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36070 : (runProg 6 (evenMask 217) (s36070,get4 s36070 0) p36070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z6817,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4232 u20 20) u84 84) u107 107),(R Z7593 u110 110),(R u79 Z743 79)⟩,⟨Z1606,(R (R Z5263 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2695 u84 84) u124 124),Z6198,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z141,Z3618,(R Z7009 u40 40),Z141⟩,⟨Z1038,(R (R Z4680 u107 107) u112 112),(R Z7734 u40 40),Z1038⟩,⟨(R Z1893 u38 38),(R Z5654 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),Z6338,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7144,(R u79 Z343 79)⟩,⟨Z1283,(R (R Z4957 u38 38) u76 76),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5942,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6525 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4038,(R Z7276 u40 40),(R u79 Z550 79)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨(R u49 Z2522 49),Z6078,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),(R (R Z6638 u40 40) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6867 u40 40),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4250 u20 20) u84 84),(R (R Z7636 u40 40) u94 94),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5300 u20 20) u84 84) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6224,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3666,Z7043,(R u1 Z207 1)⟩,⟨(R u86 Z1109 86),(R (R Z4751 u20 20) u84 84),(R Z7780 u40 40),(R u86 Z1109 86)⟩,⟨Z1951,(R Z5720 u38 38),Z1951,Z1951⟩,⟨(R u88 Z2905 88),Z6416,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u88 Z395 88),Z3848,(R Z7181 u40 40),(R u88 Z395 88)⟩,⟨Z1300,(R Z4999 u76 76),Z1300,Z1300⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨(R u63 Z3136 63),Z6546,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4100 u76 76) u107 107),(R Z7336 u40 40),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5184,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2541,Z6106,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z6670,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z6906 u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4426,(R Z7672 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5445 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R Z268 u22 22),Z3724,Z7095,(R Z268 u22 22)⟩,⟨(R u88 Z1158 88),(R (R Z4783 u20 20) u84 84),(R Z7830 u40 40),(R u88 Z1158 88)⟩,⟨Z1989,(R Z5810 u38 38),Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R Z6450 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7224,(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5053 u76 76) u112 112),Z1329,Z1329⟩,⟨Z2352,(R Z6016 u110 110),Z2352,Z2352⟩,⟨Z3183,Z6572,Z3183,Z3183⟩⟩,⟨⟨Z677,Z4158,(R Z7427 u40 40),Z677⟩,⟨Z1491,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6136,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,Z6711,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R Z6964 u40 40),(R u1 Z92 1)⟩,⟨Z935,Z4542,(R Z7709 u94 94),Z935⟩,⟨(R u100 Z1854 100),(R (R Z5553 u38 38) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2806,Z6302,Z2806,Z2806⟩⟩,⟨⟨Z295,Z3763,(R Z7118 u94 94),Z295⟩,⟨Z1247,(R Z4918 u76 76),Z1247,Z1247⟩,⟨(R u100 Z2063 100),(R Z5868 u124 124),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u106 Z2997 106),Z6488,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z491,(R Z3976 u76 76),(R Z7245 u94 94),Z491⟩,⟨Z1357,Z5094,Z1357,Z1357⟩,⟨(R (R Z2475 u40 40) u44 44),Z6042,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3203,Z6600,Z3203,Z3203⟩⟩,⟨⟨Z695,(R (R Z4199 u20 20) u84 84),(R Z7473 u40 40),Z695⟩,⟨Z1516,(R (R Z5242 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6166,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z6746,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z6829 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4238 u20 20) u84 84) u112 112),(R Z7598 u40 40),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z5267 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6204,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3633,(R Z7020 u40 40),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),(R Z4704 u124 124),(R (R Z7750 u40 40) u110 110),(R Z1048 u22 22)⟩,⟨Z1900,(R (R Z5676 u38 38) u112 112),Z1900,Z1900⟩,⟨Z2870,Z6346,Z2870,Z2870⟩⟩,⟨⟨Z353,Z3820,(R (R Z7154 u40 40) u110 110),Z353⟩,⟨Z1288,(R Z4968 u76 76),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5956,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3080,(R Z6530 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z576,(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7287 u110 110),Z576⟩,⟨Z1395,(R Z5144 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2527 113),(R Z6087 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z6643 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z6881,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4324,(R Z7642 u94 94),(R u15 Z765 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5305 u20 20) u84 84) u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6230,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7049 u110 110),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4767,Z7796,(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R u49 Z2917 49),Z6426,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z3860,(R Z7191 u94 94),Z406⟩,⟨Z1304,(R (R Z5010 u76 76) u124 124),Z1304,Z1304⟩,⟨Z2304,Z5991,Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R Z6555 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u76 76),(R (R Z7346 u40 40) u94 94),(R u79 Z645 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5189 u112 112),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z6692 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,Z6911,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4478 u38 38),Z7687,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),Z5510,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2789 86),Z6270,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3739,(R Z7100 u40 40),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R Z4850 u38 38),Z7842,Z1181⟩,⟨Z2007,(R Z5815 u38 38),Z2007,Z2007⟩,⟨(R u113 Z2958 113),Z6456,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3885,Z7228,Z455⟩,⟨(R Z1336 u94 94),(R (R Z5060 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6023,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3188,Z6580,Z3188,Z3188⟩⟩,⟨⟨Z682,Z4172,(R (R Z7437 u40 40) u94 94),Z682⟩,⟨(R Z1495 u94 94),(R (R Z5223 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2593,(R Z6143 u40 40),Z2593,Z2593⟩,⟨Z3325,Z6721,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z6972,(R u1 Z103 1)⟩,⟨Z943,(R (R Z4598 u38 38) u107 107),(R (R Z7716 u40 40) u94 94),Z943⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5558 u38 38),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7122 u94 94),(R u15 Z308 15)⟩,⟨Z1256,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1256,Z1256⟩,⟨Z2083,(R Z5872 u124 124),Z2083,Z2083⟩,⟨Z3009,(R Z6495 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3982 u20 20) u84 84),(R Z7250 u40 40),(R u106 Z504 106)⟩,⟨Z1366,(R Z5106 u38 38),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),Z6054,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3225 u94 94),(R Z6614 u110 110),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4206 u20 20) u84 84),(R Z7567 u94 94),(R Z718 u94 94)⟩,⟨(R Z1524 u22 22),(R (R Z5246 u20 20) u84 84),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2633 113),Z6172,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R Z6753 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R (R Z6835 u94 94) u110 110),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R Z4242 u20 20) u84 84),(R Z7617 u40 40),(R u79 Z751 79)⟩,⟨(R Z1655 u94 94),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2717 49),(R Z6208 u40 40),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3641,(R Z7033 u110 110),(R u100 Z180 100)⟩,⟨(R u86 Z1057 86),(R (R Z4716 u112 112) u124 124),(R Z7763 u110 110),(R u86 Z1057 86)⟩,⟨Z1907,(R Z5698 u112 112),Z1907,Z1907⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6405 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3829,(R Z7159 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R (R Z4977 u76 76) u124 124),Z1292,Z1292⟩,⟨(R (R u106 Z2187 106) u110 110),Z5962,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3094 u44 44),Z6536,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4064 u76 76),Z7291,(R Z587 u44 44)⟩,⟨Z1401,(R Z5160 u38 38),Z1401,Z1401⟩,⟨(R u113 Z2532 113),Z6094,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6650 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z6888,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4356 u112 112),Z7650,(R u79 Z786 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R (R Z5309 u20 20) u84 84) u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2764,Z6236,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R Z7057 u94 94),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4772 u20 20) u84 84),(R Z7801 u40 40),Z1141⟩,⟨Z1966,(R Z5791 u38 38),Z1966,Z1966⟩,⟨(R u49 Z2927 49),Z6438,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R Z7198 u110 110),(R u1 Z420 1)⟩,⟨Z1308,(R (R Z5028 u38 38) u76 76),Z1308,Z1308⟩,⟨Z2319,Z5998,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6560,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4123 u20 20) u84 84),(R Z7363 u40 40),(R u79 Z656 79)⟩,⟨Z1455,(R (R Z5208 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2549 49),(R Z6125 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z6700 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z6916,(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4494,(R Z7691 u94 94),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5523 u38 38),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2793,Z6282,Z2793,Z2793⟩⟩,⟨⟨(R u86 Z283 86),Z3746,Z7105,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2019,(R Z5828 u112 112),Z2019,Z2019⟩,⟨Z2976,Z6464,Z2976,Z2976⟩⟩,⟨⟨Z470,Z3903,Z7236,Z470⟩,⟨(R Z1340 u94 94),(R (R Z5065 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3194,Z6590,Z3194,Z3194⟩⟩,⟨⟨Z686,(R Z4184 u124 124),(R Z7449 u110 110),Z686⟩,⟨Z1501,(R (R (R Z5229 u20 20) u84 84) u107 107),Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R Z6155 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z6730,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R (R Z6985 u40 40) u94 94),(R u65 Z117 65)⟩,⟨Z963,(R (R Z4614 u38 38) u124 124),(R Z7721 u94 94),Z963⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5581 u112 112),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2829,Z6316,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z317 15),Z3793,(R Z7127 u94 94),(R u15 Z317 15)⟩,⟨Z1262,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),Z1262,Z1262⟩,⟨(R Z2104 u42 42),Z5887,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R (R Z6506 u40 40) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),Z4002,Z7255,(R u15 Z513 15)⟩,⟨Z1375,Z5114,Z1375,Z1375⟩,⟨(R u49 Z2512 49),Z6062,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6620,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z4210 u20 20) u84 84),(R Z7579 u94 94),(R (R Z722 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5253 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6184,Z2645,Z2645⟩,⟨Z3399,Z6758,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z6841 u40 40),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4246 u20 20) u84 84) u124 124),Z7630,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5286 u20 20) u84 84) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6218 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3649,Z7038,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4733 u76 76),Z7767,(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1919,(R Z5705 u124 124),Z1919,Z1919⟩,⟨(R u88 Z2900 88),Z6410,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3842,Z7175,(R u88 Z382 88)⟩,⟨Z1296,(R (R Z4989 u76 76) u124 124),Z1296,Z1296⟩,⟨(R Z2210 u44 44),Z5970,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R Z6541 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R Z4080 u76 76),(R Z7321 u94 94),(R Z591 u44 44)⟩,⟨Z1410,(R Z5164 u38 38),Z1410,Z1410⟩,⟨(R u113 Z2536 113),Z6099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6662,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R Z6894 u40 40),(R u1 Z40 1)⟩,⟨Z811,Z4380,(R Z7667 u40 40),Z811⟩,⟨Z1782,Z5420,Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),Z6248,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3706,(R Z7075 u40 40),Z244⟩,⟨(R Z1151 u24 24),(R (R (R Z4778 u20 20) u84 84) u107 107),(R Z7822 u40 40),(R Z1151 u24 24)⟩,⟨Z1973,(R (R Z5806 u38 38) u107 107),Z1973,Z1973⟩,⟨(R u113 Z2940 113),Z6445,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7219,(R u1 Z426 1)⟩,⟨Z1322,(R Z5048 u76 76),Z1322,Z1322⟩,⟨(R Z2344 u110 110),Z6007,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),Z6566,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R Z7416 u40 40),(R u79 Z660 79)⟩,⟨Z1467,(R (R (R Z5213 u20 20) u38 38) u84 84),Z1467,Z1467⟩,⟨(R u113 Z2569 113),Z6130,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),Z6706,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z6939 u40 40),Z88⟩,⟨(R u86 Z908 86),(R Z4508 u124 124),(R Z7696 u94 94),(R u86 Z908 86)⟩,⟨(R u100 Z1850 100),Z5539,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u86 Z2797 86),Z6290,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z289 86),Z3759,(R Z7111 u40 40),(R u86 Z289 86)⟩,⟨Z1235,(R Z4910 u76 76),Z1235,Z1235⟩,⟨Z2028,(R Z5861 u107 107),Z2028,Z2028⟩,⟨(R Z2988 u42 42),Z6470,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z3922,(R Z7240 u94 94),(R Z482 u42 42)⟩,⟨Z1349,(R (R Z5070 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6035,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z6595,Z3198,Z3198⟩⟩,⟨⟨Z691,(R (R Z4194 u20 20) u84 84),Z7466,Z691⟩,⟨Z1507,(R (R Z5234 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2608 49),Z6162,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,(R Z6737 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z6994 u40 40),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z4636 u112 112),(R Z7730 u94 94),(R Z967 u84 84)⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6323 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3799,Z7135,(R u79 Z331 79)⟩,⟨Z1268,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z1268,Z1268⟩,⟨(R u106 Z2115 106),Z5918,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R (R Z6517 u94 94) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4020,(R Z7265 u40 40),(R u15 Z524 15)⟩,⟨Z1382,Z5126,Z1382,Z1382⟩,⟨(R u49 Z2517 49),Z6068,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3238 63),Z6628,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7586 u94 94),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5257 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6192 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3417,(R Z6786 u40 40),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,Z6819,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z4234 u20 20) u84 84),Z7594,(R u79 Z744 79)⟩,⟨Z1618,(R (R (R Z5264 u20 20) u84 84) u112 112),Z1618,Z1618⟩,⟨Z2700,Z6199,Z2700,Z2700⟩⟩,⟨⟨Z146,Z3619,(R Z7016 u40 40),Z146⟩,⟨(R Z1044 u22 22),(R Z4684 u107 107),Z7740,(R Z1044 u22 22)⟩,⟨(R Z1894 u38 38),Z5655,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z6340,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R Z7145 u40 40),(R u79 Z344 79)⟩,⟨Z1285,(R (R Z4960 u76 76) u107 107),Z1285,Z1285⟩,⟨(R u106 Z2170 106),Z5946,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3062 127),(R Z6526 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4040,(R Z7277 u40 40),(R u79 Z555 79)⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z6079,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R (R Z6639 u40 40) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z6868 u40 40),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R (R Z4251 u20 20) u84 84),(R (R Z7639 u94 94) u110 110),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5301 u20 20) u84 84) u107 107) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6226,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3668,Z7045,(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),Z4754,(R Z7781 u40 40),(R u86 Z1112 86)⟩,⟨Z1953,(R (R Z5721 u38 38) u112 112),Z1953,Z1953⟩,⟨Z2906,Z6418,Z2906,Z2906⟩⟩,⟨⟨(R u88 Z396 88),Z3849,Z7185,(R u88 Z396 88)⟩,⟨Z1301,(R Z5001 u76 76),Z1301,Z1301⟩,⟨Z2300,(R Z5986 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z6547,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),Z7341,(R u15 Z622 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5185 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z6907,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4454 u112 112),(R Z7683 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5452 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2783 86),Z6260,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3733,(R Z7096 u94 94),(R Z269 u38 38)⟩,⟨(R u88 Z1159 88),(R Z4817 u38 38),(R Z7831 u40 40),(R u88 Z1159 88)⟩,⟨Z1990,(R (R Z5811 u38 38) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R Z6452 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7225,(R u65 Z446 65)⟩,⟨Z1330,(R Z5055 u76 76),Z1330,Z1330⟩,⟨Z2358,Z6018,Z2358,Z2358⟩,⟨Z3184,(R Z6574 u40 40),Z3184,Z3184⟩⟩,⟨⟨Z678,Z4160,Z7431,Z678⟩,⟨Z1492,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2574 113),Z6138,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,Z6712,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z6969,(R u1 Z100 1)⟩,⟨(R Z938 u20 20),(R Z4548 u124 124),(R (R Z7712 u40 40) u94 94),(R Z938 u20 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5554 u38 38),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u63 Z2808 63),Z6304,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3764,(R Z7119 u94 94),Z300⟩,⟨Z1248,(R (R Z4919 u76 76) u124 124),Z1248,Z1248⟩,⟨(R u100 Z2068 100),(R (R Z5869 u112 112) u124 124),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2998,Z6490,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z492 106),Z3978,(R Z7246 u94 94),(R u106 Z492 106)⟩,⟨Z1362,(R Z5100 u124 124),Z1362,Z1362⟩,⟨(R (R Z2476 u40 40) u44 44),Z6044,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3208,(R Z6602 u40 40),Z3208,Z3208⟩⟩,⟨⟨Z697,(R (R Z4200 u20 20) u84 84),(R Z7484 u110 110),Z697⟩,⟨Z1519,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z6167,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z6747,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R Z6831 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4239 u20 20) u84 84) u112 112),Z7604,(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5277 u20 20) u38 38) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6205 u40 40),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3635,(R Z7021 u40 40),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1051 86),Z4708,(R Z7751 u40 40),(R u86 Z1051 86)⟩,⟨Z1901,(R Z5677 u38 38),Z1901,Z1901⟩,⟨(R Z2880 u40 40),Z6348,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z354,Z3823,(R Z7155 u40 40),Z354⟩,⟨Z1289,(R (R Z4970 u38 38) u76 76),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5958,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3082,(R Z6532 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z577,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7288 u110 110),Z577⟩,⟨Z1397,Z5145,Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6088 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6644 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6883,(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4336 u38 38),(R Z7645 u40 40),(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5306 u20 20) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,Z6231,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3686,Z7050,(R u65 Z225 65)⟩,⟨(R u86 Z1121 86),(R (R Z4769 u20 20) u84 84),(R Z7797 u40 40),(R u86 Z1121 86)⟩,⟨Z1960,(R Z5747 u112 112),Z1960,Z1960⟩,⟨(R u49 Z2920 49),Z6428,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7192,(R u1 Z408 1)⟩,⟨Z1305,(R Z5011 u76 76),Z1305,Z1305⟩,⟨Z2312,Z5992,Z2312,Z2312⟩,⟨(R u127 Z3152 127),(R Z6556 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4116 u76 76) u124 124),(R Z7351 u94 94),(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5190 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z6694 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R Z6913 u110 110),(R u65 Z65 65)⟩,⟨Z864,(R Z4480 u38 38),(R Z7688 u94 94),Z864⟩,⟨(R u100 Z1801 100),(R Z5519 u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2790,Z6272,Z2790,Z2790⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3741,Z7101,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4872 u38 38) u112 112),(R Z7851 u110 110),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2010,(R (R Z5816 u38 38) u124 124),Z2010,Z2010⟩,⟨Z2961,Z6458,Z2961,Z2961⟩⟩,⟨⟨Z459,Z3886,(R Z7231 u40 40),Z459⟩,⟨(R Z1337 u94 94),(R (R Z5061 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2371 u42 42),Z6026,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3189,(R Z6586 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z683,(R Z4174 u112 112),(R Z7441 u94 94),Z683⟩,⟨(R Z1496 u94 94),(R (R Z5224 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,(R Z6144 u40 40),Z2594,Z2594⟩,⟨Z3326,(R Z6724 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z6975 u40 40),(R u1 Z104 1)⟩,⟨Z960,(R (R Z4600 u38 38) u107 107),(R (R Z7717 u40 40) u94 94),Z960⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5562 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2820 63),Z6311,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R (R Z7124 u94 94) u110 110),(R u15 Z309 15)⟩,⟨Z1257,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1257,Z1257⟩,⟨Z2095,Z5874,Z2095,Z2095⟩,⟨(R u106 Z3010 106),(R Z6496 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3983 u20 20) u84 84),Z7251,(R u106 Z505 106)⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z6056,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6615 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4207 u20 20) u84 84),(R Z7571 u40 40),(R Z719 u110 110)⟩,⟨(R Z1525 u22 22),(R (R Z5247 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),Z6174,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z6754,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z6836 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4243 u20 20) u84 84),Z7621,(R u79 Z753 79)⟩,⟨Z1659,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2718 49),Z6210,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3642,Z7034,(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1058 86),(R Z4720 u112 112),(R Z7764 u110 110),(R u86 Z1058 86)⟩,⟨Z1911,Z5701,Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R Z6406 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3830,(R Z7168 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R Z4978 u76 76),Z1293,Z1293⟩,⟨Z2203,Z5963,Z2203,Z2203⟩,⟨(R Z3095 u44 44),Z6538,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4068 u76 76),Z7292,(R Z588 u44 44)⟩,⟨Z1404,(R (R Z5161 u38 38) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6095,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6651 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6889,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4360,Z7651,(R u79 Z787 79)⟩,⟨(R u100 Z1750 100),(R (R (R Z5310 u20 20) u84 84) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2774 u38 38),Z6242,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R Z7061 u40 40),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z4773 u20 20) u84 84),(R Z7802 u40 40),Z1142⟩,⟨Z1969,(R (R Z5802 u38 38) u107 107),Z1969,Z1969⟩,⟨(R u49 Z2929 49),Z6440,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,Z7215,(R u1 Z421 1)⟩,⟨Z1316,(R Z5035 u76 76),Z1316,Z1316⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6562,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4124 u20 20) u84 84),Z7368,(R u79 Z657 79)⟩,⟨Z1456,(R (R Z5209 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u49 Z2550 49),(R Z6126 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z6702,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z6921 u94 94),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),Z4496,(R (R Z7693 u94 94) u110 110),(R Z888 u20 20)⟩,⟨(R u100 Z1847 100),Z5531,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u86 Z2794 86),Z6284,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3747,Z7106,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4907 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2024,(R Z5834 u112 112),Z2024,Z2024⟩,⟨Z2978,(R Z6466 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z471,(R (R Z3906 u20 20) u84 84),Z7237,Z471⟩,⟨Z1341,(R (R (R Z5067 u20 20) u84 84) u107 107),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z6591,Z3195,Z3195⟩⟩,⟨⟨Z688,Z4186,Z7452,Z688⟩,⟨Z1503,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6156 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6731,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3603,(R Z6989 u94 94),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R (R Z4616 u38 38) u124 124),(R (R Z7727 u94 94) u110 110),(R Z964 u84 84)⟩,⟨(R u100 Z1863 100),Z5587,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2834 127),Z6318,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,Z7129,(R u15 Z318 15)⟩,⟨Z1264,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1264,Z1264⟩,⟨(R Z2105 u42 42),Z5890,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),(R (R Z6507 u40 40) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4006,Z7256,(R u15 Z517 15)⟩,⟨Z1376,Z5115,Z1376,Z1376⟩,⟨(R u49 Z2514 49),Z6063,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),Z6622,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z4211 u20 20) u84 84),(R (R Z7581 u40 40) u94 94),(R (R Z723 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6186,Z2647,Z2647⟩,⟨Z3412,(R Z6760 u110 110),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z6844 u110 110),(R u65 Z22 65)⟩,⟨Z758,(R (R (R Z4247 u20 20) u84 84) u124 124),Z7631,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6219 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,Z7040,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4734 u20 20) u76 76) u84 84),Z7768,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1920,Z5706,Z1920,Z1920⟩,⟨(R u88 Z2901 88),Z6411,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u88 Z385 88),Z3843,Z7176,(R u88 Z385 88)⟩,⟨Z1297,(R Z4991 u76 76),Z1297,Z1297⟩,⟨(R Z2211 u44 44),Z5978,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3125 63),(R Z6542 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R (R Z4086 u38 38) u76 76),Z7331,Z618⟩,⟨Z1413,(R Z5166 u107 107),Z1413,Z1413⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),Z6664,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z6899,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4406 u112 112),(R (R Z7669 u40 40) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z5426,Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6250 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3716,(R Z7078 u110 110),Z247⟩,⟨(R Z1153 u24 24),(R (R (R Z4780 u20 20) u84 84) u112 112),(R (R Z7827 u40 40) u110 110),(R Z1153 u24 24)⟩,⟨(R Z1975 u110 110),(R (R Z5807 u38 38) u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7220 u40 40),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5049 u76 76) u124 124),Z1323,Z1323⟩,⟨(R Z2345 u110 110),Z6008,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,Z6567,Z3175,Z3175⟩⟩,⟨⟨Z669,Z4144,Z7422,Z669⟩,⟨Z1470,(R (R Z5214 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2570 113),Z6131,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6707,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z6942 u110 110),(R u1 Z89 1)⟩,⟨(R Z914 u84 84),Z4510,(R (R Z7698 u40 40) u94 94),(R Z914 u84 84)⟩,⟨(R u100 Z1851 100),(R Z5540 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u86 Z2798 86),Z6292,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3760,(R Z7114 u110 110),(R u86 Z290 86)⟩,⟨Z1236,(R (R Z4912 u38 38) u76 76),Z1236,Z1236⟩,⟨Z2029,(R Z5863 u112 112),Z2029,Z2029⟩,⟨(R Z2989 u42 42),Z6472,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z3939 u38 38),(R (R Z7241 u40 40) u94 94),(R Z483 u42 42)⟩,⟨Z1350,(R (R (R Z5071 u20 20) u84 84) u124 124),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6036,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z6596,Z3199,Z3199⟩⟩,⟨⟨Z692,(R (R Z4195 u20 20) u84 84),(R (R Z7470 u40 40) u110 110),Z692⟩,⟨Z1510,(R (R Z5235 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2609 49),Z6163,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,Z6738,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z6997 u110 110),(R u65 Z129 65)⟩,⟨Z969,(R Z4674 u107 107),(R Z7731 u94 94),Z969⟩,⟨Z1885,(R Z5602 u107 107),Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z6328,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3808,Z7136,(R u79 Z335 79)⟩,⟨Z1274,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1274,Z1274⟩,⟨(R Z2135 u107 107),Z5922,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3031 63),(R (R Z6519 u94 94) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4028 u107 107),(R Z7272 u40 40),(R u15 Z525 15)⟩,⟨Z1383,Z5127,Z1383,Z1383⟩,⟨(R u49 Z2518 49),Z6070,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R Z6631 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4219 u20 20) u38 38) u84 84),(R Z7587 u94 94),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5259 u20 20) u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6194,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3418,Z6791,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R Z6822 u40 40),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R Z4236 u20 20) u84 84),Z7595,(R u79 Z745 79)⟩,⟨Z1619,(R (R Z5265 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u49 Z2701 49),Z6200,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z152,Z3620,(R (R Z7018 u40 40) u110 110),Z152⟩,⟨(R Z1045 u22 22),(R (R Z4688 u107 107) u124 124),(R Z7741 u40 40),(R Z1045 u22 22)⟩,⟨(R Z1896 u38 38),(R Z5659 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z6342,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R Z7148 u110 110),(R u79 Z346 79)⟩,⟨Z1286,(R Z4966 u76 76),Z1286,Z1286⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6527 u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z567,(R Z4044 u124 124),(R Z7279 u110 110),Z567⟩,⟨Z1393,(R Z5139 u38 38),Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R Z6640 u40 40) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R Z6879 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R Z4252 u20 20) u84 84),(R Z7640 u94 94),(R u15 Z763 15)⟩,⟨Z1712,(R (R (R Z5302 u20 20) u84 84) u107 107),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6227,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3680,(R Z7046 u40 40),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4759 u38 38),(R Z7792 u110 110),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1954,(R (R Z5723 u38 38) u124 124),Z1954,Z1954⟩,⟨Z2912,Z6420,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z398 88),Z3854,Z7189,(R u88 Z398 88)⟩,⟨Z1302,(R (R Z5003 u38 38) u76 76),Z1302,Z1302⟩,⟨Z2302,(R Z5988 u94 94),Z2302,Z2302⟩,⟨(R u63 Z3138 63),Z6548,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4108 u76 76) u112 112),(R Z7343 u94 94),(R u15 Z630 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5187 u112 112),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2543 49),Z6110,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z6690 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z6908,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4458,(R Z7684 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5477 u38 38) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2787,Z6264,Z2787,Z2787⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3735,Z7097,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1161 88),(R Z4840 u38 38),(R Z7832 u40 40),(R u88 Z1161 88)⟩,⟨(R Z2001 u40 40),(R (R (R Z5812 u38 38) u112 112) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6454,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,Z7226,(R u65 Z449 65)⟩,⟨Z1334,(R (R Z5058 u20 20) u84 84),Z1334,Z1334⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3185,(R Z6575 u40 40),Z3185,Z3185⟩⟩,⟨⟨Z679,(R Z4168 u107 107),(R Z7434 u94 94),Z679⟩,⟨Z1493,(R (R Z5221 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2576 113),Z6140,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z6970,(R u1 Z101 1)⟩,⟨(R Z940 u20 20),Z4550,(R (R (R Z7714 u40 40) u94 94) u110 110),(R Z940 u20 20)⟩,⟨(R u100 Z1856 100),(R (R Z5555 u38 38) u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2811 63),(R Z6306 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,(R Z7120 u94 94),(R u15 Z302 15)⟩,⟨Z1251,(R Z4920 u76 76),Z1251,Z1251⟩,⟨(R u100 Z2069 100),(R Z5870 u112 112),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u106 Z3001 106),Z6492,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3980,(R Z7247 u94 94),(R u106 Z495 106)⟩,⟨Z1363,Z5103,Z1363,Z1363⟩,⟨(R Z2477 u44 44),Z6050,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3214,(R Z6604 u40 40),Z3214,Z3214⟩⟩,⟨⟨Z702,(R (R Z4202 u20 20) u84 84),(R Z7485 u110 110),Z702⟩,⟨(R Z1521 u22 22),(R (R Z5244 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2624 113),Z6168,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z6751,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R (R Z6832 u40 40) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4240 u20 20) u84 84) u112 112),(R (R Z7614 u40 40) u110 110),(R u79 Z749 79)⟩,⟨(R u88 Z1649 88),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2712 49),(R Z6206 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3637,(R Z7031 u110 110),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1052 86),(R Z4712 u112 112),(R Z7752 u40 40),(R u86 Z1052 86)⟩,⟨Z1905,(R (R Z5678 u38 38) u124 124),Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z6402,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z364,Z3826,(R Z7156 u40 40),Z364⟩,⟨Z1290,(R (R Z4975 u76 76) u112 112),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5959,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3086,Z6534,Z3086,Z3086⟩⟩,⟨⟨Z579,(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7289 u110 110),Z579⟩,⟨Z1398,Z5147,Z1398,Z1398⟩,⟨(R u113 Z2530 113),Z6090,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6646 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z6884,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4340,(R Z7648 u110 110),(R u15 Z767 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5307 u20 20) u84 84) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2753,Z6232,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3688,Z7051,(R u65 Z226 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4770 u20 20) u84 84),(R (R Z7799 u40 40) u110 110),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1962,(R Z5749 u112 112),Z1962,Z1962⟩,⟨(R u49 Z2921 49),(R Z6434 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,Z7193,(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5024 u38 38) u76 76),Z1306,Z1306⟩,⟨Z2316,Z5994,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6558,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4121 u20 20) u84 84),(R Z7355 u40 40),(R u79 Z647 79)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6122,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R Z6695 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z6914,(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4482,(R Z7689 u94 94),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1817 u107 107),Z5520,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2791,(R Z6278 u110 110),Z2791,Z2791⟩⟩,⟨⟨(R u86 Z276 86),Z3742,(R Z7103 u110 110),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4893 u107 107),Z7852,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2013,(R (R Z5824 u107 107) u112 112),Z2013,Z2013⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨Z460,Z3895,(R Z7234 u110 110),Z460⟩,⟨Z1338,(R (R Z5062 u20 20) u84 84),Z1338,Z1338⟩,⟨(R (R Z2373 u38 38) u42 42),Z6027,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3190,(R Z6587 u110 110),Z3190,Z3190⟩⟩,⟨⟨Z684,(R Z4176 u112 112),(R Z7442 u94 94),Z684⟩,⟨(R Z1497 u94 94),(R (R (R Z5226 u20 20) u38 38) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2595 49),Z6148,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R Z6727 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3598,(R Z6978 u110 110),(R u65 Z115 65)⟩,⟨Z961,(R Z4604 u38 38),(R (R Z7719 u94 94) u110 110),Z961⟩,⟨(R u100 Z1860 100),(R Z5574 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2824 63),Z6312,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3773,(R Z7125 u94 94),(R u15 Z314 15)⟩,⟨Z1259,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1259,Z1259⟩,⟨Z2096,Z5882,Z2096,Z2096⟩,⟨(R u106 Z3011 106),(R Z6500 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z3984 u20 20) u84 84),(R Z7253 u110 110),(R Z506 u76 76)⟩,⟨Z1370,(R Z5111 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R Z6058 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6616 u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4208 u20 20) u84 84),Z7577,(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1526 u22 22),(R (R (R Z5249 u20 20) u38 38) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2635 113),Z6176,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z6756,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z6837 u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R (R Z4244 u20 20) u84 84),(R Z7628 u110 110),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5283 u20 20) u38 38) u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6211,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3644,Z7036,Z194⟩,⟨(R u86 Z1059 86),(R Z4722 u124 124),(R Z7765 u110 110),(R u86 Z1059 86)⟩,⟨Z1912,(R (R Z5703 u112 112) u124 124),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R Z6407 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3831,Z7171,(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,(R Z4979 u76 76),Z1294,Z1294⟩,⟨Z2204,Z5964,Z2204,Z2204⟩,⟨(R Z3096 u44 44),Z6539,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4076 u76 76),Z7295,(R Z589 u44 44)⟩,⟨Z1406,(R Z5162 u38 38),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z6652 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z6890 u94 94),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),(R Z4364 u124 124),(R Z7653 u40 40),(R u79 Z792 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5311 u20 20) u84 84),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2775 u22 22),Z6244,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7070,(R u65 Z238 65)⟩,⟨Z1145,(R (R (R Z4775 u20 20) u38 38) u84 84),(R (R Z7819 u40 40) u110 110),Z1145⟩,⟨(R Z1971 u110 110),(R (R (R Z5803 u38 38) u107 107) u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2930 49),Z6442,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R Z7216 u94 94),(R u1 Z423 1)⟩,⟨Z1317,(R (R Z5044 u76 76) u107 107),Z1317,Z1317⟩,⟨(R Z2342 u110 110),(R Z6002 u40 40),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),Z6563,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4132,(R Z7381 u40 40),(R u79 Z658 79)⟩,⟨Z1464,(R (R Z5210 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2551 49),(R Z6127 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z6703,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R Z6925 u40 40),(R u65 Z71 65)⟩,⟨(R Z889 u22 22),(R Z4498 u112 112),(R Z7694 u94 94),(R Z889 u22 22)⟩,⟨(R u100 Z1848 100),(R Z5533 u38 38),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u86 Z2795 86),Z6286,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3756,(R Z7107 u94 94),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4908 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2025,(R (R Z5853 u107 107) u112 112),Z2025,Z2025⟩,⟨(R Z2986 u42 42),(R Z6467 u40 40),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z480,(R (R Z3907 u20 20) u84 84),(R Z7238 u94 94),Z480⟩,⟨Z1343,(R (R Z5068 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z6592,Z3196,Z3196⟩⟩,⟨⟨Z689,Z4188,(R Z7454 u40 40),Z689⟩,⟨Z1504,(R (R Z5232 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6158,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3353,Z6733,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R Z6990 u94 94),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R Z4617 u38 38),(R (R Z7728 u94 94) u110 110),(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5589 u38 38),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2837 127),Z6320,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3795,(R Z7130 u40 40),(R u15 Z320 15)⟩,⟨Z1265,(R (R (R (R Z4931 u20 20) u76 76) u84 84) u107 107),Z1265,Z1265⟩,⟨(R Z2107 u42 42),Z5914,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),(R (R Z6508 u40 40) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4014 u38 38),(R Z7258 u40 40),(R u15 Z518 15)⟩,⟨Z1377,Z5116,Z1377,Z1377⟩,⟨(R u49 Z2515 49),Z6064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6624,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4212 u20 20) u84 84),(R (R Z7584 u94 94) u110 110),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5255 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6188,Z2652,Z2652⟩,⟨Z3413,(R Z6768 u94 94),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6846,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4248 u20 20) u84 84) u124 124),Z7632,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6220 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7041,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4738 u76 76),(R (R Z7778 u40 40) u110 110),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1922,(R Z5717 u38 38),Z1922,Z1922⟩,⟨(R u88 Z2903 88),Z6412,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3845,(R Z7177 u94 94),(R u88 Z391 88)⟩,⟨Z1298,(R Z4997 u76 76),Z1298,Z1298⟩,⟨(R Z2212 u44 44),Z5980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6543 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4088 u38 38) u76 76),(R Z7332 u94 94),(R u15 Z619 15)⟩,⟨(R Z1416 u20 20),(R Z5168 u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2539 113),Z6102,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),Z6666,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,Z6904,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4408 u112 112),(R Z7670 u40 40),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,(R Z5427 u112 112),Z1785,Z1785⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6252 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3719,Z7080,Z249⟩,⟨(R Z1154 u24 24),(R (R Z4781 u20 20) u84 84),(R (R Z7828 u40 40) u110 110),(R Z1154 u24 24)⟩,⟨(R Z1976 u110 110),(R Z5808 u38 38),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2946 113),Z6447,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7221,(R u65 Z437 65)⟩,⟨Z1324,(R Z5050 u76 76),Z1324,Z1324⟩,⟨Z2347,(R Z6014 u110 110),Z2347,Z2347⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4146,(R Z7423 u94 94),Z671⟩,⟨Z1471,(R (R (R Z5216 u20 20) u84 84) u107 107),Z1471,Z1471⟩,⟨(R u113 Z2571 113),Z6132,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z6959,(R u1 Z90 1)⟩,⟨Z917,(R Z4518 u38 38),(R Z7703 u94 94),Z917⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5541,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u86 Z2799 86),Z6298,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z292 86),Z3761,Z7116,(R u86 Z292 86)⟩,⟨Z1239,(R Z4916 u76 76),Z1239,Z1239⟩,⟨(R u100 Z2057 100),(R (R Z5864 u112 112) u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2990 u42 42),Z6482,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R Z3950 u107 107),(R Z7242 u94 94),(R Z484 u42 42)⟩,⟨Z1355,(R (R Z5072 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z6598,Z3200,Z3200⟩⟩,⟨⟨Z693,(R (R Z4196 u20 20) u84 84),(R Z7471 u40 40),Z693⟩,⟨Z1512,(R (R Z5236 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6164,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z6741 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7000,(R u65 Z130 65)⟩,⟨Z1023,(R Z4676 u107 107),(R Z7732 u94 94),Z1023⟩,⟨Z1886,(R Z5606 u124 124),Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R Z6334 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R Z7138 u40 40),(R u79 Z340 79)⟩,⟨Z1280,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1280,Z1280⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5930,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3036 63),(R Z6522 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4034 u112 112),(R (R Z7274 u40 40) u110 110),(R u15 Z530 15)⟩,⟨Z1388,(R Z5129 u38 38),Z1388,Z1388⟩,⟨(R u49 Z2519 49),(R Z6074 u40 40),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3245 63),(R Z6632 u40 40),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4230 u20 20) u84 84) u107 107),(R Z7590 u40 40),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5260 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2679 100),Z6195,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3420,Z6792,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3439,(R Z6825 u110 110),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4237 u20 20) u84 84) u112 112),Z7596,(R u79 Z746 79)⟩,⟨Z1629,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z6202,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3632,(R Z7019 u40 40),(R Z163 u36 36)⟩,⟨(R Z1046 u22 22),(R Z4696 u112 112),(R Z7748 u40 40),(R Z1046 u22 22)⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨Z2860,Z6344,Z2860,Z2860⟩⟩,⟨⟨Z349,Z3817,(R Z7152 u40 40),Z349⟩,⟨Z1287,(R Z4967 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2172 106),Z5955,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3073,(R Z6528 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z568,(R Z4052 u76 76),Z7282,Z568⟩,⟨Z1394,Z5140,Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6086 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z6642 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z6880 u110 110),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4320,(R Z7641 u94 94),(R u15 Z764 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5303 u20 20) u84 84) u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,Z7047,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4766 u124 124),(R Z7793 u110 110),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z1956,(R Z5724 u38 38),Z1956,Z1956⟩,⟨(R u49 Z2914 49),(R Z6422 u40 40),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z401,Z3858,Z7190,Z401⟩,⟨Z1303,(R (R Z5008 u76 76) u112 112),Z1303,Z1303⟩,⟨Z2303,Z5990,Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6554 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u76 76),(R Z7345 u94 94),(R u15 Z634 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5188 u112 112) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2544 49),Z6112,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z6691 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R Z6910 u40 40),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4470,Z7685,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),Z5509,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2788 86),(R Z6268 u40 40),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3737,Z7098,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 Z1162 88),(R Z4847 u124 124),(R Z7838 u110 110),(R u88 Z1162 88)⟩,⟨(R Z2002 u40 40),(R (R Z5813 u38 38) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6455,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R Z7227 u94 94),(R u65 Z452 65)⟩,⟨(R Z1335 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6022,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3186,(R Z6576 u40 40),Z3186,Z3186⟩⟩,⟨⟨Z680,Z4170,(R Z7436 u94 94),Z680⟩,⟨(R Z1494 u94 94),(R (R Z5222 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2577 113),(R Z6142 u40 40),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3324,(R Z6720 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R Z6971 u94 94),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R Z4592 u38 38),(R (R Z7715 u40 40) u94 94),(R Z941 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5556 u38 38),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2814 63),(R Z6308 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3767,(R (R Z7121 u40 40) u94 94),(R u15 Z305 15)⟩,⟨Z1254,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1254,Z1254⟩,⟨(R Z2080 u112 112),(R (R Z5871 u112 112) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u106 Z3008 106),(R Z6494 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3981 u20 20) u84 84),Z7248,(R u106 Z503 106)⟩,⟨Z1364,Z5104,Z1364,Z1364⟩,⟨(R Z2478 u40 40),Z6052,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3224 u110 110),Z6608,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z708,(R (R Z4205 u20 20) u84 84),Z7488,Z708⟩,⟨(R Z1522 u22 22),(R (R (R Z5245 u20 20) u84 84) u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2632 113),Z6170,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z6752,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R Z6833 u94 94),(R u1 Z14 1)⟩,⟨(R u79 Z750 79),(R (R Z4241 u20 20) u84 84),(R Z7616 u40 40),(R u79 Z750 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5280 u20 20) u38 38) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2713 49),(R Z6207 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3639,(R Z7032 u110 110),(R u100 Z174 100)⟩,⟨(R u86 Z1053 86),(R (R Z4714 u112 112) u124 124),(R Z7753 u40 40),(R u86 Z1053 86)⟩,⟨Z1906,(R Z5679 u38 38),Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),Z6404,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3828,(R Z7157 u40 40),(R Z375 u40 40)⟩,⟨Z1291,(R Z4976 u76 76),Z1291,Z1291⟩,⟨(R u106 Z2182 106),Z5960,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3092 u44 44),Z6535,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z586,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7290,Z586⟩,⟨Z1400,(R (R Z5159 u38 38) u107 107),Z1400,Z1400⟩,⟨(R u113 Z2531 113),Z6092,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6647 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z6886,Z35⟩,⟨(R u15 Z768 15),(R Z4348 u107 107),Z7649,(R u15 Z768 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2755,Z6234,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7052,(R u65 Z227 65)⟩,⟨Z1129,(R (R Z4771 u20 20) u84 84),(R Z7800 u40 40),Z1129⟩,⟨Z1963,Z5751,Z1963,Z1963⟩,⟨(R u49 Z2926 49),(R Z6436 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R Z7195 u40 40),(R u1 Z415 1)⟩,⟨Z1307,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1307,Z1307⟩,⟨Z2318,Z5996,Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4122 u20 20) u84 84),Z7361,(R u79 Z648 79)⟩,⟨Z1452,(R Z5192 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6124,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R Z6696 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z6915,(R u65 Z67 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4492 u107 107),(R (R Z7690 u40 40) u94 94),(R (R Z886 u20 20) u22 22)⟩,⟨(R u100 Z1845 100),Z5521,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u86 Z2792 86),(R Z6280 u110 110),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3745,Z7104,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4900 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2015,(R Z5827 u107 107),Z2015,Z2015⟩,⟨Z2966,Z6462,Z2966,Z2966⟩⟩,⟨⟨Z462,(R Z3898 u76 76),Z7235,Z462⟩,⟨(R Z1339 u94 94),(R (R (R Z5064 u20 20) u38 38) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6028,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3191,(R Z6588 u110 110),Z3191,Z3191⟩⟩,⟨⟨Z685,Z4178,(R Z7446 u40 40),Z685⟩,⟨Z1499,(R (R Z5227 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R Z6153 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,Z6729,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,(R Z6982 u94 94),(R u65 Z116 65)⟩,⟨Z962,(R (R Z4606 u38 38) u112 112),(R Z7720 u94 94),Z962⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5577 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2826 63),Z6314,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z7126 u94 94),(R u15 Z315 15)⟩,⟨Z1260,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1260,Z1260⟩,⟨Z2099,Z5886,Z2099,Z2099⟩,⟨(R Z3013 u124 124),(R (R Z6505 u40 40) u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z512,Z3992,Z7254,Z512⟩,⟨Z1371,Z5112,Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R Z6060 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6618,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4209 u20 20) u84 84),(R Z7578 u94 94),(R (R Z721 u94 94) u110 110)⟩,⟨Z1553,(R (R (R Z5252 u20 20) u84 84) u107 107),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6182,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z6757 u40 40),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6838 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R (R Z4245 u20 20) u84 84) u124 124),(R Z7629 u110 110),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2724,Z6212,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z195 1),Z3647,Z7037,(R u1 Z195 1)⟩,⟨Z1075,(R Z4724 u124 124),Z7766,Z1075⟩,⟨Z1918,(R Z5704 u112 112),Z1918,Z1918⟩,⟨(R u88 Z2898 88),(R Z6408 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z380,Z3832,Z7172,Z380⟩,⟨Z1295,(R Z4980 u76 76),Z1295,Z1295⟩,⟨Z2205,Z5968,Z2205,Z2205⟩,⟨(R Z3097 u44 44),Z6540,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4078 u76 76),(R Z7300 u40 40),(R Z590 u44 44)⟩,⟨Z1407,(R (R Z5163 u38 38) u124 124),Z1407,Z1407⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R Z6660 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z6891,(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4374,(R Z7660 u40 40),(R (R Z810 u76 76) u112 112)⟩,⟨Z1765,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6246,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R Z7071 u94 94),(R u65 Z239 65)⟩,⟨Z1148,(R (R Z4776 u20 20) u84 84),(R Z7821 u40 40),Z1148⟩,⟨(R Z1972 u110 110),(R (R (R Z5805 u38 38) u107 107) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2932 49),Z6444,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,Z7217,(R u1 Z424 1)⟩,⟨Z1318,(R (R Z5047 u76 76) u112 112),Z1318,Z1318⟩,⟨(R Z2343 u110 110),(R Z6003 u40 40),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3165 127),Z6564,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R Z7412 u94 94),(R u79 Z659 79)⟩,⟨Z1465,(R (R Z5211 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u113 Z2568 113),(R Z6128 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),Z6704,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z87,Z3561,Z6934,Z87⟩,⟨(R u86 Z907 86),Z4502,(R Z7695 u94 94),(R u86 Z907 86)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5538 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2796,Z6288,Z2796,Z2796⟩⟩,⟨⟨Z288,Z3758,Z7108,Z288⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4909 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2027,(R (R Z5859 u107 107) u112 112),Z2027,Z2027⟩,⟨Z2987,(R Z6468 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R Z481 u42 42),Z3914,(R Z7239 u94 94),(R Z481 u42 42)⟩,⟨Z1345,(R (R (R Z5069 u20 20) u84 84) u112 112),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z6594,Z3197,Z3197⟩⟩,⟨⟨Z690,(R (R Z4193 u20 20) u84 84),(R Z7461 u40 40),Z690⟩,⟨Z1506,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1506,Z1506⟩,⟨(R u49 Z2607 49),Z6160,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3355,Z6736,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z6991 u94 94),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R Z4628 u107 107),(R (R Z7729 u94 94) u110 110),(R Z966 u84 84)⟩,⟨(R u100 Z1867 100),(R Z5596 u124 124),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2840 127),(R Z6322 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3797,(R Z7133 u110 110),(R u79 Z328 79)⟩,⟨Z1267,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1267,Z1267⟩,⟨(R Z2108 u42 42),Z5915,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6512 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4016 u38 38),(R Z7261 u110 110),(R u15 Z519 15)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨(R u49 Z2516 49),Z6066,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3237 63),Z6626,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4217 u20 20) u38 38) u84 84),(R Z7585 u94 94),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,(R Z6190 u94 94),Z2658,Z2658⟩,⟨Z3415,(R Z6782 u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z6865 u40 40) u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4249 u20 20) u84 84),(R Z7633 u94 94),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5299 u20 20) u84 84) u107 107) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6222,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R Z7042 u94 94),(R u1 Z206 1)⟩,⟨(R u86 Z1108 86),(R Z4746 u76 76),(R Z7779 u40 40),(R u86 Z1108 86)⟩,⟨Z1923,(R (R Z5719 u38 38) u107 107),Z1923,Z1923⟩,⟨(R u88 Z2904 88),Z6414,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3847,Z7178,(R u88 Z393 88)⟩,⟨Z1299,(R (R Z4998 u76 76) u112 112),Z1299,Z1299⟩,⟨(R Z2214 u44 44),Z5982,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6544 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4098 u76 76) u107 107),Z7333,(R u15 Z620 15)⟩,⟨Z1421,Z5171,Z1421,Z1421⟩,⟨(R u113 Z2540 113),Z6104,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z6668,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z6905,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4410,(R Z7671 u40 40),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5437 u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,Z6254,Z2781,Z2781⟩⟩,⟨⟨Z258,Z3722,Z7081,Z258⟩,⟨(R u88 Z1156 88),(R (R (R Z4782 u20 20) u84 84) u124 124),(R (R Z7829 u40 40) u110 110),(R u88 Z1156 88)⟩,⟨Z1977,(R (R Z5809 u38 38) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6448,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7223 u110 110),(R u65 Z440 65)⟩,⟨Z1328,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1328,Z1328⟩,⟨Z2351,(R Z6015 u110 110),Z2351,Z2351⟩,⟨Z3182,Z6570,Z3182,Z3182⟩⟩,⟨⟨Z676,(R Z4154 u38 38),Z7424,Z676⟩,⟨Z1490,(R (R Z5217 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6134,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6710,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z6960 u94 94),(R u1 Z91 1)⟩,⟨Z934,(R Z4538 u112 112),(R (R Z7708 u94 94) u110 110),Z934⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5551 u38 38),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2800,Z6300,Z2800,Z2800⟩⟩,⟨⟨(R u86 Z293 86),Z3762,Z7117,(R u86 Z293 86)⟩,⟨Z1242,(R (R Z4917 u76 76) u112 112),Z1242,Z1242⟩,⟨(R u100 Z2062 100),Z5867,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2991 u42 42),Z6486,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R Z3966 u124 124),(R (R Z7244 u94 94) u110 110),(R Z485 u42 42)⟩,⟨Z1356,Z5088,Z1356,Z1356⟩,⟨Z2470,Z6040,Z2470,Z2470⟩,⟨Z3201,Z6599,Z3201,Z3201⟩⟩,⟨⟨Z694,(R (R Z4197 u20 20) u84 84),(R Z7472 u40 40),Z694⟩,⟨Z1513,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1513,Z1513⟩,⟨(R u113 Z2621 113),Z6165,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z6744 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R Z7002 u40 40),Z139⟩,⟨Z1037,(R (R Z4678 u107 107) u112 112),Z7733,Z1037⟩,⟨(R Z1892 u38 38),(R Z5640 u107 107),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6336 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R Z7141 u110 110),(R u79 Z341 79)⟩,⟨Z1282,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5938 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6524 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4036 u112 112),(R Z7275 u40 40),(R u15 Z531 15)⟩,⟨Z1389,(R Z5134 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2520 49),(R Z6075 u40 40),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3247 63),(R (R Z6637 u40 40) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4231 u20 20) u84 84) u107 107),Z7591,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5262 u20 20) u84 84) u107 107),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2685 100),Z6196,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3432,Z6816,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36070 ok36070)
