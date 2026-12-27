import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 7231952416195958210572) (lf 57349)) (node (lf 1826977) (lf 9297843639466133225488) (lf 1826977) (lf 1826977)) (node (lf 9224227824150619963546) (lf 8265069178910537269288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 909832137485139980) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9731907719) (lf 3211591) (lf 7231871364596804927524) (lf 9731907719)) (node (lf 8486285992611741450374) (lf 8855401004873196158992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503843527) (lf 7600923349557583544374) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 990882084351082532) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 95668450910254) (lf 846767996390572070) (lf 79724190736521)) (node (lf 7315365901) (lf 8855301930079440338968) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998018190) (lf 963883575726948428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843692) (lf 1062972119954849848) (lf 17181843692) (lf 17181843692))) (node (node (lf 3825410057) (lf 1008913530592428078) (lf 1062950674377801784) (lf 3825410057)) (node (lf 12684927125) (lf 8265006121918684200988) (lf 12684927125) (lf 12684927125)) (node (lf 1108007568553951382) (lf 9150593986731289870426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227553852) (lf 120953259155548) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1335431) (lf 3424537) (lf 8707745985290935238668) (lf 1335431)) (node (lf 2214797329) (lf 7822176171160722800656) (lf 2214797329) (lf 2214797329)) (node (lf 12685107357) (lf 9298167911833444024360) (lf 12685107357) (lf 12685107357)) (node (lf 141302345474209) (lf 860280997248581652) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 80396297311661228071944203) (lf 3211601) (lf 8707628904894762926116) (lf 80396297311661228071944203)) (node (lf 31338833158153) (lf 7822122132363240767512) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385855918146) (lf 9298239977124063477814) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 1080971122617221136) (lf 6936804527508742930474) (lf 14161191059)) (node (lf 925743) (lf 7896161310237346398232) (lf 925743) (lf 925743)) (node (lf 63228026200147) (lf 1135024762163740748) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990869) (lf 1004413780731969604) (lf 1990869) (lf 1990869))) (node (node (lf 6107389979) (lf 981890282822516800) (lf 909834882237677636) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 9150512887853136592924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 860264503768612872) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 8707601867903835865096) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 738671708118220820) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 8264961079325340647440) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1581121) (lf 9150449847353957941294) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1004418175557320724) (lf 1876131) (lf 1876131))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 846766896878944292) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8855193843688383250456) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 9298276008120105762874) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 909832139498405930) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 8707773023381373927466) (lf 10268876947)) (node (lf 7583834129) (lf 9150593950447406153752) (lf 7583834129) (lf 7583834129)) (node (lf 8043744303020015894674) (lf 9150548944137946316878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 1080977167783411747) (lf 1062970465587003472) (lf 51131384569877)) (node (lf 11511308769138242404392) (lf 9150666010240467468316) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555817045) (lf 1004411577682149384) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 6936642381429482881036) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 1368103) (lf 927820693310636048) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 860288694903832612) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3449251) (lf 8707854084876131860516) (lf 9731956871)) (node (lf 892971) (lf 8043600154838469885976) (lf 892971) (lf 892971)) (node (lf 100344237589254090412032012) (lf 8855392024062220468288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 122607492726834) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691175955) (lf 878307491728326696) (lf 846777890384609336) (lf 3691175955)) (node (lf 133602945163411) (lf 7822203199355556839452) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 8855419056655101018196) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615723) (lf 122609103339594) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730829) (lf 1117024659922944112) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622809) (lf 8855274917277769089064) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556749) (lf 1004392886252634124) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 6789149493632830849036) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548869) (lf 3293449) (lf 828739304229896204) (lf 548869)) (node (lf 1826971) (lf 7600761199080276983824) (lf 1826971) (lf 1826971)) (node (lf 35738222026781) (lf 8043735271623384268840) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 990868890211549196) (lf 1826911) (lf 1826911))) (node (node (lf 9731907717) (lf 3162443) (lf 8117315080136474017828) (lf 9731907717)) (node (lf 2751782949) (lf 8855419019271705673744) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 8855301946572114755638) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 122606553202724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 79724123619464) (lf 783715955024183312) (lf 909818389563260966) (lf 79724123619464)) (node (lf 96218744414351) (lf 954846689524023320) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 1117005965339246668) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023667) (lf 891817742196850748) (lf 2023667) (lf 2023667))) (node (node (lf 88520954912905) (lf 1135002774548742190) (lf 882808888037507132) (lf 88520954912905)) (node (lf 846777896962130068) (lf 954848888547278876) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8120885333) (lf 9298276029010826690656) (lf 8120885333) (lf 8120885333)) (node (lf 16980599021) (lf 129755190755432) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597579) (lf 3522845) (lf 990868890010124300) (lf 1597579)) (node (lf 6509830161) (lf 9150341744470226436112) (lf 6509830161) (lf 6509830161)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564941984) (lf 1004403881905946644) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 13624254603) (lf 3277139) (lf 7231952429390097743908) (lf 13624254603)) (node (lf 7046897705) (lf 8855139800492854706200) (lf 7046897705) (lf 7046897705)) (node (lf 120410416439435) (lf 8265006138411358617658) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1004418176765280294) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161240211) (lf 756688302966595608) (lf 8117396148228301717546) (lf 14161240211)) (node (lf 4362461201) (lf 9150539907251877609496) (lf 4362461201) (lf 4362461201)) (node (lf 102158438002440724053245970) (lf 1080987063388209228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16711983317) (lf 945863680263340100) (lf 16711983317) (lf 16711983317))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 107759119499332) (lf 14698127515)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1004384089891045384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 8707610875103090622472) (lf 974943) (lf 974943)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 8707601874500905631764) (lf 13221568645)) (node (lf 417827) (lf 8264979093723850162192) (lf 417827) (lf 417827)) (node (lf 869299194305118368) (lf 981880382318805038) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 105013293416468) (lf 1892515) (lf 1892515))) (node (node (lf 702640716170477700) (lf 3309923) (lf 8117450188125295378468) (lf 702640716170477700)) (node (lf 102816082649227) (lf 6862972505321892069400) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 981890277923455040) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957302051044) (lf 1004423674591936554) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14295408787) (lf 783715955829489692) (lf 1062942977796407338) (lf 14295408787)) (node (lf 63225878470707) (lf 9298275989428408090648) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 9150566958536455831630) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 990900782491205702) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 1008922871206674467) (lf 1062970465587101788) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 7822203205952626606120) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 1004418174752014344) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 6272631652368769122316) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 846758100785922068) (lf 13355835527)) (node (lf 88859811120685952419553314) (lf 1116971880478769168) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940561512599404548) (lf 9150566940944269787182) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 882810541331480612) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706443) (lf 3375485) (lf 8707628905994274553894) (lf 13892706443)) (node (lf 4093992973) (lf 9297978751853001097240) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 882810542673657912) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282175639) (lf 1080956280485314600) (lf 7453367412465659838520) (lf 12282175639)) (node (lf 12416606373) (lf 9150368772665060474908) (lf 12416606373) (lf 12416606373)) (node (lf 14832804037) (lf 9150666041026793046100) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 122610311200848) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 6198790635077291409424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9150449853405433495704) (lf 7822284270745919422504) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 123709890978005) (lf 860285394758287372) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018081) (lf 8707610877302113878028) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 7453331359479384997900) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 9150287701274697891856) (lf 1564815) (lf 1564815)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 122604942589964) (lf 778319) (lf 778319))) (node (node (lf 10268844169) (lf 3391821) (lf 6936741473815424745508) (lf 10268844169)) (node (lf 3825541159) (lf 9150666003643397701648) (lf 3825541159) (lf 3825541159)) (node (lf 13289160840) (lf 7896134305132256542774) (lf 13289160840) (lf 13289160840)) (node (lf 13282160193960349040680) (lf 860280998456541222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 864780748316999696) (lf 1062940778772955174) (lf 1204243)) (node (lf 855780147877691534) (lf 1116976278525280280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 1008922871206674508) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 990895278490615868) (lf 16577880275) (lf 16577880275))) (node (node (lf 720660063086346376) (lf 102265520750650) (lf 8707773033276978577468) (lf 720660063086346376)) (node (lf 93696104730989123407855638) (lf 1080949679992700956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885273) (lf 105015306608690) (lf 8120885273) (lf 8120885273)) (node (lf 17249050845) (lf 6272523563778688778248) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 8707854071681992327180) (lf 1409359877)) (node (lf 12953329821) (lf 783705505100316688) (lf 12953329821) (lf 12953329821)) (node (lf 532543) (lf 8855274920576303972398) (lf 532543) (lf 532543)) (node (lf 876647) (lf 882810540257738772) (lf 876647) (lf 876647))) (node (node (lf 13624369291) (lf 3391835) (lf 828752498369429540) (lf 13624369291)) (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 981897982089117834) (lf 8265069188806141919290) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1062972118746890278) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 783715955561054232) (lf 7305757423382114566186) (lf 46731190542357)) (node (lf 335889) (lf 8855401009271242670104) (lf 335889) (lf 335889)) (node (lf 133605092925651) (lf 1135039055815114828) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072805) (lf 1004423676336767044) (lf 2072805) (lf 2072805))) (node (node (lf 14698111115) (lf 116553870311459) (lf 111057654382666) (lf 14698111115)) (node (lf 31339772715033) (lf 8265105201110486532124) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 860285394489851912) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 6936804508817045258248) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 8707610881700160389140) (lf 11074183301)) (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119008) (lf 1135002771931103278) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 1062930883168428052) (lf 1990851) (lf 1990851))) (node (node (lf 85771571798148) (lf 3260777) (lf 909817291662245924) (lf 85771571798148)) (node (lf 837765199679471754) (lf 7822203197156533583896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 7896134310629814681664) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 882810542271004722) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 864780749122306076) (lf 846774593460338738) (lf 10268876933)) (node (lf 11289920815357025861650) (lf 8264898035527627112476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 9298167932724164952142) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1062972120894373958) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 1080981569252753494) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184567) (lf 9150368779262130241576) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 1062954524547579912) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 7305649320498383061004) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8707773011286746021908) (lf 1122313)) (node (lf 96218610196615) (lf 8855364976076177129488) (lf 96218610196615) (lf 96218610196615)) (node (lf 14295801989) (lf 9298239972726016966702) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 909832139095752740) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3506557) (lf 7231952430489609371686) (lf 1187857)) (node (lf 303117) (lf 8264979098121896673304) (lf 303117) (lf 303117)) (node (lf 100949364644900102929432590) (lf 8855419045659984740416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194665) (lf 105015709139000) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159239) (lf 837765199141748782) (lf 909828285167910968) (lf 12282159239)) (node (lf 1548467) (lf 7084387479601361141788) (lf 1548467) (lf 1548467)) (node (lf 990909030104334484) (lf 9150566962934502342742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 990907373118521426) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 7084234350616960499728) (lf 778273) (lf 778273)) (node (lf 94905178124558541550665754) (lf 8855301938875533361192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 1004403881369075724) (lf 121510733455517) (lf 121510733455517)) (node (lf 17248821441) (lf 765688907835981836) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 8707709956493916209164) (lf 1335429)) (node (lf 2214830105) (lf 6862945479326081286160) (lf 2214830105) (lf 2214830105)) (node (lf 8389107741) (lf 9150548923247225389096) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1062972117002059788) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3408207) (lf 765702101975515172) (lf 1138699)) (node (lf 57727112241161) (lf 6420169582758764707864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 828753597277077542) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 1008913528579162128) (lf 8707854085975643488294) (lf 5570453523)) (node (lf 8781505959233624260750) (lf 8265069170114444247064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078771788) (lf 981902372551442508) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16712098005) (lf 1062952873400983612) (lf 16712098005) (lf 16712098005))) (node (node (lf 828750302635262088) (lf 1008908582051905594) (lf 8707809062073997606972) (lf 828750302635262088)) (node (lf 135802102669479) (lf 7896134290838605381660) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967193) (lf 115461539487826) (lf 8120967193) (lf 8120967193)) (node (lf 16980484285) (lf 6272631650169745866760) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 6567779561946705330196) (lf 2483134469)) (node (lf 15100813465) (lf 8264925050528321617936) (lf 15100813465) (lf 15100813465)) (node (lf 1581247) (lf 7822284274044454305838) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581))) (node (node (lf 1946296333) (lf 3375457) (lf 7453331372673524531236) (lf 1946296333)) (node (lf 101166412513444) (lf 7600815246673852039192) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535388921925) (lf 8855446063959214129210) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 860290894329774122) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981044251920580612) (lf 1008889885857439768) (lf 8707709972986590625834) (lf 10182981044251920580612)) (node (lf 925713) (lf 8855419023669752184856) (lf 925713) (lf 925713)) (node (lf 133605361377491) (lf 8855392031758801862734) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 1062957277017636932) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944730714125) (lf 954876381639639118) (lf 1062960569982451786) (lf 15944730714125)) (node (lf 66524816023593) (lf 8265123215508996046876) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 1004406080123928584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 8707709954294892953608) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 8117333085738890510356) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 8265006115321614434320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 860280998322323492) (lf 1876069) (lf 1876069))) (node (node (lf 5301723147) (lf 3285391) (lf 8117513238520078680100) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 9150368770466037219352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 9150512907644345892928) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295474325) (lf 1080953531236483100) (lf 990889781536456754) (lf 14295474325)) (node (lf 12550824083) (lf 6862972507520915324956) (lf 12550824083) (lf 12550824083)) (node (lf 6241820693) (lf 8855401042256591503444) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 990902975072010314) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506840682637) (lf 1080983768276009050) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 8855256902879259574312) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 666609717040283660) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 8117306059743079727116) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 1062930883168501780) (lf 9740061028098481635332)) (node (lf 100617059360903) (lf 8855391997673941401616) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504854511682) (lf 7822257256844736544822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 122606553006116) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957261) (lf 3408255) (lf 8707691956389057855526) (lf 5435957261)) (node (lf 892941) (lf 7822284261949826400280) (lf 892941) (lf 892941)) (node (lf 131405532684431) (lf 9150666030031676768320) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 990896933730746424) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677910037) (lf 927837191689322542) (lf 101162049732664) (lf 1677910037)) (node (lf 12685090965) (lf 9297996768450533867548) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1062964973599031378) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 7895891089861657165840) (lf 1319067) (lf 1319067)) (node (lf 138001394393259) (lf 963862685006004264) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 882782499154460684) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 6936777489418304241676) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 7453313345080875483148) (lf 90117)) (node (lf 1269911) (lf 6198808649475800924176) (lf 1269911) (lf 1269911)) (node (lf 9224227823600260169882) (lf 8855364989270316662824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 1004413776973873164) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 92919001325703) (lf 3260743) (lf 7453232293481722200100) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 9150548910053085855760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 7822284278442500816950) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 8707709970787567370278) (lf 88520417976457)) (node (lf 11068532865973654683660) (lf 9150449835259330035736) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8781650092016033906830) (lf 981897974504865868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 882810542942093372) (lf 1990771) (lf 1990771))) (node (node (lf 84626873552489231146975240) (lf 1080959579020197934) (lf 7453367414664683094076) (lf 84626873552489231146975240)) (node (lf 1548453) (lf 8855301932278463594524) (lf 1548453) (lf 1548453)) (node (lf 1108007568553853078) (lf 9150666044325327929434) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227422780) (lf 122610311299164) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1597575) (lf 3375389) (lf 909804095912099852) (lf 1597575)) (node (lf 4362346521) (lf 8043537100045640073232) (lf 4362346521) (lf 4362346521)) (node (lf 16980091067) (lf 9150666016837537234984) (lf 16980091067) (lf 16980091067)) (node (lf 140752589668572) (lf 1004396185324437524) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9597722763) (lf 3244369) (lf 7748434241857140441124) (lf 9597722763)) (node (lf 57728185999397) (lf 7895909108658213191704) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 864793388137316410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1004411579695415334) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 7231952432688632627242) (lf 12013723795)) (node (lf 4362461225) (lf 8043735262827291246616) (lf 4362461225) (lf 4362461225)) (node (lf 63228026216531) (lf 1008926169741606988) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582629) (lf 107764957970500) (lf 16980582629) (lf 16980582629))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 909834883848290372) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 9298086840443081441308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 630578720997998600) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 6272640657369000624136) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 7748371182666264117268) (lf 9463472261)) (node (lf 303139) (lf 8855256889685120040976) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 9298023799943902789678) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 990896931314827284) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3539297) (lf 8707709969688055742500) (lf 86321394720907)) (node (lf 3959808043) (lf 9150341748868272947224) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 927847081589702720) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 1004413778987139114) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108257235091) (lf 1116976278524944408) (lf 93465468338218) (lf 117108257235091)) (node (lf 11216124835161132302352) (lf 9298167903037351002136) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8929188018558074372242) (lf 9298122896727891165262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 122608834707526) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127537679366701088780) (lf 1080977171206242382) (lf 129749620686928) (lf 85837127537679366701088780)) (node (lf 11511308769138242289688) (lf 7084333443002902364200) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 53332555817037) (lf 909832137216704520) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023615) (lf 666609716033650700) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 828743700665794580) (lf 11208302727)) (node (lf 30239724216359) (lf 963849490866470928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1004403882979688484) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3539321) (lf 1062939679261524004) (lf 11745239183)) (node (lf 4093992997) (lf 8264961083723387158552) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947084) (lf 9150539929242110165056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1062954527366152242) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 92369916100648) (lf 7748479288848530505784) (lf 5838921751)) (node (lf 133603213598867) (lf 8043564128240474112028) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295916741) (lf 8855446078252865290324) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 1062960569982378058) (lf 8389615707) (lf 8389615707))) (node (node (lf 6936696433977169445004) (lf 1117024662070427760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288604825) (lf 9150422822457658785832) (lf 106115288604825) (lf 106115288604825)) (node (lf 51132995575837) (lf 860278797688422412) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050849) (lf 6936723446222775697420) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 8707691942095406694412) (lf 90119)) (node (lf 1237135) (lf 7895909104260166680592) (lf 1237135) (lf 1237135)) (node (lf 68723839311931) (lf 8265096200508301541416) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1004423672578670604) (lf 794719) (lf 794719))) (node (node (lf 10268778629) (lf 3195211) (lf 747687705076613156) (lf 10268778629)) (node (lf 31338833174565) (lf 8855446040869469945872) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1062954526426628132) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87970662170764) (lf 878297594512916496) (lf 909818391173873702) (lf 87970662170764)) (node (lf 131403384971431) (lf 963853888912982040) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 1135020364117164108) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056435) (lf 1004411581171810364) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 1080963977066709046) (lf 8707746011679214305340) (lf 101715094446217)) (node (lf 1499191) (lf 963856087936237596) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 9298276037806919712880) (lf 5839167513) (lf 5839167513)) (node (lf 139105067180253) (lf 129749620686943) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3359007) (lf 76972793921548) (lf 1335443)) (node (lf 6510092321) (lf 9297915697060171284496) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472861) (lf 7822239238048180518958) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668512) (lf 860290892853379092) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 11476787339) (lf 3293523) (lf 7305739405685070168100) (lf 11476787339)) (node (lf 7046766601) (lf 9150287705672744402968) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461643) (lf 8855301948771138011194) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 756694357796782104) (lf 828755796904312874) (lf 14161436819)) (node (lf 7583834159) (lf 9298113859841822457880) (lf 7583834159) (lf 7583834159)) (node (lf 102158438020455122562727954) (lf 1117015860944044108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2040037) (lf 1004418178778546244) (lf 2040037) (lf 2040037))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 1062957271447371844) (lf 12550627475)) (node (lf 35737953558569) (lf 8855392004271011168284) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 860277697908342792) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 6789167505832317108232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 6789149498030877360148) (lf 10000375941)) (node (lf 1351843) (lf 8855274904083629555728) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1008901980485681198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 81370840555540) (lf 1990891) (lf 1990891))) (node (node (lf 79174300680324) (lf 3342691) (lf 882795693897973796) (lf 79174300680324)) (node (lf 129205167055019) (lf 7084333434206809341976) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 1008911876090331200) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168874) (lf 105014769811498) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 6936804531906789441586) (lf 86321931657349)) (node (lf 63225610002451) (lf 6420223628153316507676) (lf 63225610002451) (lf 63225610002451)) (node (lf 6241820755) (lf 9298140911126400680014) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 1008922875703066708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711622839) (lf 7895990182247599030312) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 990896930509520904) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 6789140486433576091660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 8707709960891962720276) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 7896134284241535614992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1004410480049553444) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3391869) (lf 6789203551122010554406) (lf 11745222791)) (node (lf 7315365931) (lf 7084387477402337886232) (lf 7315365931) (lf 7315365931)) (node (lf 44535523139655) (lf 8855401031261475225664) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 882806688410271800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 1080971124227833896) (lf 882806687403638840) (lf 14429659287)) (node (lf 1515699) (lf 819740899189112860) (lf 1515699) (lf 1515699)) (node (lf 121510330671253) (lf 9298239993616737894484) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 12818645072) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414155484147122316) (lf 6420151563962208682000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1531963) (lf 7896071247040891846696) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1004400582834143244) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018049) (lf 6789167508031340363788) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 846753701128798220) (lf 1106053)) (node (lf 1826959) (lf 9297861653864642740240) (lf 1826959) (lf 1826959)) (node (lf 4362575901) (lf 8043744278822639026216) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1062926485121654796) (lf 1843423) (lf 1843423))) (node (node (lf 11342585993) (lf 3457357) (lf 7231889378995314442276) (lf 11342585993)) (node (lf 7046766631) (lf 9298239956233342550032) (lf 7046766631) (lf 7046766631)) (node (lf 13289160840) (lf 8265069186607118663734) (lf 13289160840) (lf 13289160840)) (node (lf 13282196222757368004648) (lf 1004396186532397094) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812111379) (lf 878307490117713936) (lf 945847188192903206) (lf 1812111379)) (node (lf 1071961176664260774) (lf 1134990677303197720) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 1080980466318344268) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315731) (lf 1004423675799896124) (lf 16846315731) (lf 16846315731))) (node (node (lf 828750302635278484) (lf 927843788759089210) (lf 990895278289190972) (lf 828750302635278484)) (node (lf 93696104730989123407757334) (lf 1116978477548535836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967253) (lf 105015709261880) (lf 8120967253) (lf 8120967253)) (node (lf 141304224653533) (lf 6789032397843495747592) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 1062926485121990668) (lf 2483101701)) (node (lf 15100813469) (lf 7600842263873569800208) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 9150422825756193669166) (lf 516155) (lf 516155)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3490139) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 101716168335497) (lf 6862945483724127797272) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053955576127045770) (lf 8265105217603160948794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 860285396771553322) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 7453331375972059414570) (lf 10182728842672787832836)) (node (lf 925737) (lf 9150548914451132366872) (lf 925737) (lf 925737)) (node (lf 118211795902611) (lf 7896161339924160348238) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072789) (lf 107764958167108) (lf 2072789) (lf 2072789))) (node (node (lf 14698373275) (lf 117653516156963) (lf 1062960569982255178) (lf 14698373275)) (node (lf 66524279136297) (lf 8855401011470265925660) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 1004400582565707784) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 828737105206640648) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 6789167512429386874900) (lf 13221666949)) (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1062972117538930708) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3309929) (lf 8707773020082839044132) (lf 1171471)) (node (lf 1053944579064422562) (lf 7895990173451506008088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625501773) (lf 8043708263219759530048) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 1004410480989077554) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235077) (lf 927831143905607708) (lf 882803390479368242) (lf 117108257235077)) (node (lf 12550856883) (lf 8855193845887406506012) (lf 12550856883) (lf 12550856883)) (node (lf 51132995624981) (lf 9150666037728258162766) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 122609103142986) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 1135024764781297750) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614297257) (lf 9297942731852075089960) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 1062924286098661384) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 7453223273088327909388) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 81370840432660) (lf 22541666230281)) (node (lf 127005338443943) (lf 9150512881256066826256) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 9298276001523035996206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 909817291058266148) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3539325) (lf 7453313359374526644262) (lf 5435957263)) (node (lf 892965) (lf 8855274908481676066840) (lf 892965) (lf 892965)) (node (lf 131405532717255) (lf 8855446067257749012544) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194641) (lf 122607895183416) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642887) (lf 864786796906020910) (lf 909828286778523704) (lf 14429642887)) (node (lf 1466533) (lf 7822257242551085383708) (lf 1466533) (lf 1466533)) (node (lf 1761367) (lf 9298140915524447191126) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 1004423677276291154) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 684626313297985552) (lf 778267) (lf 778267)) (node (lf 94905178124558541550600218) (lf 9150449844055423057960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 846753702135431180) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 8117333081340843999244) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 7453367388276404027404) (lf 1597573)) (node (lf 2214830097) (lf 7084306408210998558736) (lf 2214830097) (lf 2214830097)) (node (lf 12953559227) (lf 8855419032465845207080) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 860277698713649172) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3457359) (lf 7748398213060121411620) (lf 2885787659)) (node (lf 3825541157) (lf 7084252369413516525592) (lf 3825541157) (lf 3825541157)) (node (lf 50033081294923) (lf 8265105215404137693238) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795))) (node (node (lf 10134659219) (lf 1080943082922598416) (lf 1062940778773151782) (lf 10134659219)) (node (lf 385065) (lf 8855364980474223640600) (lf 385065) (lf 385065)) (node (lf 12396716465226540220432) (lf 1008923970718318668) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040051) (lf 891820491177246788) (lf 2040051) (lf 2040051))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 990895279094595644) (lf 1269787)) (node (lf 100617327796375) (lf 8043708243428550230044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 120959097626716) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 6789140484234552836104) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 6789140490831622602772) (lf 4630618117)) (node (lf 12953329809) (lf 8855220860888101011472) (lf 12953329809) (lf 12953329809)) (node (lf 1564859) (lf 7896071250339426730030) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3408225) (lf 846766895268331556) (lf 42333143965709)) (node (lf 92919873962120) (lf 7822176175558769311768) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132727140427) (lf 9150593969139103825978) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 882810541734133802) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981046450943836164) (lf 1008895936929988632) (lf 882798992432857130) (lf 10182981046450943836164)) (node (lf 4362412049) (lf 9150566928849641881624) (lf 4362412049) (lf 4362412049)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 1062957271447494724) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025429) (lf 963883580894396494) (lf 115455700910160) (lf 33537051025429)) (node (lf 66524816023577) (lf 8855446047466539712540) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 1062924286098735112) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 765693307493105684) (lf 4764803079)) (node (lf 11342749829) (lf 8855301925681393827856) (lf 11342749829) (lf 11342749829)) (node (lf 1614019) (lf 8855392014166615818286) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1004396186398179364) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301723143) (lf 3482023) (lf 945846088681275428) (lf 5301723143)) (node (lf 352293) (lf 9297942723055982067736) (lf 352293) (lf 352293)) (node (lf 51132458639373) (lf 9298086860234290741312) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1004418177570586674) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822122132367603810436) (lf 1116982328255512604) (lf 1062947375842918450) (lf 7822122132367603810436)) (node (lf 16308986035) (lf 7084333436405832597532) (lf 16308986035) (lf 16308986035)) (node (lf 5704818709) (lf 9150548947436481200212) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259417144) (lf 1004423676739420234) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386137229) (lf 1080987066810892384) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 9150404808059149271080) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057741) (lf 1004384090159480844) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 738667311682322444) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061028098951421958) (lf 3293509) (lf 6272640672762163413028) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 9150539902853831098384) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 8855274924974350483510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 945860936114782244) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957257) (lf 3441023) (lf 7453331373773036159014) (lf 5435957257)) (node (lf 4093943821) (lf 7896071238244798824472) (lf 4093943821) (lf 4093943821)) (node (lf 1071978770998051014) (lf 9298239982621621616704) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186156) (lf 122607895380024) (lf 16175186156) (lf 16175186156))) (node (node (lf 31337759285257) (lf 954858789453594670) (lf 1062950674377605176) (lf 31337759285257)) (node (lf 1548473) (lf 7600923335263932383260) (lf 1548473) (lf 1548473)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 1062964968028889170) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 8264825971336519286800) (lf 1319063) (lf 1319063)) (node (lf 7010609527555859234970) (lf 1008898681950797864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 1004410478438940684) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 801717706465624076) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 828739302619283468) (lf 155653)) (node (lf 1269903) (lf 6862891436130552741904) (lf 1269903) (lf 1269903)) (node (lf 1548349) (lf 9150512894450206359592) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 122604942393356) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11342520455) (lf 3293511) (lf 747687703466000420) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 9298122862643030704144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 8043645207327418089526) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 105014367158308) (lf 15503777959) (lf 15503777959))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 882796793409601574) (lf 720655664502898824)) (node (lf 1433647) (lf 9298023787849274884120) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1008919572671742028) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896979) (lf 882808887433527356) (lf 7986896979) (lf 7986896979))) (node (node (lf 84122774184073) (lf 1116988376039227438) (lf 882808886426894396) (lf 84122774184073)) (node (lf 1548437) (lf 9150449837458353291292) (lf 1548437) (lf 1548437)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 1062970465587028060) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3391773) (lf 8707773006888699510796) (lf 1204363)) (node (lf 6509830169) (lf 8264898028930557345808) (lf 6509830169) (lf 6509830169)) (node (lf 139100906021021) (lf 9298239969427482083368) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958095008) (lf 1004400583371014164) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403029131) (lf 3293521) (lf 801730900605157412) (lf 10403029131)) (node (lf 57727112224777) (lf 8043483061248158040088) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 7600923351756606799930) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 7453313361573549899818) (lf 14161207443)) (node (lf 3154452497) (lf 8265096191712208519192) (lf 3154452497) (lf 3154452497)) (node (lf 50033618214931) (lf 1080983764853276748) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582613) (lf 122608700489796) (lf 16980582613) (lf 16980582613))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 8707773037675025088580) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 7896161312436369653788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 1004379691844468744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056863) (lf 6567788562548890320904) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 8117306064141126238228) (lf 10000343173)) (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 927837185985052718) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 990873288258060308) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 3162467) (lf 882795692287361060) (lf 86321394720901)) (node (lf 3959775243) (lf 9297915701458217795608) (lf 3959775243) (lf 3959775243)) (node (lf 42336231399437) (lf 954868679756578880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 122606955659306) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 1062942977796210730) (lf 10537312403)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 8265123242996786741326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 945864786217418822) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 990907373722501202) (lf 85837127663781805736280084)) (node (lf 12953526455) (lf 783718699239850024) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 1004413776705437704) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 8707529812508821061644) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 828743702276407316) (lf 13355786375)) (node (lf 30239321546759) (lf 1008885487811264528) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940565911115702338) (lf 8265123225404600696878) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 860290893927120932) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892722831) (lf 3187075) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 2885984269) (lf 8855256894083166552088) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939107644646129676) (lf 9298113881832055013440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 1062972119552196658) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 927833893154439208) (lf 846777891995222072) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 1062972121162809418) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 1135039058432458864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 136902151184553) (lf 864783492532666408) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718556701) (lf 1004393985764278284) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 747674509326467084) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3522827) (lf 7231970430594467725324) (lf 155655)) (node (lf 1564823) (lf 8264843985735028801552) (lf 1564823) (lf 1564823)) (node (lf 4094124061) (lf 8855392010868080934952) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 105012756545548) (lf 778331) (lf 778331))) (node (node (lf 11342520453) (lf 3260747) (lf 8707610890496253411364) (lf 11342520453)) (node (lf 22542605918217) (lf 9150593946049359642640) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356277897) (lf 9298023804341949300790) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 1062939679261450276) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 87970662170760) (lf 878301992559493136) (lf 8707773021182350671910) (lf 87970662170760)) (node (lf 131403384971407) (lf 1008889885857775640) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412305) (lf 963886874261880908) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990867) (lf 1004413780195098684) (lf 1990867) (lf 1990867))) (node (node (lf 101715631349897) (lf 1080971125167358006) (lf 8707755018878469062716) (lf 101715631349897)) (node (lf 31339772796967) (lf 981870486714155036) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 122605479125012) (lf 8120967255) (lf 8120967255)) (node (lf 139105067180221) (lf 129757338239080) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 1062926485121794060) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 6715398548333900709904) (lf 10805813401) (lf 10805813401)) (node (lf 16980091037) (lf 7084387489496965791790) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 846758100181942292) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3342675) (lf 828752496758816804) (lf 13624270987)) (node (lf 57728185999369) (lf 9297861658262689251352) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314768011) (lf 9150449853951027707962) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 122606687420454) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 756688304778575896) (lf 8707691958588081111082) (lf 7748434236364146507923)) (node (lf 7583686673) (lf 8043744270026546003992) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020456222074355730) (lf 1135030259721961548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2040021) (lf 990899682979577924) (lf 2040021) (lf 2040021))) (node (node (lf 14698111123) (lf 1116999922857476160) (lf 1062957271447568452) (lf 14698111123)) (node (lf 35737953558553) (lf 9298113862040845713436) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 1004392885984198664) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 6936741458422261956616) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 6936723450620822208532) (lf 11074117765)) (node (lf 1368227) (lf 9150422809263519252496) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545760) (lf 1080959575597350958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925315) (lf 122605479460884) (lf 1925315) (lf 1925315))) (node (node (lf 85771571798154) (lf 3178857) (lf 8707745998485074772004) (lf 85771571798154)) (node (lf 129204361715851) (lf 783709903146827800) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140421) (lf 1080969471202000960) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554371817700) (lf 122606955855914) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10537345173) (lf 819744752848519196) (lf 7231952437086679138354) (lf 10537345173)) (node (lf 63225878437907) (lf 7084306414808068325404) (lf 63225878437907) (lf 63225878437907)) (node (lf 5704933445) (lf 8855446074954330406990) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 122608834904134) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 1008923975214694486) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719529) (lf 8264925063722461151272) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 1004423672310235144) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 6936714439023520940044) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 882786897804951572) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 8043708236831480463376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 9150593962542034059310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876165) (lf 891817740586237988) (lf 1876165) (lf 1876165))) (node (node (lf 13892968591) (lf 3416479) (lf 801732000116785190) (lf 13892968591)) (node (lf 7315218445) (lf 7896044216647034552344) (lf 7315218445) (lf 7315218445)) (node (lf 61028331806795) (lf 9150548936441364922432) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 1004410481391730744) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 1116985077504344104) (lf 882806689014251576) (lf 12282159251)) (node (lf 12685041829) (lf 7822239228152575868956) (lf 12685041829) (lf 12685041829)) (node (lf 14832803989) (lf 8265123247394833252438) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 14966128720) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 6715299469142098378768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064487979) (lf 8043645199630836695080) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 860288693293219852) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 6936741460621285212172) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 7748479264659274694668) (lf 1138821)) (node (lf 8191210140627507527822) (lf 6420223621556246741008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389140541) (lf 8265105207707556298792) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 1062954524816015372) (lf 1827035) (lf 1827035))) (node (node (lf 11342651529) (lf 3490125) (lf 7305676355290286866468) (lf 11342651529)) (node (lf 31338833174537) (lf 9298275985030361579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 1622152) (lf 8855392018564662329398) (lf 1622152) (lf 1622152)) (node (lf 13282196226605860044840) (lf 1004400584578973734) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3422724115) (lf 927831143100301328) (lf 8707809049979369701414) (lf 3422724115)) (node (lf 1071961176664260750) (lf 7896134288639582126104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 1117009263874179148) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 105015977771068) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 954865386523361338) (lf 103361072988220) (lf 828746454143238280)) (node (lf 101717107957927) (lf 1134992876326453276) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256153) (lf 105015977697340) (lf 6510256153) (lf 6510256153)) (node (lf 141304224653501) (lf 6936606350433440595976) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 6125057704176870785044) (lf 4630585349)) (node (lf 10805780625) (lf 7822203192758487072784) (lf 10805780625) (lf 10805780625)) (node (lf 516151) (lf 864786791067549742) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004410478975811604) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7231970443788607258660) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 7084306412609045069848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173196812426) (lf 9150548933142830039098) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1004400584847409194) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 864780748853870616) (lf 846770193803214890) (lf 83418980732527781374738436)) (node (lf 532497) (lf 9298122867041077215256) (lf 532497) (lf 532497)) (node (lf 133605361361107) (lf 8043735292514105196622) (lf 133605361361107) (lf 133605361361107)) (node (lf 1876181) (lf 107759119622212) (lf 1876181) (lf 1876181))) (node (node (lf 8043618171440365453450) (lf 123151745384483) (lf 8707809069770579001418) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 9150548916650155622428) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 860288693024784392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 8707691939896383438856) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 6936741465019331723284) (lf 13221798021)) (node (lf 2751766533) (lf 7896071233846752313360) (lf 2751766533) (lf 2751766533)) (node (lf 581699) (lf 8855364992568851546158) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 860278799299035172) (lf 1597603) (lf 1597603))) (node (node (lf 3154255887) (lf 3342697) (lf 90166933454884) (lf 3154255887)) (node (lf 1053937981793255562) (lf 8264925054926368129048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132727140365) (lf 8265069192104676802624) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960495) (lf 891817741525762098) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 963859940924637212) (lf 909824988243640370) (lf 14295441557)) (node (lf 12282388627) (lf 9150341751067296202780) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 8043744303011894837332) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 945866985240674378) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1008926174237950042) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297241) (lf 7084369471799921393704) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555767885) (lf 1062972116733624328) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 738667310071709708) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 1062930883168305172) (lf 9739988966106397196292)) (node (lf 100616656707719) (lf 7896161305839299887120) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1004413778584485924) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957193) (lf 3359103) (lf 828753596270444582) (lf 1140957193)) (node (lf 499725) (lf 9150422813661565763608) (lf 499725) (lf 499725)) (node (lf 113813078204559) (lf 9150593972437638709312) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 945860937456959544) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429905047) (lf 878307492130979886) (lf 945857082321141816) (lf 14429905047)) (node (lf 1466517) (lf 8264979100320919928860) (lf 1466517) (lf 1466517)) (node (lf 5839151175) (lf 8855446079352376918102) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 115455701016658) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 7600743184681767469072) (lf 778263) (lf 778263)) (node (lf 103916399648939) (lf 9298023796645367906344) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 1004406080392364044) (lf 139103322218709) (lf 139103322218709)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 882782498147827724) (lf 1138823)) (node (lf 4362346525) (lf 756683907336044560) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187741) (lf 8855446054063609479208) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510321745) (lf 1004392886789505044) (lf 6510321745) (lf 6510321745))) (node (node (lf 5033271307) (lf 3490127) (lf 8117333094534983532580) (lf 5033271307)) (node (lf 2751766537) (lf 702645109854011416) (lf 2751766537) (lf 2751766537)) (node (lf 58829979639883) (lf 8855446061760190873654) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 860290894061338662) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 6936777505910978658346) (lf 10403094675)) (node (lf 532527) (lf 9150512885654113337368) (lf 532527) (lf 532527)) (node (lf 12396716473473078755344) (lf 1080981565829988428) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980533461) (lf 1004411581708681284) (lf 16980533461) (lf 16980533461))) (node (node (lf 3959660571) (lf 105564055633984) (lf 8707854098070271393852) (lf 3959660571)) (node (lf 135801968418983) (lf 8265069172313467502620) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 14966128703) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 6936714436824497684488) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 6936714443421567451156) (lf 2483200005)) (node (lf 15100813457) (lf 9150368766067990708240) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 122605479264276) (lf 1990885) (lf 1990885))) (node (node (lf 5167521805) (lf 3473761) (lf 7748479277853414228004) (lf 5167521805)) (node (lf 101166412513416) (lf 7895963151853741735960) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928820162635) (lf 9298167921729048674362) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501005) (lf 1004410480452206634) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981046451145187332) (lf 1008889885857701912) (lf 8707746001783609655338) (lf 10182981046451145187332)) (node (lf 7583834153) (lf 9298140881439586730008) (lf 7583834153) (lf 7583834153)) (node (lf 133605092909203) (lf 8265105228598277226574) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 1062972120760156228) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 1008919577168183374) (lf 1062964968028782672) (lf 33537050976269)) (node (lf 66524279021593) (lf 9150593952646429409308) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 1004410478170505224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 6051198665889813790732) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 8707628896098669903892) (lf 4765048839)) (node (lf 15369314469) (lf 9150449830861283524624) (lf 15369314469) (lf 15369314469)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 860285396368900132) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301985295) (lf 3252619) (lf 8707809048879858073636) (lf 5301985295)) (node (lf 499755) (lf 7084369463003828371480) (lf 499755) (lf 499755)) (node (lf 59928551661581) (lf 7896161332227578953792) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 783718705078321192) (lf 7231970454783723536440) (lf 3691192343)) (node (lf 102816619585683) (lf 783712102170083356) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 9298122900026426048596) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 111063493050442) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506572181645) (lf 1080987068958376032) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416524441) (lf 7084387486198430908456) (lf 12416524441) (lf 12416524441)) (node (lf 53332555702301) (lf 860277698176778252) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657838145) (lf 8707601870102859120652) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061028098951421956) (lf 3342661) (lf 6789149506826970382372) (lf 9740061028098951421956)) (node (lf 6715398561535624495238) (lf 8043744265628499492880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 9150422830154240180278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1004418176631062564) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088337) (lf 3506559) (lf 846767994779959334) (lf 5436088337)) (node (lf 7315365925) (lf 8043645190834743672856) (lf 7315365925) (lf 7315365925)) (node (lf 999912930287337614) (lf 9298276011418640646208) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 1062954527768805432) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677893641) (lf 981880387217866798) (lf 945857083797553208) (lf 1677893641)) (node (lf 1515685) (lf 7822284264148849655836) (lf 1515685) (lf 1515685)) (node (lf 1108007568553951430) (lf 9298239994716249522262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 8855121781696298680336) (lf 1319055) (lf 1319055)) (node (lf 9224227824150620029098) (lf 1080956277062467624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 891817738975625228) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 8117396131735627300876) (lf 286725)) (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 4362575931) (lf 7896161319033439420456) (lf 4362575931) (lf 4362575931)) (node (lf 1135030266232471708) (lf 1004418175020449804) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 92918464454789) (lf 3342663) (lf 7748380198661611896868) (lf 92918464454789)) (node (lf 1384489) (lf 8265123208911926280208) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 8265006136212335362102) (lf 14430036103) (lf 14430036103)) (node (lf 1108016365720617126) (lf 90166933577764) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 720655664502898824) (lf 756694357259911184) (lf 8707745999584586399782) (lf 720655664502898824)) (node (lf 3154468903) (lf 927825091357147160) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 1080977167783411788) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 1004410481660166204) (lf 7718199347) (lf 7718199347))) (node (node (lf 101715094462601) (lf 1116999921649516590) (lf 8117450201319434911804) (lf 101715094462601)) (node (lf 1351829) (lf 927827290380402716) (lf 1351829) (lf 1351829)) (node (lf 6510272597) (lf 9298240000213807661152) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025498287898684) (lf 1062972122370768988) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 1335435) (lf 3490077) (lf 945832893065330700) (lf 1335435)) (node (lf 4362346513) (lf 8855193839290336739344) (lf 4362346513) (lf 4362346513)) (node (lf 12953559197) (lf 9298275998224501112872) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 860288693830090772) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476770955) (lf 3162451) (lf 6936804524210208047140) (lf 11476770955)) (node (lf 3825541129) (lf 8264843990133075312664) (lf 3825541129) (lf 3825541129)) (node (lf 129207314800843) (lf 7822284280641524072506) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 122606687223846) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 734172511369134104) (lf 828755795293700138) (lf 12013756563)) (node (lf 7583686697) (lf 8855392002071987912728) (lf 7583686697) (lf 7583686697)) (node (lf 102157552558725185994768402) (lf 1135026961187029068) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072825) (lf 945863686705791044) (lf 2072825) (lf 2072825))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 990899676335702084) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 8043735265026314502172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 860268901815189512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 6936723444023752441864) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 738671709728833556) (lf 11074084997)) (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 141300197728441) (lf 954858784151928878) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1004423673115541524) (lf 1892547) (lf 1892547))) (node (node (lf 702640716170477700) (lf 3195235) (lf 7748515306650433257508) (lf 702640716170477700)) (node (lf 7181131819) (lf 6715398552731947221016) (lf 7181131819) (lf 7181131819)) (node (lf 59929625469003) (lf 963875879145537600) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 1004418177033715754) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108525670547) (lf 756694358065217564) (lf 8707854088174666743850) (lf 117108525670547)) (node (lf 32439284424723) (lf 9298239960631389061144) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 8855419053356566134862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1004418178912763974) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 963886879429279828) (lf 1062964968028962898) (lf 85837127663781805736280076)) (node (lf 12416639145) (lf 7600842277067709333544) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 122604673957896) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 6125057699778824273932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8707691946493453205524) (lf 11208351879)) (node (lf 56628540153895) (lf 1080943082922934288) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953868503918561476612) (lf 8855419035764380090414) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1941733) (lf 1004406082002976804) (lf 1941733) (lf 1941733))) (node (node (lf 11745222795) (lf 3219847) (lf 765703203097755686) (lf 11745222795)) (node (lf 7315218469) (lf 9150404799263056248856) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114897932) (lf 8043744292016778559552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1004406083345154104) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 1008898686447255592) (lf 8707709980683172020280) (lf 10268893319)) (node (lf 12685090995) (lf 8855220867485170778140) (lf 12685090995) (lf 12685090995)) (node (lf 14295916693) (lf 9298167936022699835476) (lf 14295916693) (lf 14295916693)) (node (lf 8255332443) (lf 122609640030288) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414157133615939732) (lf 5756068777307456864272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184537) (lf 7600923341861002149928) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718491165) (lf 860280996711710732) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 747674510937079820) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 7305757406889440149516) (lf 155659)) (node (lf 1826967) (lf 8855139796094808195088) (lf 1826967) (lf 1826967)) (node (lf 8389107771) (lf 9150539916047970631720) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 76972794044428) (lf 778327) (lf 778327))) (node (node (lf 92919001391241) (lf 3375437) (lf 6789167521225479897124) (lf 92919001391241)) (node (lf 57727112241189) (lf 9298167898639304491024) (lf 57727112241189) (lf 57727112241189)) (node (lf 1622212) (lf 1080963973643862070) (lf 1622212) (lf 1622212)) (node (lf 108807751488355205487820840) (lf 1062972118612672548) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 87970662154376) (lf 837759150552727568) (lf 91266445082662) (lf 87970662154376)) (node (lf 131403384938639) (lf 1080947480969445400) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 981901273039798348) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990835) (lf 1004418178241675324) (lf 1990835) (lf 1990835))) (node (node (lf 6789122479188201341064) (lf 864793393975787578) (lf 8117477222917199183932) (lf 6789122479188201341064)) (node (lf 65424633258023) (lf 1008892084881031196) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272537) (lf 105013293342740) (lf 6510272537) (lf 6510272537)) (node (lf 17249050861) (lf 6051162634893771505672) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1089541) (lf 3490079) (lf 8707809035685718540300) (lf 1089541)) (node (lf 10805813393) (lf 7084333429808762830864) (lf 10805813393) (lf 10805813393)) (node (lf 1135012671898730652) (lf 8264979110216524578862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 1004406080929234964) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3359067) (lf 7748461263454904713252) (lf 11476885643)) (node (lf 101716168335525) (lf 6420223625954293252120) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173398212802) (lf 9298023806540972556346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 1062954526560845862) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 878294296514854936) (lf 7231970447087142141994) (lf 1220629)) (node (lf 532521) (lf 8265105198911463276568) (lf 532521) (lf 532521)) (node (lf 120410953392339) (lf 1117024657037197388) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980418773) (lf 990899676537126980) (lf 16980418773) (lf 16980418773))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 990902974870585418) (lf 12550627467)) (node (lf 66524816023607) (lf 8043744272225569259548) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1004393985495842824) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 8707628889501600137224) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 747678908983590932) (lf 13221601413)) (node (lf 1400995) (lf 864770298393133072) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151776) (lf 1116988373153185838) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 1062954525352886292) (lf 1925283) (lf 1925283))) (node (node (lf 85771370446980) (lf 3211625) (lf 8707755005684329529380) (lf 85771370446980)) (node (lf 129205167022219) (lf 7600842268271616311320) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162629) (lf 1116998268757835840) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554573168868) (lf 1004406082942500914) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 117108525703317) (lf 837759151358033948) (lf 828760193340211250) (lf 117108525703317)) (node (lf 11289920813158002606098) (lf 8043537106642709839900) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704933397) (lf 9150593980134220103758) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 1062958376529264710) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 1008923977362178134) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288719513) (lf 8855220874082240544808) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605901) (lf 122604674154504) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 7231862344203410636812) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8707745989688981749780) (lf 13356032135)) (node (lf 100617059377319) (lf 8265069165716397735952) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369674949) (lf 9150666020136072118318) (lf 15369674949) (lf 15369674949)) (node (lf 1876133) (lf 1004411579561197604) (lf 1876133) (lf 1876133))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 6936804525309719674918) (lf 7600842263877932630150)) (node (lf 499749) (lf 8043618169236979400728) (lf 499749) (lf 499749)) (node (lf 100949364644900102929465358) (lf 8265123235300205346880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 1004411580903374904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 8707746009480191049784) (lf 14429642899)) (node (lf 12685041813) (lf 8855256896282189807644) (lf 12685041813) (lf 12685041813)) (node (lf 14295802005) (lf 8855419057754612645974) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 129757338239056) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 6862873421732043227152) (lf 270363) (lf 270363)) (node (lf 67624059232307) (lf 8265006128515753967656) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766869) (lf 828739303625916428) (lf 139103053766869) (lf 139103053766869)) (node (lf 17248952513) (lf 7231889365801174908940) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 846753702739410956) (lf 1204357)) (node (lf 1318945) (lf 6715371526736136437776) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 8855401018067335692328) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1062926485121916940) (lf 1827031) (lf 1827031))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 7453250307880231714852) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 6198808653873847435288) (lf 57728185999399) (lf 57728185999399)) (node (lf 1605768) (lf 9150539923744552026166) (lf 1605768) (lf 1605768)) (node (lf 13282196226605860028456) (lf 828753595129593894) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5570207763) (lf 1008895936393117712) (lf 990883184466690086) (lf 5570207763)) (node (lf 1071961176664227982) (lf 8043708241229526974488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 1135023662652096588) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582643) (lf 122608163815484) (lf 16980582643) (lf 16980582643))) (node (node (lf 828750302635278472) (lf 981886984287633466) (lf 1062952873400860732) (lf 828750302635278472)) (node (lf 101717107859607) (lf 7822347314543632957468) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 107764958093380) (lf 8120868889) (lf 8120868889)) (node (lf 16980484317) (lf 8707493781512778776584) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 6272631656766815633428) (lf 1409392645)) (node (lf 12953329817) (lf 7895990169053459496976) (lf 12953329817) (lf 12953329817)) (node (lf 516143) (lf 7600923345159537033262) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 891817739512496148) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3318163) (lf 7305757420083579682852) (lf 1155085)) (node (lf 828755251310133384) (lf 756688305382555672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 860288695306485802) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981046451145187346) (lf 927831143637172248) (lf 846770195413827626) (lf 10182981046451145187346)) (node (lf 925761) (lf 8265123213309972791320) (lf 925761) (lf 925761)) (node (lf 120410819158163) (lf 8265096221399022469198) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461781422292) (lf 122608700686404) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1286173) (lf 123156241842252) (lf 8707854105766852788298) (lf 1286173)) (node (lf 35737953443865) (lf 9298122869240100470812) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 1004403881100640264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 846751503716155400) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3424567) (lf 765693305882492948) (lf 1105927)) (node (lf 6778331173) (lf 8043645186436697161744) (lf 6778331173) (lf 6778331173)) (node (lf 614467) (lf 9150512897748741242926) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301739535) (lf 3244397) (lf 1062939679261327396) (lf 5301739535)) (node (lf 1053944578863022218) (lf 8855220865286147522584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 8855365002464456196160) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 1004411580500721714) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 97863514849330) (lf 10537312389)) (node (lf 16308953267) (lf 9297915703657241051164) (lf 16308953267) (lf 16308953267)) (node (lf 6241820741) (lf 8265105231896812109908) (lf 6241820741) (lf 6241820741)) (node (lf 8658034793) (lf 1004418179181199434) (lf 8658034793) (lf 8658034793))) (node (node (lf 103914654638221) (lf 1008926176385433690) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 8264961092519480180776) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 860268902083624972) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 7748371178268217606156) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740061023700435124228) (lf 3227973) (lf 990873288862040084) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 8265096187314162008080) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 837769591349788726) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 105014366961700) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3383707) (lf 828753597881057318) (lf 44531361882121)) (node (lf 892989) (lf 7600923333064909127704) (lf 892989) (lf 892989)) (node (lf 131405532717199) (lf 9298167925027583557696) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 1004418177973239864) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 95668450983982) (lf 990893079265935416) (lf 1253401)) (node (lf 12685090981) (lf 9150422815860589019164) (lf 12685090981) (lf 12685090981)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 122609640210514) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 7822104113566684741648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103916399583387) (lf 927833887450169384) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 882810539720867852) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 8707628891700623392780) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 882782499758440460) (lf 1204359)) (node (lf 6509830173) (lf 7600815242275805528080) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472891) (lf 9150593959243499175976) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 1004393986301149204) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 5033517067) (lf 3178833) (lf 765702103586127908) (lf 5033517067)) (node (lf 7046766629) (lf 7600761203478323494936) (lf 7046766629) (lf 7046766629)) (node (lf 50033081278475) (lf 9150666024534118629430) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266891) (lf 1004406082137194534) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013707411) (lf 1080943082922860560) (lf 801734199140040746) (lf 12013707411)) (node (lf 385041) (lf 9298086838244058185752) (lf 385041) (lf 385041)) (node (lf 1728595) (lf 1117010363385823308) (lf 1728595) (lf 1728595)) (node (lf 2072819) (lf 909834883244310596) (lf 2072819) (lf 2072819))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 1062952873401057340) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 8855364982673246896156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 129755190755423) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513899808129212) (lf 738665112659066888) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 7231862348601457147924) (lf 4630683653)) (node (lf 15101075617) (lf 7084369458605781860368) (lf 15101075617) (lf 15101075617)) (node (lf 1564847) (lf 8855301942174068244526) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 945860935041040404) (lf 1876163) (lf 1876163))) (node (node (lf 5167620109) (lf 3490145) (lf 8117414159328276348964) (lf 5167620109)) (node (lf 101166412497032) (lf 8264898033328603856920) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535388921869) (lf 9150666026733141884986) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 891817740988891178) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321931657363) (lf 1080953530968047640) (lf 909820588586516522) (lf 86321931657363)) (node (lf 7583637521) (lf 8855446045267516456984) (lf 7583637521) (lf 7583637521)) (node (lf 8929206034056162730178) (lf 8855401038958056620110) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 909835989198389318) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 1008919579315667022) (lf 120953259130960) (lf 51129237020685)) (node (lf 11511056563710617518104) (lf 9298167905236374257692) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 891817738707189768) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 6272559594774731063308) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 801722104512135188) (lf 9597689991)) (node (lf 1026913085091496068) (lf 9298023783451228373008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1004400584444756004) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 3424633) (lf 990882084955062308) (lf 9731956875)) (node (lf 352269) (lf 7822239225953552613400) (lf 352269) (lf 352269)) (node (lf 59929625468941) (lf 8265096213702441074752) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 105015306682418) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838675991) (lf 864783498371137576) (lf 7305757431078695960632) (lf 5838675991)) (node (lf 133603213631667) (lf 7600842270470639566876) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804051) (lf 8265123246295321624660) (lf 14832804051) (lf 14832804051)) (node (lf 8389615731) (lf 111057654505546) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730837) (lf 1117015863829921888) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711622825) (lf 8264979106917989695528) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 738667311078342668) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 6272640659568023879692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 92918464454791) (lf 3162439) (lf 6936723459416915230756) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 8265105194513416765456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430101703) (lf 864791189114060854) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 990896932388569124) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 8117414160427787976742) (lf 82209907356971112272592904)) (node (lf 7315169293) (lf 8265006119719660945432) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770998050958) (lf 954876376337989708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843694) (lf 1062950674377728056) (lf 17181843694) (lf 17181843694))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 990893080071340088) (lf 3825410069)) (node (lf 1515669) (lf 8043645193033766928412) (lf 1515669) (lf 1515669)) (node (lf 999917328870719638) (lf 9298276023513268551766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227553884) (lf 120959097700444) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 9224227824150620029082) (lf 1116985074618302504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1004411577950584844) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3350935) (lf 6936804511016068513804) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486a90ec43d243947e602991f8a6231b7c37f530f869e49dc09d530d821a2386033828090432384410431584fa0a0c33f8314a6170c4407580e3012d20b641681f6a613048408d929300d14c1e01f846aa60b04ec945846a90af238442b5303846a0432980c11525654bfe118844ea5fb08dc22752fb80ce4bc414052f98cd211ca97bc6c10d86195a97ac1b124190c3e3e4830f04294bce037868509154bc607580e7005911ae229846aa5df10f43a481690745189e2fa862694c3144453052ed86620ccc52d454388c2150a975c43f01c6483a974c24b008e4af431c80d0a5cf06740e2482990e220a2972c09125c708d40c752e18ee20ff296fc5930b12305296ec5970b26162459752db8db61b6432b52d9887a05a41cf48df91c2237a1d9c3b325b22ad41d78ab0a5b30eec1da8bd487670ef41d983b915b94b5e0318045012d4b56555840d15e94a263389288a58f212c43952b388a600fc09c928b08d5150e38a85429917322c9634b77a5662e142038b76a5a7185c3a784850b054b4611c81928a8704ac2a152cf8fc248fc95c86568c8f117c35886568047191c011828287ff10ec1ff52cd83f2080c0c752cb808e018c04b4c8b99160edc1d68bda99172fcc1d88c8aa593015423952c795ce2b0c1d58b02a58b04842a252c3a5724af2960c54b0aae431a95fc365005a0b240d78400a57b018c14152bb8c2a185c29f52b98d0619fc3e4434f84920d3a95bc22d031d4ad61968c40a56710342098caca56311840908542a55f1dc41ff523f8fc248fa956c4610a854aae33580d0a553234c404c8b710114a9e21c823708521132200c43b08014a9621d877108014a8e35880b305ad0c5e21f8316a54310e41188448a53f4a7c7f682e120314a7e17b82dd1fed479e17a91e6a53b1974349529b8dce1b8c32b446788a6119a315c7ed0c5511463f88450a5331974235505384960abc1d182849f573eac0be9052a52f1edc3d6875ca52b349469885c51a514a4e0b58580a52300ec946528f83f2080c0c8528d8cc211b243dc8b710f5206e45b881aa51721f440ec86710394a2602a80d0a3df1a148f744ff8c26039427f528788721fc411f844ca50b1f943cf52838fe208fc227528181c6042a93fc42b24fb1f9422747d38fa6111293dc23b089d49e622984cf0cc211a293bc84b10291dae3b587df0f9149d622e86190c2e122a12fc23d04bd49c63f8927090972394425410f8d721aec6964109821e07f40845273864e0cf451752718c2608fc315526f846a06660728106832b06540fd8198a4db04ac2a34391886a0e42935c03508d201d4934c80310e9499e01a846880d3117403480ed0915492622e861924923a9a932c39523dd0d86016816706c20e8a931c04d01a1498605484b0a4bf06a40d284b0a4bb185c0b9925b805a068c10a4a618a2e142c53052598c16187c0e19257917620964768824a4ab08dc929c16b032d1dae3b6876b0cad494611d825f81c60432068c24b04bd0336066801501a10a061268280a49f02a425951ef849a47ba8d0c4390fd60f4422844cba49e46ac26591a0a49f493c26284c32059493e8d984dd2045407621c84508997132c261901ca4171864076920aa49b02a425a524b88ba0c5c27f924980de122a923d2472356136c816524789b2137c80e5245a22213747f251a7a052470426e91a6a48721b445fc8c1117d4906025811b005948fe36c87c8a47b184c2fb8626a477185421d877b0f9107b6071823b020907ae0f581f903d9096632f8258a47319ec02e847ca46f08d40cb523580ee48ce41a880391ce200a918c6df0df948be3b887c8a45b0784067522b84860962914c0f10195489e0f080d0903308b40c947f990f21fe440c813aa44b487c0ed811b0202031a911c0c7039a075410a522187ee085246bc8dd11ad487e0eb8103018d48763a98175074506160c481850429486e3a981750b01486609d9217906e485646c8818a4271b7437e521183fa07ec18b87bf0749483e36f8316a41b1dbc2dc4f8f9f1e0bcc1788f969f1f3e3c17c8fa0a40b029c06347018c2618aa004c4bd0011047622f811c8df71bec3d88700823b1ac405984b28237047408d8214907b481441e520b8dd213fa904c43f0dd20c5a8fec43f06290026004800323f9481e0b483c9031d210e30c84fe8fff1ffc42148899082221645b888490ff239444447f58fea21fa003c007000219e4135520591ca2332449c8db112547e622d91f8a4072204445520182d60852454c7f9115147fe0048001119f19dc23d47f78fee233a427c7f9109d22063fb8880a3fb1a6c251483f907e239c42651fb91ce20fa8fcc66d0ade11ca188c43f062147de472883ca3eb19e434951f3917a204646d88108d9f08bc06281e482e705bc0b9802c8d971b3c31d86ca82cf05c40b6802c82cb059c0b2802c889f10e422751f18ede06a42dc51ef80de0a0a8f6c41d0462113a8f5c85f11ee23a2043c07f010e00b28f4c2f305e20b6c7fb51e785f20b7c89c51e58b2a164c2c38b3294ef29ec53b858d14e9478e37a86f3230147860fd820303d1477e5888d2b0b1e347a8eec24d0046191c14251db8f6a1eb40d383fea3b31bcc37a919ea3af1bcc37a915aa3ab1ed43d991d380ce01ac10a51d186560d0451e51cf809e11ca8e6c4530ab6119a8e5c22b0889) (ReplayFast.packedGroup 6 0x22f242cc39110b21eaa06ac0d701aa315a95fc7d1257d4ede9788316a76b03b418b53b3a416195496153b18fe218a29d7c7ad0f624eb62dd93ab840a210a65bc7650ec632da9cec3cd203a1ebc3d8939ca7534cf40e353a7904e218a99fc19d0eca4cfc0e353a58cba11a29d1d33d0f054e8610285baa73f1fdc31b539d84de0c5c10583a4a58703b4961539b8d264e663fb8874a6c708cc9b152f9809e4be29cbc05f012d4e56102810ca72708f4315539185c63f529c7c12300594e3606f810aa71708f43f18700a713426417e9144a70f11fc2475385916222ea9c1d35708d54e060fe8700a4f71fbc93d52ed8fc64bb29bfc0c524b94d960ce9364834b068c0d2802ca6fb06ac10a536588224d9293ec23b24f94dee4588898a6f3069c952537789361b5c277537584624dce3f7844ea6e31a4c9b7c7f710694db60ce8409038d4dae2ef87d10c3d4bf63f292fca6d31ee42005367833a4d963b283f2a6c71fb431453618d520b4a900c61724014d7e3f786fea6bb2364435414b829604fc016535b86220c5c37182d6a6b348ac9abc83b10f94d56105818ea6a71da424d85a8a6a3059c1d2534f812604229a6c77b0b794d2e11b83e320394d262de85bb0a5e181a9a3c08f268b08d4082534382d20e8a9a0c04b01914cfe3c2933d905223ca99dc0e502194ce611680910d9e4ce290fd21f038d4ce60b28190a66f05a41d253358902195a999c06305014cc63e885db0d7a4afe95f861ea65f08cc380532d835216ea995c205020d4ca63b185a8a4df0244937532783661dec2dd532582620712991c47f0a021efc2c14813902621b2990c0e323f94bb62fc92eca63f038c9675243a486187a98ec01d05ad4c6e0b48192a63306740e353178152033a98ac827038d4c4e11c8700a61308f4314481f904a207a97dc23d0e014bb61198628a59f1b7c8fe52c38dd247f295fc7852533236445d529188721142946c2312039017e02f8061042949ce3fd882aa4d708dc80e526783ee232292cc6dd0a01492e0639249803a025a923c47f0b0548fe36e86fea44b1b7c189486590ca230a911c8d90f0d487e05b8108a42310fc98451cd849a4b3a8e5c251257d469e21f924a861f10fc18750538096488a645d05305010d8621e836091ff012c9124315849a0c5247ec24d258523ee10f925891f3114c93548f7849a4bea47ad247234d189e309862691db0cbc97648eb89ba4a42473c03525311db63b6923e87670ecc64548e5867e49ca3e9c4310fa52376229928c91b7185c92448cf88a6499a460c1ff2421096622a88ce8487090c12c48b78086487a30fc60b0c3d11e622a847888fb115423e4393886a0e4a136c24504d909a6122826884d7091413544a388ae128a1a8c24906a122ce21891ca888b10c4222446988a611a2438c03f23991196229846488db114c236452988b214a223dc45508f514b622c852c8a4f116429345a98c1a16a2277c61109dd169630685a4901b21c440640a190e20282437c87110dd2196438886490b321c442c41f7918207da413c8c1104d22564608894913b230444e4867918222ca409c8c11025004643380109093219c424483b90ce20ea407c867101d202e433880a90a7219c42947fb916e1fea452c8b7114922ae45b88aa9137236c44d48d991da23aa458c8ed11612246476889090c323b4430484591da2112462c8f711891ff647b87fc915f23dc457489791ee225a42fc8f710bd217646c885c91472374451484791ba211a450c8e71141216e473885a9063239441847f391ca1fca453c8e5114d1eae47f87aa919723e43d548c991fa1eaa463c8fb0f55231647a87aa8c6f231c31b4831918a18da417c8cb0c6d20ae464863683ef20bc0fb480d906207da3fec82b03ed028640680a080231ff400847fb8ff600423f9c7f3002115ae029856b08e50fc621983f087e710cc1f945a78c1a169a278c61109e1129622b84a48943115c250452b88b214aa97cc45b25f14bd630a92f4a5d30ac497452e188764b82906c615241918ae309862aa5970ac49654451847e114295ec24d2579473e22d91cea593116c96452938c2e4a4a323c24f0c8d4abe21d92aea58b118496252a787b24a9a932c68524c94a0611d9280a4bf117c92f526188be4982936c71524d9493622f924ca47b08cc91e524f88be493a91cc4552471483e21f920ea3e317cc8f84313887e0c4a18cc43f0631140e30c850285a3093c16842d5849e0b52169c24f05a54bce22f91ce8b6b18542da447388b611ca25bc45f096d12c622f84b0895f117c25744fd8c3213f227dc61909f5140630c8500874310f41d043a5887a0e921d3c43d074d14fe230853e880710ec20143fd88760ff21fdc43b07f50a0e126828284ff093413f4285849a0a1216bc24f05ad151e23085468a8311842a0427d849a09f22c2c6170b09160e30b85828b03185c2c0439f887a0e7a1d1c43d074547b621d91ec86cb09441b242d9849e0b62245c45d091512ce22f84b2896b117c25a454588c215122bec6170af915fe30b857e889710e4225444d88721132224c439089116f630a85bc8b7318542dc45b78c2a16da2ddc6150b75189630986248c47184c31146298c2618a2977c45d25e50f561ea92eea57719ac93152a388c24aea32ac24f2545008e32a8022a4ff08c493f521b8c2e)) (q (ReplayFast.packedGroup 6 0x8ec9d380e32502029ca10830b282e0b0412793f10872008c1ec901d08a211243d787b3080a109c20d8b9305ae190c31d864d0d52509c931942527d24f0ca198bdf0ebe3082011c23b01c64a040539421282e1d8455887cf156e0f1421c892d089e494401180a7049e010c03192bd23aa00b432181ab05ad2bce321863b0d522ce2496c23b01c64a040539421282e1d8455887cf125a2ada3afc76508661f3c5a88bd718024d9c39f875e957321844654ab78d7608ec9d380e32502029ca109417049e02dc21c901d08a211243d7842708362e4c16b86430c761934a139263156e2d445ef82191f66179c5fd4ab7877a3e6a558c6bb282e4fc421c8ab108a22ada558c6bb2502029ca0b93f1078a2ac416b841b25062ade1998c2095631aec11d93a701c64a040539421282e4fc4321863b0d520a0c95e92630026033c21392831b12308434594388ec31aec11d80e32502029ca10941727e210e43b08b4315534a0c228892d884e106c1e2941a925303140d391d48ec30ccc3e786bb0476038c94080a728420c2ca0b82c1274e10e45618abf25061144202842708360f1454b8655156647bc558850308661d949b3873f15721d7e430861128551aee11d93a7271e038c94080a72842505c05b93f1197e50d41ec83c51552087c35d8ac5158224b449487d10bbe2bcc7d98ab308361064a028013005e01340278283156e1b2c8c586730a224cc48cf90c30cba1d7c3b08243107620ba579c6b7156d1aee11d943507b24e9c65f93f115e62d1c35c86ba968f50d41ec823b274e4e3c65f93f127ee2d1a579caa9043e50d41e283d904764e9c65f938f01c64a040539421282e02dc9f88333168a2d1c3eb85df1f662bcc20d8419280a010c02686cb27eb50e414f90c296734af49319438955350d41e283d904764e9c65f938f01c64a040539421282e4fc4a1b8b39089e109c5544b39888e2ce41998b46967308ec21c8b3915530ccc5544b398f661eb405380e3018a1b2c8ea94290352069c0e982d727ea18ec93193f728721a2c5798b39081e17148ce54399f760a748715437a86a0f141ec823b274e32fc9c780e32502029ca10941727e210e45628ac1152e03142138ab70d96113c2ed86b723aa069c0e98ab3081e4672a1ac23b01c64a040539421282e093c80e84490f5e106c16b86430c9a509c9285433a7e63e6aa18c5df1f6550be332846aa7d310e492093e9050550b694c8786a8571b4c46554278086018ca1192bca84b106c32a84270476038c94080a728420c2ca0b8503019e47bc02593e982d24fa2a0ec033048648cc03e53a787b64cfe3f5901c9f67104499f4cbfa71e1664a0e82252502505c16080b7274e5094a1384191f660ccc65f542797820ccc5aa54258476038c94080a72842505c20d8449078a029ca129405804608ec227824f01c610e48ea81ab005a018c92853a78476038c94080a72842505c21c80c5084e4a8422783c50f5a1ecca149250997f2f0465f85df26ce06749d353f385520a6c8714fb38fa22f8c5aa8c230bbe1ae499f4f9b9f360aac14e90b09f373ecc14f8f9aa71f4a0405393f2a3ab008c3d987ad23aa0854141938f2809507611d941727e2507421392a126e60f6c2cc9426a853008c1278063257a00b432181a305ae4e3c10a54279b160ccc613541d8476038c94080a728420c2c127941d078a4f0c80e84490f5e106c16b864d284650960219250a847059c01683550745508618b87b1089e106c9ad541f86b20ffaa0ed281282e038c11d941d089e1ec418b925108721ecc0218023049e029c031802d27fe47bc3f587af27e216642c7857d1afd5076a0b9281014e038c20d935b28370b5c32182832833004c067541781264942920c0a7049e4902833c0a7019d3ed67da817d20cd359e2e985cd1acd4f1610f93c487270ed40ae873f0725505617c82f31fb5504e17c82f31f95504680582f12165503e87182f12065043e0878d870d7a34a29c7c24f05924e3c1ff540d8b22165c6ab53c9833a10443b293c8a81705d410a54098d721e1a556c5c51559501e3b192bea80b190c16b54038346078aa00c59923bd4ffe094812504294ff63b29330a7f714bc2be53f982b2078a35dc6bb16254fde35e86b9161d4fd65a2833315854fae9a1816906de064a5c9c0e304762e4c9f591fd177b0f5c3d8901c97274fc46c4841b19761d942138bbd033a101416080a707e64fcc42f8d8511d21ae43e78b930f094fce3f7927b08360b5c3549230a7e310a493e53eb88724fac546823b01c647f418887b1089e407421393ef878a0c549f6c013003a033a9f5c331183d4fa61ec818ea7cf08cc2fb862494e74f9c546850514e54f9e28985091a9d4f9621d81a704294f8e2f68628a7c31eb437f53df8a1a33629eecb490b8a2cea9edc14f03214f1e9e38d84a7b34f646c28a910a1a354a9ecd3d90a2e143c6a753d9951a142c53953d78dd203b428053d5814e4f329cdd39b08d14f4e11793d181ca4f3e049810ca79b1aa416a53cb85aa02ac053810aa6f310949bc53c990be0fca9e3cd2f0a0a354a9e2c19d0ed2171c1f993a7a74e071a9e1c0eb04f20c5a9e0c14302a600b29dfc043018d4ef62978580a76b1ba49da53bb8622082c1d353b9843e14449b54d2b8ec61e125c9cb93177a179c6954b938bbe176c5c9489b9136) (ReplayFast.packedGroup 6 0x393c6e88e6d1e8a380471b4e4f9d163de47278e018082090c2aa93829ba310ec21e843f050a19141b2811f0ce609f414394371ba239ec70d8555007e11aca2b88749ba30104a2c82429b87512c21e843f1da23b5472e8ee30082370c13e828704860a1ca2c4dc39b86190c21d843f003a0b641738eb29b8710ec21e843f050a00741738e00910b39a479c8ed105fa0dc4781434d9d0a3e2476f837105fa3c521a5c34b0699220605382d8869b0d3474247c38c8619cc92784e908f50d361798f8886970d2c1a687c305e63ce23e1d44b00820bcc6e88f4f27d20acc1438efd048620d43fb869d8eb2508212cd44b087a10fc13e827f27d2015c00e86431b7e370c25984e904b118dea25843d087e19cc33b828500c636fa26cc83910f611a21a6c7c70f6a10fc21c8e691d161be4378834d1ce2130c22acccd063a31321a6d45b05c239621a5c249289610ec21e843f08aa0a1c152827d04fe39a47368e8b00ae007432186450ce6114c01a82d91cb21a741a58e71096613a412c87f5110221cc31b88cf0e0e136473d434b8d3a114c124843b087a130c04f846910e620c43f9834d069631da22ad44b08aa3c6c7368f4f00821f0c79f84c31eaa11a23e1d44b28b60b9c75f44559de239a474587c308aa39c23e1c0350cee016c261846910e621f443a87f510161f0a22ac0350cee016c22a824928b6396434e888511a620ac34987030e0e39ec26c846910e621f43fa880b08fa517e2c8807889b310f421f84d909ba39fc6ee855f0b5602a42a284b5003e51763218284910b00d433b805b110a202443d847d00f2162c2354ef18cee016c0198ef10485516633b9458a8b710ec21f86b101660b62a2cc83528af1fdca28c6f10d213d56a28887c9de320cc41c88350fea20243e1c7f708fa01e42c88692805f19b46f1843d087e515c13e802f012a3d52017cde3087a10fca2b827d0f86512c1068583005e1ed40ff8ef10eaa1c048efd44f1a3650045854ef18f86512c10685830f6a07fc77882b30eba1c048ef54579bc6018c778545581f2299aa29c6a10945514641d82429b4305f46d0544f8ae6477c2c68591161951362ce8b8ca8930a9412153718c8a0d927aac20d03fe06440298f5508e500be6f1802f1de1485e08a8138910722a44414f6b8cbe4dc41214f5d8066090a7aac20d03fe3be60aa81909de3512c24a402f805e512c10687c70f6a07fc3e1843f08724fa404982b3012a1bfc7b587010b063bc43ae87591c1a0cd418f8339187d3b062c8859914fd383654189ff0b1e2a320fbc61101ba07da4f6c9ed075e27c2700c2d11d6537f60be80789b43045490b47fb9072206c0be813889071c1c418402fa89610ec3e38211087a10fc2808483259211cc0098015002e00bc0298049009e09f414282870c86191416c84b306ca1fec25f8ec105ca39c23fdce0d1bae37f46f48e011b4237746f384550492045402d809f04861fec41c448389063be4a2487bd040e158c2b485b89df31ed40ff85690c523be425d944b1e7e3d7410687c70f6a1f0c2c1861d0ac63d5437f85750dea35d2a25c43d087e3dfe342806f05093be621e8ef923de4fa424a4ef9842207fc9e78f7f0f6a07fc31484830f86512c6e582b30eba3be43ac8a72a8973dfc10387bd0b761ed40ff86290f8e1bfc07d86f514e22a2c3b08a88a89310f421f84af0962511e3219445803a0a12241c7c7042210f421f85010902120c14254438d4e4932a20c18100f150fe2d5924ca87b0dec3cd875d0e6d50ee41c881b287305fc09c541783c210ec21c879b085d3a4633694389cab10f421f843918520ed45654de39bc639547488de31caa3abc9b09416a87315a48e75437887610f4095871506c950d635386c49d230b6c7484e9d99f20ed46444de39bc63abc74882dd07063a72a19ca5d063e3102757c43b087e50ca6f1c3831bc63a7418082e91d5e3a449b0c43b087e4d82a19c0a705a150ae0df813aa42f04e490b8242a85302540cb5427807a04e490b922aa84b1ed43e1875ca84319dc94e541b8e0e046429454179d5e0bfc6f15405809211ca9fbc70d25894fbe0aa8192a7d310f421f806304f94f0e219876511894ec6127824d06254e3e3f386f8a6cf1d943c2533f8176086c0e353098fda4c2299ac71d0e5e4a6a8eac7b10e0146be35486c4997f080c2de4b93908614042539334968f05ac0c84b398b3232b2579c04700592ade11b8448956301e4919922a9553016401a807924d2119a496c1b30ef616e2494c0df01c200b242ac19d0eca0fc2422c23f27611ff63e885c50c3d1d862e1849b0a0a46ba0dcc21b117222f43fe8811037203fa3afc3e5267d193618b935b0f6247b2228c41905864d9a011c23b0872038c940802323fa0c443d8844f203a109c1eb93ee8047008c35d938f27e2193408743038f5e508a011c6bb04764e3c0719281014e5084a0b824f0872008c18183d9203a114422487af183a277420d82d70c8618ec354942724c650ca181c0230d764e3ca0b864d06063072326c23b01c64a040539421282e10e45544303a7e24a0411d93a7271e1aec01180e3014e50841309417058202dc21c8d851b0e2cfc3e68ab7078a32741c98855108a193420d844f0d960c0c20c892917750c0e181829f233d193605382c1016e0b5c65c8af3081e0a7c18140238d76))) (q (q (ReplayFast.packedGroup 6 0x120c74586fd099e1bcc64744839cba04bc017838d075210ec21e843f0872220472c830718560e24399842e85b350dc241888506e639a46ee8e7b06ea0dac1b88e1b1cc2399416c85551d5e396477a802f087610fc21c8307088630b461c8b5b08221ccc6214ef59c3600fc0db93049de305ec9594e8585ba3aea442c483110a19741b98e84910b0dcc7344483910a19943318df71e720dc444084829d97153ca1c4ebf808239b6736922a9c93009400b80ca9c4f39b412c4dd1802e0094064488586ea22146eb8eaf05b63882442c8851c4e156c16c802f00820a2ca1d922a85b3044416c48859c4e0dd46e88e6d1c920104a1b836b1dea15544424e6d851200ba71fc1112565389e7998dd186ea3744a1b8e271c7e1534020802f051e38de9c182429c4f3744020802f051e090c700c83910f6156c2354dd19bee00bc1478dd1048600f47188eaf06de120a6e8c8350fee37426f1c44317e137460178679051e1a4437a8f229b970c1c75d4881887610fc35488809b8716742524dbf8cee36d26ddc07725521a426dac6f50d2100262758009240647fa6d8c31f066a30fa6d5c6770d212d862758a708f871bfc08586f501f229c234ec32d06822b2a347c1170271136626c922a8c6f060476f42d9887610f46e8425980822212017c02f1bc6096416c944b09250ab6156803510fa21d440587f700f20ed494e434d8c861b321a5c2d3288e0b4216cc2b127d10966017825904ff09fc32f865d1cd109fe79986651d0909660178de306960b6412c936105b63b2a12ccde3005e0b641a582590eaa1f0c333872716c20d345b0843d087e01049158dc3106a1fdc31b80710d3a19cc15f827e8c6f512c21e843f0c6e36fc34780630dda0a146d3c6430d892d8614382a3054a4fa46da47c39bc600bc3e1469d808248ac41a87f7253915ce34886ed0d9109666f1802f05b20d2c21e843f04b215242b9804108d621f441d922b050e09fc31c86430e661b322b9c02f1bc6199c399834d050e0a949f48dba869b378ca25802f1e3619dc1a688350fee1a4437686ca869b10f421f922b006636ec366806328b909666f1802f05b20d2c1a6825911aa20ec9158041007a38c49b0838509073aec1718f02869b10f421f8439050e0a8c152827f27d20d346da86390c8a36ec6d8837f07d21cdc6d381770f2e04546e5855d256509666f1802f2896096478d86770d22378c01782d90696199c37683650f323c0c36486a908fb0b8c75d43658cce1cdc32586c484b3378c01782d90696512c020922b107221ec235825926c23afc1b28e37070a0b8c78443658cce15542ae8f451e921c3477e42599bc600bc16c8041245620e443d846b0cee1a442ad8de3005e0d2c16c8dc30cee0104915883910f611a4235880910661fd41b282591b4e38043ac8e2684b30dfc376843d087e096403182850c72190c36442599ef2372c26082bf04b10d9602d8edf0b1611f216cc34b1cd23a1422982d91de24ac41b287f510e63d5470d837f1ef2398473f869d1b56155c4734365869639a416c8e851de24ac4a258e6d0cee15cc70d803f1eaa21f440e880b1e2a39fc2ae8483050e1a443768e7f1c3610ec21e843f0cce2d8414286430c8a1b143cc8e6503820d9409d4b61850e39fc70d944b1cda07fc103843f00ae018c6d58edf00ee05ec730837b1cca079c0e0832d16c13c561a58e6905b23a1477892b1289639b433b843d087e199c3cb87370c8a192c13f86c5050e1bb43484483887a10fc13f84830c8a05dc78a4573869639a416c8e851de24ac42b98f791cfd1f0ea258e01092515ce7788573289639b433b837f0f86398443e880b0d3a36ac02d82ad28421a4476f807702ee0eec1968e548d3b512c73693e9050e1a722b9d44b1cda19dc01a8dab1c0239842b983851cc94ac6a258e6d1d0a19dc46688d30fea21ec7aa8e1b26021f0c73f51dd8d4e493a3e1d44b1cda10f421f91dd049a199c1bf83851cc239942b9846b08d2154426084db1cf639c46ee870d02421a9c054804b0cae00b402b87c28ae7512c73687bd040e10f421f8439000200ec01a847d1bba36ac2b98063050a110c32287c3256239c42de8e7b09821674664530191a621ec7aa8e1b1ef3199c21e843f06fe1e5c39b864504fe0a1403182be9eab00fc2358f4f8aaa157473d8e7f0e1a3cfe3338efd8f2e1cda778d44b1cda10f421f85491dfa0a1c7788dab00c60a1431c86431e7e233446987f510f611ac2328001007637743e18e71098239fc2b6803f1c353cfe33b86910dda1ccc3624f15887610f49598365822204541b28e5c9dfb15241a684831cba05dc0aa93011c353bc633b805b0a92114c47388730fea11f443a87f710fa202c01a945f2841120e21e843907660fa473042d9a89639b4742843d087e509470083df1b5609f413f834d003a007c32186451cba1cb421d843f05b23964124805b0cee114c77888730fea11ec23e84e90ae612cc9568e711cf61a842414ef188a6239c1bf8ee38ab6386a6e1c0411b8648aa76fc05b00f12ac601e817b05422ac276ac70d0242159c9564e4f8a9211aa700c2b327d1370e41a87f7284122169c1922a869b10ec21e843f04fa09fc00f9370869710ec21e834b069a370c442801f1ba31c3c1b248859b86221421d843d087e0a143228365023e09f414394372896) (ReplayFast.packedGroup 6 0x39ec24d88fb0b82171c686814f171523ee30c861524c23d8473d849b016e04bc30b8f8303ba23ec5c54e7b816e04bc30b86191a02170c7c181dd173223ee0cf88fa9be337c435d4e778c26185c30c8d751a7e3474738c5051ed939b679b856b032137c610982010122041a569c6190c2e2c5430a8b2d161639c4736849b1c223e347b082ed023a3b3235dc6170f8a1ecc35d8e7716611aee30b8df1157a184c59787c504260cfc193833d13f22b4c57d86bb23f937c63e287b31be239de37c8e6d8c32185c58a8615165a38347364df18c2e1f141098b311ce238446f88dcf05660c5c569832b07ae2bea738c6190c2e2c5430a8b2d24c239b65858e5d89363d826f8c0b70426185c1008071020a03d44fc4de9a6ba1e0a660ce11198237a43ac837f1be1386e32586cc9bd333047308e1b1c2219746f488d310f639742354e618a9215347138e069c3738441c38e1a9cbb01046f5c3871bc133066ed803f1c2219742ad846b10fa20746f587b30c26080410487c10c2a33043ae837b0e4e1cb409d8df503c618040e08e0a9983376c01f865d0ab611ac43a87f710fa207472e8de9055237c46f5803f0f7608241bd836b027637d41ff81c11c1610642068797198139766ed803f0cba156c235887d103a37ac3dd86130c2e08243ac8df106f60dac09c813b1bea0ffc2cc8591081a32ca6f5c6170c2a044408b81151c0e37ac38a85469cab1e5c2fe4e278c2e18547134e438a9215547038e318e1a4a8a715c1e30bfd389e09085409c4311849364e1b853e378270ac38b069d37fe6ff92ef1bc9383630a86191c031a9c2574ded8c2618543ce85fc9bd3197430b8619284237fc97791f51bc9379e3e887869bbb1dec0d984009baf08dc1f3901c955b093412582b8954f108c9574aa5954a2ab45534dcb8fce1d726e1c7e1245d32be9cc8690994f197464cc759052e1a4a64bc2ab28a131fe0fc932a98fb3b04706485980ba09aa36ac26b04da1b5439f885898f302742648dc298ef0e541ff4c2d8a3e16fc6164c758f3a30aa616c5b50b3a13246874c2b8d521b325bcc6a90d912dce35384b296e30b54321828095bf1ac425a4ac789ae299a442c5fd0352181a41fc1a90b7920d61528f5c8ff71fec915481b9106149a23ec81d02710b8e2458065092d0b6601280ce84ff1c34106c5ab2589020e13f820d01060b643328ebe85b319940208549270509fe106808305b200bc7688df71c620b8c1c68ee906f63b440178e3105c60e34774803d1e0609fc736866308fa3ce213fcf031da238c408a803d0a9220cc41c8835114e206c3fb813b027207040bb8f2d107e0a1c08a8549005e157c79387070a52164413f91f51e6520fe21e84390e5a0fa2171c02f051200f408a802f158e20fa106c2e315be083241fc885106648ac317862d069e20fc1344885a3ee212c4424ac79d5e372a106cdf705b23b447578ebb1c6200bc10681ff087a10fc1bd8ee903260e340bf8307158d2b7e171808305b200bc10681ff087a2dc46f48dd706f637b41c681930ab605fc56f4267848a0994133927296e32dc42ab8b710ab6505c7214b7185b63abc7598b7106f63ada5b8c02f087a10fc21c838d18560c7464147bd8f321ef21e0c1190e0e14aa171c08305c60f04781488183ee23221e0ce2b008219947008e6c85c7020c1e082e305fa379c9b08e148783020c1e0888096d73abc75d488188fa0bf479c447d910211f21e0c3c10ab60b8c7578e208f7b199c241c6a70d990f063328e2681070b647348ddd01060f042418e1b06fe3982241ce651cba120c0db803f022a156c09d8815242a212c43c8eaf1cb20fb41a8862f08d5120e2ad8e65087610e47578e5907da120c3998b730826329a241c43b0872120c5bc841516e1120e21d84390826106465743c185b239a4041837b1cc1020e6ee848318ea2dac2a48e5d005e0e341d4843b087a10e47328389078239ec23081210e1a15140418c2d1cb1020e02583a9005e09843de8207087a10e4127945b014e16ec01681dd0522110c0ad8bd501060ada1e0c02f071a1c1c08c834f109a216c1488443078131d61c28ee296db212c1a74b6b9dc631d472e802f071a2dac2a68e7a96d715245b6870d0242151474581dd0b5639c41c284c31cca10ec21e843916d631fc2048c7698eb1d542a48c751e9e386a63ace5d11023964017838d087610f421c83851cca30b61f6844318e92db62ab8e7e89073974017838d1bba1ef410384830c5e19847458c7918fa323c70d8c2d16da39ec2b681191cfe16e41a7944310a239c4455859d0a55323e08a803f027249dc1a74c7d91023964017838d087610f421c8177077639541618c7498f3220472c843b087231e41f68e650f3210bc1c281b71c36045401f930e98f310ec21e8c7d0e5a31e2241ce5d005e0e3421d843d0872120c70d8ef5191e320c63c83bb192e0e143938e6508163262647ce5d0906386c017838d0ace39ec08c8c8f1ced3bd670d802f071a3bd408c8c2d1cf53bd670d802f071a39dc5b68c8f8ace15b473d8e7f0e0e13341a792c708c92db621d843d08722db2616c43b087a10e42b38b6d99062b7c63c8385029a39942048b6c8907377472e803f022a00bc1c68291090606dc09d8eaf102a39648fb884b060e22161348633069d120e73b8e5d005e0e343e387b5087a)) (q (ReplayFast.packedGroup 6 0xe1c1c18e4d1e2e11340bd8dcf0a820ec41db8c828a83110c6418be9071a0ac475644ed80ba19ec23d447d88d621cc2318e311eee116430986170c2a186423e8d5f1aae34dc4e4852315a6190c3398831093a298223ec00f0c26185c30a858f1aaa11f46ae85c50bfa3e0a0bcc7630fa2163c11288a708b2045c0bc852901b21c1440688c30f5613b43fe447d801e163c30b85990e4e356a0a7c4b91ed902660bb86130c2e500468d400f8132003c7bb409981323e0c5898e711ec237c479b84c30c2e1854230926d1dc2053c726803f0aba045423e88dc829f3b4455040998a82003c7bb85611e363932007ce711ec23b8c04f8ecd049e02747088099001615045898df11e6e19842618aa10d76003c726814f02a615d47a6845d278201946e788f90191003e771800f000638fc43e881d0a82152409c4f158c760b5a771ce3f10e621fc2a08549162639c47b08df11e6e130c34d84a51dc6393478d8f151eed3c6e6f88f37007e38fc43e881d0a82152430b861508c249b490b8ee09e2b3c6c7b64ee39dc6150273bc06524e938fe2a08549162637c479b86611ce23d8469ac4c308c915065898df11e6e198435a87c50f66185c30a8f6d0dee39dc69a8f151e363ddc71385411c7e393278dcb131be23cdc3308e711ec2130c35d85250a463c6c6e78f2710e61192793cb131be23cdc3308e711ec2130c34d84570c2e186443f84a309d63d3497780651d5a49d4122867310613c6e5898df11e6e19847388f6109861a6c22b86170c3200d4467887310fe128c2758f4d25de3ab412280590fe53c5673b8b131ce23d8430c849f0de634e273bcdf11cee3cda69ac6190c2a34d43098d5f0f8a1ecc7b686f71e2937c66f88f771dfb158c7184df195421aec10782010aea3d3424691f903212c4e55086bb041e08046f88efd16263cda77ec4631be215247c68e711ec22a8435d820f0c2e080430a8f1b1c9a064401f8f2308c249b42af8ee11f0604542608efc9e47199c3e287b31eee15c42ba87971e9a019493a86430dfe1b1278dcee31be10d3631c834c9e1312ec30e84eb1a0937c67848df09e2b142c6b04f099f1a39c47b086130c2a39547c1859d0a96357c30e8f6c9cab184c30a8e549627158c2b78b131eed3bf609c921510f2119a77ac7970c2618542b685fc8ad719a42b54ee9898a11b2771c15515412c4e58981909bdb02dc3098201041218542ff8ded03c53b460aa8e269d7f0bc4744447d88fa21f247cc0f111f12b4e30b861905c62b4a759ce0d1d653ade30986150c053ace7c68e2105da3b32736c7b30f821d72710c6150c3202cc35884b6962715d42468f4c95d31e6c3004ae3a42a21e44384aa196261df455086130c2a17f43018549036e2b8c2b4856d0abe3cdc7268f77007e21c408b8e6c95c71854550861316261df42fe86bb1c4238347b0872d0c261854571849b15d12b8e309861915c52c4e5898e219c423db2531ca6309863d82710c7c50f66184c37b8e211cf62c342838b3e9cf714142858b0e9c43184c30c8b19167b2c1c2888b1a8f471e8c30f40d981b2036c3f94b138c2a18647068f611c422cf458f849b162538863cb8aa095c72c642c68b1c95433e0c309861515422a945718201041238841bf81e69c430dec5714b2ba6ba1e02591c6170c2a3882577c4db08d92ba659b858d16752a865718f8304020824574879906fe079c5504ae98f761ecc1bd879e95c73e0c309861515c62a84552caa515d22cdc2ef8b3c95d3171c2e98b429543184c30a87330e3e4a8c7bb854b16462c942e38aa095c73bec7c187bb041e1ecc10082090f8218545748f17089a07a40f3815906ea389c1d183ff1eee2b8c3cf94431ec2152c2ce8b2295c718545718afd15de102c59e4ae9841e184c3e08615085a0dc421383a315c62cdc5708afd167a0ebc2eb8b3b0e5a2c8a571c6130c2a2ba45a18aff15c6172c1d78b250e5a2d02574c5c50b822c145748b2b075e1cb49ee4ad38aea3d3235dc6130c2e185456986bb165a2cbc73d8f830b8a1ccc59a4e7b9cf63cdc30c86170d762c5430a8b2d1616126c73fca631ec139ee2b48ad29ce3185430c9261023a38347088ecd05da3e3272ec6170c2a184c6b686191a7a346c9308e5c8d772b4c10782010d764fba569c6130c2e18547388ad31f0639ec6b685c91a3539ee7c186170c2a17542e08d1895a739c435d820f15a639ec79b8f6d11f647e49724e7b9cf6185430985ff0bfa3bec3d98617040207740ef8e111e2e11343cb8f8d09ba110c6634e718c26185c30c8d331aae39c46864e779cee39ee73d8e4c9cef389c73f4e6da51604d235dc6bb14d71f143d986fe94c7185430c92611c1a384426e8f8c94c312bc7b048fb8c26185c30c88fb14fe298c2828a6a91f7185c30c88fb0a1a144c68048fb8c26185c30c8d3d0a12346a35dc6130c2e186473b86bb1eda298469e850f14fd1aee35d88fb0122185430b8d19041e08040c891f91e6e39b47c1856d1c4e355473fc54d1eed39b630b86150c2635b42ea85dd1aaa053c5d748fb8d76083c30986170402185430c88fb1a7a346c24d8f6124c212bc70680911c2218ec7c684df09ba39b47c148fb9cee185c30c88fb0a16144468048fb8d76083c100809111f6064273dc5551be338c47bb48fb8d7639dc3ed86170c2a18646f892611ec2) (q (ReplayFast.packedGroup 6 0x13c406d80dd04d5149e14b828f0a4d0ab62318e390d361a847118e530c2e186463a863905c5058604e85bf016e003c30982010412185430c859f036e078c20285a11c6a197401d84c502c215242fd846d1a46340c693887310fa21fc40784a501821a6c34f850d04524afa0b0ce390402082405b859f03c6168471a800f0f661f040b08da900ca49d431c864528790586262803b0cba186430b8e3925de387c122809d08ae14946c6860905320164234887310ea38c48fb887f0fe61fdc720826d094a058408c86930d220ab434f87d50da9168630986150ad215022cfc6130c2a167c71a85690bfd167e007809d0c26185432e803b098a11a4439887f094a1a6c41d8e528abb142c71e45279c520ddc70e45258c2e186433c86771c3e4bbc71c45238c2e186433c8677093b3a849778f1c88fb16842cf926688ef0a3c121424788ea123a0f4c6170c3219e433b809b9d564bbc7a54039801e00e412391f90a4e026c79884c50076003c32e8e311ee6027422b86170c2a18640f48d0d1a1e33fc4d8846d0a46149424e88730fe620c402b84770b4507a6718854d1ee5026e29387bb03d219742ae8557013502d630986150b9a02d204dc4c91c6202dc04d847d1ef915762a88c2c83d3132471880b70f76184c10082090c2a3cac2ce8c2d1a46175c2ec8d27171a07a43cc8f3d070e0bfc73545279c6202dc7ab8f5b1e42136c2a8855d1eca11f63098201041218546878d110b8a171c68b8b890f3207a2123ce31016e080410486151c8e38ec0f28e410b3a091c2a58ba6848f38ec7238e311c82167426487bb185a184c30a80b58bb2348a01cc039016a0bd471740b587060bc470e409b89be00ec236887310fe149a01cc00f0a9215bc2b3803908fa026c12380b51ee63d6c79884590d42197401d84c508da21cc43e88a706ea3b7408c87070a520044418857500ae168e33992751e9502d600785490ade159c01c847d0136091c05b8209042602d42d18f571e42197401d84db08da21cc43e88a70d7618d43fc83751db11fe62b38f5708b2152430986170c3204641e08529002215d402b8f4124ea1174977864927823a9402c8dc5008a00b47a98147289e18743928b8f0ba634b235dc8a708b2026c12383751db204643838529002220c42ba80570ce649d47a045a38d42168c795859d0d75168e35084c90cba00ec236887310fe31e41c382db1cf911f675e8ec31d8e3b2432e803b0b3a3ba443988a707820dd475a40398ace15bc2a4803908fa168c7958f211e62167434d86bb98f2223445483c106ea3b4a2d1c5a305fe0e1c74145a388a623ac439887f0a4e157617f83871ce9149e34d8c7905fe0e1c73e447d801e3d947c38f7d1e7a13142ce865d007611b443988a707820dd477240398ace15bc2a4800f00720e1c7358e831cfa39d432e803b15de119e2ce8873114e0f041ba8e5e8073003c2a4856f0ace00e432f82fb02f23c1c7898f0f1e1a16745778873114e0f041ba8ece82f3199c04cc7991855003e04c8e11001e39341c38ebe801f119c0bc8099001e184c30b82010412185409785a30aba3cdc007847d0cca05fc35d8e8888cf026470884671d7d11f60bc855d1e6e0264708803b08fa152400786130c2a157c7bb811708d621cc45385270b1e348c2688f6c8d770df477d45a383ca2ebc2c78bb888cf119c1c38e4c88cf026470881bd07063c5a0bcc0991c2211f400785a31f0615b4726817f1df605e40de837b1e2d05e623e85a31f0615b4726855f1eee045c2ae8f370132384401d854902f213143fc84668b47157479b80991c2200ec23e854902f21314233887d103a185c30a859d1eee118493685671dc2393408a942a82f302647088eb31ec1053e30a861924c102662ae8f370c2a18649308f61029e11f44068f830132230c72e86190c2a49847b085fb0aba3cdc2b68e4d007e157c7bb8549001e367430b86090d76346469089b31a0221cc2d181789187186430a847d101a3e0c9308f61001e15b4726817d1b9e157479b803f0abe3ddc22985490c26163c2ba8f231e9a3e3403292750cc2298c34d867308d626d469188730a4620c204cc80d1f06157479b847d001e05dc30988c31f1a23743928a63289e026246ec80d1d6e3e0a461c6130c2a20ee3cb8602901b157479b880d0d7621f441d88dd070e3a2402088c291bb003c40686bb10fa20742df855d1e6e11f42a486170c2a39342b8803f02fe11849368efb1dc204541bd8f17038204ea461c55d1e6e199423e800f02ee083c3d982010f820e141ba837f0e5a48ac77d844d07460a1c1d946bb8aba3cdc23e854908ce21c435d480d8aba3cdc2608e7e8abb11f42b18f77001e15bc726817d1b9e12347a685750ad23e0c30986171eda187468d8e5d09aa384223ec47d1e6e19b48fc8473009e15723fec7fd0c26185c6ad858f1ac91ff630986170e0b1664a06455d9c221c1478b8e311eee003c30986170402082472681e3037a153c2ae47ab9d22184c10082090c2a47e471547058e0a3e0c23e8f370f5647e472647ab88fa3cdc7188f77001e184c30b855302fa373c2468f4d0aea3db430e8d568e0b184c30a85418f3617f223ece311eee15342a0847d007e1aee0208e4d070e3a222a0c6651d120df42a0455d974a163c5d44541801e083c3d982010f823bec1b98ee10746) (ReplayFast.packedGroup 6 0x1a3475187c50f66080437f86f510763c2c22786731cde0ac41be87670552378a339c68d0ce620ee34683831cde05841c28527007a152a417c6170c2a044408b85470f851a3630b861925de3a9c37a86190c2e4bbc41d8e57091a3a8441785270ab6197401f846b10ea1fdc0b0868d0eb20df43b3483b8c32185c977848d1d4220bc293855b0cba00fc23588750fee3a9c0b086ba905f186430b92ef025e09242338e5705e63ac2406c1db26811ff6158804701a11fe608b8eca8ce70bbc785454b8cbe0a7c35d936f2455149630b86191019148e71887c2872700fc2358873109604541a78393256505862a587f90cee19e431686330ce6185c30a81610f86118493685a11c62158c38685250a46151c01f8111003e11ac959927510e605f47518dc11dae212c3fe452b9006205a0f4c03d027105860f4851f0a961fe433b86790c5a18cc339820f04120df41bf836b06f60584292812d007a045c2958139102a4854425883724560a943d5848d1d463b5c3fece150da914ae22d87c5042605f43d5848d00923a8c785824d0566018c99982fb005a1ce405391fc83d3152c3fc86770cf218b431986130c2e186429181e90a5615b42928117007e4acc235887310fa229c40e85290276163c2c8837b0e5a1ccc6c484191e164bbc74f452b83d2147c3fc837f0ae107a6291854b0ff219dc33c862d105e07a434c862d0c66184c08b803f256611ac3fe887310fa229c40e85290a5604ec2c787271acd20be3098615105e045c01f92b308d61ff443e881d027606dc3938600905f184c30a80390a4e1ce4407c1dd0bfd152e33b86790a9238c42a587c30a9a148a2a5c5490cee19e471887c30a9e152c01c81e91d221ce23fcc6770cf21fe401c8739101e1f0c417854b0a9a07a47488522905f19e433b87670ff209240b082a30a4e1d643e087b30eba18b44158523041e08042b787fd165250a4607482b808238da407c7f90b42149a3fcc6790cee1d9c3ac87c10f661d7410786170402185430c812f02fe064c4a287f9022e04543e1926d101b3b5c9778e948ff3083c100812f032619dc33c876702fe1f043d9875d0eb2184c5a086171666161c30a8b3b0c5a4acc291944f0b8603040f447c38c2e186475492ef1e8d1eae30b86191b824bbc6d747678c2e186477792ef1d351ce630b86191bfd1b5615992bc8da709ac35fd1f71001150614782a51b5d058630b861902c1119e29382490072003c30a85a10a8239f46f0944323f23bd473a8e6b1d061974260855108ce11922d1c0a705a915ce29380390b46382a2a0c5410a4e0dfc73645418d7e15042b98527001e47e432f85a10a463cac750837f1dda0dd4769870702320e341a7884d109e47ec41b826d000248aa2a0c5270b421afc2a091f91e55150630c861725de1afc34c8527007215048fc8eed23f23c7430a94431e42003c77a8f310b3a185c30a87590aea35c235fc573001e197c29385a1007218540208cc12456510c41c887b08d211ac77a854d1ee613047ab469986fe149a2d0c5671c4d15ce14f800e8a4f092401c800f1bb6387434c8e530cbe149c71a80410b4221d43fb86670ae60b6c71145a18c2a510c71d846908d613042a48e551c8d149e3338615288638ec0278e911c8e16842938e3c8d77197c14f8db48ae7197c29286a9053e15ca2d0c4730ac6168472046a18c2a186405484b68d3309242e6c2f31c3916862ce86130c2a348c30e8e3c84931a7c00785a10b9a1a647298e911c6a19742cf8e410a4a185430c92611c761a6c26184590cde0dcc1be8e251c5209243838119105e20ac429887b069e233c931838d1b520ac470f46999d2238d432e859f1c821164337852525761e5c1b982870d961b3471286ed0d320924383939f0d211a7e2d085cd03ba184c30a856d0bfd173601c83871bb5168e660856b1bf509a633c8307071a09a22d0c039040208241c38ddb009a0e0c0f38e2f019e029c16e8e228a8347e46fd45279c8e12ec71d40398072383401c8e210a4e1504711459f8abe38c2293c52705e200e4710838705da396a2a0c2ed0a4f394c17883871d1d00e6178803889db19c4964409d89d613b201cc039013a0bd40ef83871ccd148633c8059053209aa236c6170c32016c02c8f5125de3ac20efc1df0c2618542b68ae888af1aa416b42ad8ac2389a0b0c6790cee041e72b92ef1cdd036e2628468813b38ec04e8e3d09d638f405b800f0f8a084c3d982010c321f0a060c6130c2a15a42a087aa813b38ec05b8213041e184c1008e39013a38d42468da9032238f408380f7097e27cc47d858f14c9027601c8e3b02c2186430b8e3925de387c1228457001e149405b86130402082430a865d0076131404e846910f637b4729869b018220ac3be87030c024a8c0f18e410a42167a04ec00f1c76131401d865d00721524236809d0efa03043cb8e52818321dc46b84c50cba1a6c37886be813b00e405b86130402082430a809d03c6180a04ece3b098a00ec007865d0a9211b443a87f710fa203c439887f10f638e401c81610c32185c9778e1f048a027422b85251b1a184c3048615055a20ac25187670a4e180c3498691036e1f5436980c10a1e036a2cfce3b001e186430b8e3925de387c29284c50076197423688750fee1bc4293869081b721d43fb887323ee1a4c39c88c9113a))))) (q (q (q (ReplayFast.packedGroup 6 0x7f40eb920506213b9611880cc9d9f3b3c771c20b02093b869288edb821a3b6607286ea9daf4aa403b4ed18476407275ec1e10199359e6b38ebd0cde0bdc8604ecf8c7618e43e38c7f020a2a8407186ea9d9b1bcc86a4ecb866a0cc45f84ec7834e0ffa75fd31d06213af66b3866f21c53ade07183109d5b0cdc1908c409d4f308c19b8bf29acf18ec3e38ea71d5a1bc417b82e11d6e3a2484880a705aa1ba4185811d057642e46b390bb0f8642da75bc25d1d4d3ad60718eb3845e0432758d0c509ba3f52756cea70c7619bc8618e8905ba428405382d506160aec021809301953aae05380ca9d531bd486b4ea78cde3a9c3788ea905260bdc170907f1cda4242754cbfd05ee19b485a84cf21753a9e337863b21863aa475386f517fa3a2416e90a1014e19b416a90cd0dd212e408e90d29d53430c149908d1cda0b748504ea78cde435a35fc03500b2148435f80769d4b0dac1ff4ea38086032a750c22f03c53a7e5fe86bd18493a6e33c8691119a234c8fb887b000e11a274ace95065e33ec20c8b829d2b309420a8bf09d2732bc2344e899d120bdc17a8fdc9d133f3417c90c29cdb18ec31c8e6c9cff2fd420c8b4c9ce308bc0824e6fa0260be48cb4e6d86160a0400e82d49cbb0c2c1694e5b831a025a72bce5705ee0b748a24e57a32e0b8489a4e4d80d2469a723c65d2735390632e8ef09c7f1ee49f043618ca20d8247fc02511fd35563a58d5484d30a4c134482b8cba20aa06dc03b01b5325e32d8c969c6f1714a034e31a82a503a3e7c7cf281138ae1e493ea91fb4fa447e4dc1863e370269ac6611a69298696e8a609193171c4644e27807a48aa6e1c43b1b85329e33c8ca683ef10dc0fb4e2581ba4dda711c1a126a537963328de495df1fbc80e417182e22bba2a8c5490aa102d62f180b490ab104442a4e2184664f8a70fc21f26d5385611c925291d7114c47548e788a6239a459c7dd11651a7e097869e9c23159c9fb4e0781ca49626ffc7e5254d37c630a91f08b4316847564ded87ae10ba6f2c04108d1378e8a18307221d378617782db226d375e0fc82050215204e17782db2269089e28480d7044e1f4c40980fe9b9f0c7418d895e9b830c6c4834daf8cba233a6d0c04f262d36767cd829b05523e7a6c6cbf70a1a2fea6b3c6410c7e18e40218065019e032c24581030202497225ac5ab09693556329865102e600b42438582998317c466043918e7e0e42683c0a7014647f244dc61f113613c2660c52f18f1320e3ed86b7285a4ee263cc1a90b7131d61198624985b08b49ed4ba7840607ec0f24b138d5612da577c27507492ba61538f9a95a708bc0708214954b19e41354aa18c32039410a46cf84061b3a532c60b0c1e35da531c221044a2a32530d1e5168247942c58d7693931bfc15d86db050926d6370865693671ee442146cf845e079436780c302c926c63878736928b029c16b48f98202039c9a048dd8fd6375a46bc23d021515462a785509193067c10f81c6915308749b647c3897a13ac68341bf8f863bf40df88a901823dca454c1bf00aa22a43e185750182084c1008f69021623ea0dfc05511521f0c30986170402082430a85bf037e15d48fc81e50ce6230c68d85d11ad9230e30b86150bba171c68c46738c26185c30a8b8b175e170c5d841bf8b7e22a43e18efd040208247038039025e07940df86130ce63d9a454c7c31dfa01543098619029e3a4445488c31eae3c247b348c39dfa3a448fc88a9029e184c30b8201041218542ba88c31ea616746b68d190bba131c2ed8baf1ede35cc3cc81e691871f143d986130c2e186430e8d1b1a7a141c37f8d749153053c7b98f5b0aea1f143d986130c2e18647b484eb1a7a340428886ff1a7d22364538528909f15d4a0d483b822e045476d482f980e163460547fb8c2e185438685468f87091c02a4739807a4864915468d87ea0e8a2d0c05508ea123c3468ea500aa03042d08eaa8d1b38847498e0d1d62053c1768de48ce7187426a8b8e8b43184c30c8f091d4d15be2838c008aa338c42ad8f2a8a4b19bc3fe446d8562034202ac46d020e149432e849d00aa196423985250cba12742368107049204bc33987ab041e185c10086190ad2064404d817d0ad204bc2b7452588da041c2a885250ce61eac124812f041e185c10086190ad206440be85a125de3d2c2b7c6130402082430a856e8b4319cc3d5846d020e0924292855102fa04bc100820f032215a430982090c2a3aac2b7c3830e66079c5524551893a14942a486730f5611b408382490d1a05f4959452588da041c339852500aa125a292c46d020e19bc339852388e6125a083c6170c32041a236c5250f86116433987ab00660a9432f81610a46149c2a884670b4215bc24e88e710fa21d440587f70d22325c19c846d00ed168629186730f560a94293855108ce094c30b86190b424bbc8fc84928b431f143d986f905763ac43788c0c8a47148c33987ab054a1a34019865f0ff5149633987ab00660a9430b861508c249b42928e310b4215246d08526893b185c30c849c8aa300e439c85270c26185c30a86190a92389c3e1882f25de20ec78e8551101e3d2a41dd1f90a4d20be29385491c4e1f0c01c87390c2618544178ea10aa2203c755482f8a9219b48e7468d822e045441787c30e2a1492291c5490a9e148a339c68d1e86) (ReplayFast.packedGroup 6 0x10c88d863f0f721f143d888fd25ca0f2c1e48cf90b322c022eacfaf1cda3ea20cdc3bd1e6601840f7806d0dd20bcc17780b70c7619643dc8bf1180630745a9822b0fba493c5fe85dd0a0a187c45d88251122232445481c9038e139c60d8be1007a389c0cd85bb1072108c43d8e4f0c0d01b637482ef016e18ec3dc8337066601b45f78b4d0fb6087c9278be50bba187c45d88251192071c5f6819b0b761e6c6418bf483df3ccc37482db05e60bbc32c91391cda029c881828903de300c60e80cf17fa010c02585051f7241ac2ea8059156107be8cb806d866e49b2030c38f1e66038c37483bd05b60bcc177863f0c7618e43e387b90f8a08bc06180c504f2493c0308ee503de07440f081db042a16ec367925100da1b4c14d828921f11b4e6018bfd183a141490b406d866e0ccc5f78be7156a2fd45f6850b24050186062822f01c60c14078863f0c7a18ec3dc87c5227239b44a2910327ca069c14483ff0246472c02b806d00c246347dc867b00661b4a187c0cf1df6029c1878eb68c9b1ec411d844f1da2010c0678efb0122029c187930a884b08ec3d88ed101c60c3c32641ef81c618fc31c87c70f8a08bc06180c503a2109410a827903dd3b9631c8ee483df49449ad41c9839207bc0e54ee581c608bc06181d108420c3c9ad4e5d847a475213cc7c70f8a059c9f2821526b6068c13c802c871f0ef472e838f05120bcc8f482f11cda3fa2709c5bf10892ae621392fe871f3b2c37488ed0f620e3c2259291203a085c118840511da106c2148ee514060bcc17883391432289451587db28610e3e8fd922f1d961ba447686d107b60f1420d842906ce0e3c6018b53184a308c5ec8be105b618443e69365086a1cfc55c438f8da2280c17982db23d20bc419c92b11c2e384c7368ffd1456286450b87d51fd20e3c9b28ab98eca2ae2924c19d0eca3c72917d1fb084e23b28fdc2ef05e60bc480c430f8f721f143d887bf1e120c3a3e7c5df1c3e4a643e74f838bbe387c92b81ca9dcb300c5138c2517c22d4c60e82f30a1a3afe3b285df257d39764768f5511da1ec497f80cc94070ccc19c8a029acf4bbc0348310877b1ec46b391fb1f060ef475f901d03f609747728f5105721a3631d86390f7e018c1858e5d0d1a0a12855cd85168a163c6bd4ee58f623b9275fc3bd1f06024c8fd83bd04ba3afa7b0c3370672294a75fcdb10f621efc15c830b1ec23afc3ae87591de34864774c3370672297275fd0b305c2423a754c1ab010d0ef67c191fb1ace18ec3d883bd1dd24a4480e8ed103fa08dc7658ebf25461ec43df8e311d520aa45608c1d0b321d746114ebf808e4b2c04b841b1d7d3ba679988ed0cde3d4471892a31cda0aa40718ecd021608d4460922e877b3e0c8fd8d670f620ef4021901d1da208dc92488b6877b359c8fd8f831dd223b4799810102063b341de8ef09e2f0aa4148908a877b3b344768091077a1cac7534ef1860a010c31f86590c721f1c3e290b321620b848478e6d014e3bc483e8215052619e40b98f1721561a4402e88cd23ee2a92774c6390f621efc964901d1da2109c7748ecaa5cb1ee43e287b10f7e23f40319422a59323b408181011e6619c4021863f0c721f1c3e292c91d6e3bc4053821502e63c5c24752c99e661ba43d8836d0ce21ee43e288fd243a4bbc24752c798de0c7c54852b194520ce461152a786da0e8a94ed29d20160b7c89652a3a82642ca94ec2f905c23faa772d01d1da23b92510c3390666288293bca1f0a162892774c1fb009a031c774836d003a0e8c1414db19b620cdc19c8321145d49ce8f1917b0de245e2936cbe70a162fba929c04f092d3e7e6018f9f18390ef6929832f077a2c02929cac107762fc2928c06b050548be5608bf1075a2f627b6c421019d3a9e753832f066633e27a8cf511ed93b6631d863925023b6408551e5a3ca4332910c0a901954866548833519f1485e5608c251d3e307460d9203844a38da8ffcac11846164460b4ea99d5238c279ecac1181a165460e4ecb9e7a0ce41908333142923b676588ed066e0ce450d51fb86f6359a8fac32f181947c686b82f91fa947961709092a39f16346754f339e66469e19b832106662f0a83acf45168a35a42ca8d849e373334679850519ad3b3e5818cf50b2a338a45fcf1b1d9d17565f88c1d17fa22cc3ee822b10da22fc30f85d50bb630343978c249f3f14145fe4f619ec2438a799cf3317e20c745e74f9b80de0a027c6d26900f93c260358f089f0719b424b4f798b3227f27bbc9eb0b3228e27b6d0a105be3f727b0c2e1213d3d760658eef81ce3bba7aac427019920f633c8521107a1a427a8c2f905c23f227a6cf4d14e22a2c7a7c50514cd3d3619a8cd70a1a33ca7a4d0d705c242627a2cf45167e164c5934f458b32165c6b14ef1840a3bc41884f3d9e7a289c18d8a3a9e7b0c7c1988bce9e6f33cc18e8c6a9b6336c452d831d14753cce197831b187d3b2e76588ed144d3c5e37487c70f8a122c034801d1e2d3cc637891aa9e4f3cb479346d38da601da796c6f50de641e2793d0750de241ca791c7b10f7e1d7278ec73f02ba499a78dc285002601ac77d8aa09dc318ec31c8ee09e2f01b49ad922106213c261cb82829df702940e880ce9db708f431d863904be3b6a766cea91d9a438a778c3f7015e4d6a754c6f11d513bbe05383109dd3)) (q (ReplayFast.packedGroup 6 0x1602a3cc7b1083651d4a3bc1f9089d51d636c87b907fe1004128835b05aa00a496d41c58bca0712a2fc3dd28bd51ce2f48628a8e31a8c363546f86a60ffaa36c6ad0b4551ae35186c8936b1b944da546986b60ffaa33c01b0052033aa32c7c70f8a046c0ad54638a6a31e292dc16524b55186049825ea8bb0f1c137945ca8bf05540ca415382a6033aa2ec3570741516e9778494a8b3118422e857ca73b0f7c79152678eca067493348c1879a4e7413788c0a8af0f5c80e545187ae10a4225544f86ae0e8a900c357268535563e387bf252648045a3853d014a012c6aa435f86be0ffaa23c24f049a3adaa22c5312525510e298857ca7ef01843644d9d8cae14c490d4ae995d2367299ed33d066a50f49fb533da87a50ea7a4d33d1e9150f611c862aa8774fdc18f8c3ca87303bc10a5437a72631b2a18d43106620c6c51e543197a20c7c514542d812204228e5c583239615f2a15c59919f92f4e5e9831d06362fd25e9cc43065e2f4aa14c599184d4dee711937b1c4950962de82030b094cf61799424838b1e0c99e81c495631f3420a822315624922a12d14505b6435aa0acabf06362b524e4c10913925054a10c013003a507611780cea813507418d9408a83b30f41978bcca82f141444d5249882a0eec3e94bd7886e300460f86110f9a4e6c1e2841b16a22f5c9248bdea82b043407089c8a81f2b5418e8afea81b5034197831b15955036557831d1569502618e8beea8035004197831b188150065e8831d17e54ff69fe9400a80f024c24b5401a1aa0a24887530da6664c32924c0dd043249229fec29f05264212736c7cd1cd947a62cb8a52839302fc20c813103913d468f48f50844f02ec20b8226a7ef29649f7c31d14714fae4f5831d13e14fa61e393daa7c717cc9964a7394e629a29eeca330a0a28e240fc81f0305314e39f93c2988b3114625850918a53116286851318891e1e9ba91ed24fe101456493fd15b5072635e85e703924cf43c3423f847e18aa517d3dd27c60cbc18d8a2ea7c74f7450a831d14354f761988335063e2f0a9edc35324394ee60ba83a680c301849cfc6670df54e6e2139374a73314149fe4d8d8c36144c6c65383a61e30729bbcad706362b02935c3d924d54dc6199936f86422aba9b6c333067227a29b5ceef26b54c6698c8b52a6a730941988a92a6571434601531d9e9e29c298cc331141d4c3e1988a8aa60b0ce450f530186722892958c33325614b962c78c18a593308c1988a90a5474a8c7e582db1fd54a8e17882df211d4a66545831f18d549b6507831f16cd495e9f886caa4870c8419c8a3ca45f0ce41908a38a447166460e521793fa0cd458051fb87760eb464f40618cce01828f9c5f50c45472e0b785449f5f09bc1e382b89e9b16645604ee586a62a9a1c8c15d07213b8610f840d26313b6e2dd85b5035a4ab2727c7dd248622ca45fccf916020ef62cc8cf2871f19a424b40618c8201841c7809307791bae237863f87ae3b42237cedb06420cdc56543bd88de19041de82db05e60e3c0788061050e094c15d82610dd60c2c31f941d22911bae32083bd04a6018415d82bf08de0b6c179838f0c7618e437588bf1c9e04242d19149228a1bd476dcb01063a2b5a237c641077a0bcc1298061071e024c15d82db08de0c2c177913906f60afa237c641077a094c030838f01260aec15f8edb05b60bcc31d86390dd622fc08485a32292451437a8497092a3cdc2ca846f08fe3b662c78d589d7b3b5c6d548bf8c7618e437587b10476113c1e687c7056622fa736c5e10f0d393e07293029c6f059c1d18c83824e0852558d22310d51a366f186f322360c1c8a4438f80c20ef412987b1071e47a48fd8ab119060ae4346830b03f640746d84c8385e60bc414386d304a638c48f48ab1205a19641598fe90cf21a4446691f719060c141eb8db0990719e4003854a956318ec31c82bb057e0c2c6d882d5079a511242cc17507491b4e17982f10cf51b3e1eb92908cf740cc37a902c8bab0f5c15f438f8baa0e3a31fcfaf06163ea22eac7b1157203321c7c3bd0f620bbc17982db1b621ba41c7863f0086033406580a70baa44e2326c2211c6d18fe1c78db10dd20ef416d82f305de018412987b105760c2c89c80cd0bab3af40eb91450c523d321c7cdb10dd20ef416d82f300c20cdc19c8a51071e010c52780cb0a0e029c8a2438f867236c4374833714a20b6c17982ef04a618ec3dc82bb061644e4066924f149e3af40e89141093616ec52b430da3e603fa14ec67b10b101861c78061053a08ec76c429d80c20e3c1de82f323d20bc47998e6d061a1ba47f48289053a2ff4601810b205a08f42828c1c853b0bc41798f330dd20a2419b8be717ca141c816421d843a07be20b87d280c30e3c1de863905e60b6c03081ef05120a742ea863f084a193231fc63b0c72168c99990e883df018493887b100c20e3c11d844f077a0b6c179863b0c7207bc60e8bfd00461bac2d180e50c7e010c8a286cf019e02a48a084fd0972123489e46cfa4fe078461285db228d18fe11d8ee0884b1ec411d844f0186074421241ef80c20ef416d82f3071e18ec19080230b462f345e285112289066e2cc8bd080c30e3c72e806080db067c9d48d2a80c33ccc37483bd05b60bcc03081ef00da066c14f8289065e0a7467985d50c7e029c78d91448c7f) (q (ReplayFast.packedGroup 6 0xcbc4fe9461158109e612f88bf00360ccc19b8339156a2bfca3089f084bf097c72e827884bf1b7c12f88bf2432248421a49a5803a03ac9ad49218dbe525449093350dbe269419a859714f1269636f89418b2e3382462ccf3066a2a2a21ac2791cba09e403086df28e2097c45f87b1243210d419a8a93044649244368827082a165c53c923d019a283c53385e7017e071c35e819f206217a454444358dbe22fc030949512424a6c39086df04be22fc6708597243109e612f801b0dbe01846c289dd13b64a6c3908f4484bf1ec413c8435118a08f431380610dbe10d413c88c528d60cdc19988bf047a038ca30825f25da2d345f4808928ca04c479348c5886a511c13c8337117e006c4d29335066e22fc00d8c52886b09e445f86df1242525499a88bf1dd20cdc19c91e884f30cdc19988bf003601844a08a1904f210d42e7c7b1247910d645f8337086a32e467e44358f62250450c8061003622fc199833704f21b7ca3886e30dd21ae411780e328c2042c7108be717ca493c5f68507093646ca13cc22f288e038c37487b919ea26945f78cd519ee1f5494d86b918a6332c283892319de1d8c2e7849b04f2024c08242798dd2335430889a5045e511c07186d1016e03140618279190e10d439f88c5111e138a629ccf51777165c66f4a1992820ce419b88bf00361ec452c923d0f7222fc19b83391282297c03086df292a248494d8bbb1432293a5ddc40f125e291a50cc3370672294c52f86b90dd2294430880610dbe5254490929b1dd21f5447687b90da21efc73688e928ba24bc51f8c53148d250619b88bf003601843d88941288e286497d89a50e424a6a50cc9410dbe0cdc45f801b14322eeca308ea6977722fc19b8bbb1973165c6724bbb803622fc199833712822864a3087d5169a2fa40e48be4943333d45c08cf719be1f540e48cca9283018436f8339066e22fc7748921292a297c503929b12821c847b049418faa072452748bf804622fc00d86df12822cfc4fe929106620f5c5604941917e006c19c936d121b1b3c4fd48bf8dbe006c45f890d1b0a4a4401183d7292524360118339117e006c36f8a8d0d9e4ac245fc7b11572008c45f801b0dbe1ec44868941142f10a49414941a8a24e0a486c8bf003649c436f86e90f621b449c18bbb1a9a361c54588c1043218443e680d707ae327422584350e7e057420d92671971232617982f11f8921162fa8844917f008c45f88c10faa0ce400d86e90f621b441eb9291089629bc52084050852106c308873f151e29249e186b90eca23a43c048bf8faa0ce4199801b0dbe1ba43689305260218449418405117e285c214841b0e7e4d4c50c93c30d7223a47099366917f0f1494841b9866e2c0a00dc6df0f7e006c0dc80e3128223245a288bf16020cbc5608093121a0432464c9410372038c00d86df0dc61ba43dc87bf117e166467c8ea7012651748fd810d021207e411780b71782104c2ca88b31ad221b441388c91b0614d492785bc9d7f3afc17b82dd22593afe89082e122cd3ace1709090993f479c94f49e3a82650424a0c1b9066e25044f180231605278e4f1871f0035278e19b88bf1282006c3748cd90a1608943dc8cfd13c61f3c5c249e3925e32b420787652662333a497c421125d25060dc83330b320cdc45f8ab501261ba457b850b01c6006c38f8940931b0d9c1b682be92832c143e78eb315351f3e20c87ce925f0d6c76349238be2518a481c58d17d522fe01181b98c36182c36f86e90f6222fc481892324324b249ec8d5315222d1480e844b1182035c1148231080a327c5e0843502ba02e42148d8b1f06387c0be81b89247240c45f801b0dbe1ec43df859913fa0cd4580901d121b07ec30d858d1e8a14c45984903917e186c36f86e90f620ce44868ee927b227fc80e844b044a08c42028a11083610a452689031529243619c8337117e1ba43d8859913e227d480e844b0a16085c11889e7080a106c21489ef1402240e35c8ebe917f1b7c4818923117e0f5c90c48bf92461b7c4868f790c361b7c19a88be9247240c49183d71dd1248e19c8337121a16644f8490d87ae240e36f94931206166401449038dbe524c2cc936c805327f41988ac0803724bc00d8061288e4a6c22d845d0126124a00dc6df00c21ec49dd94972536248c4f1801b00520ce44c683b5128100a648683b51205006e00d80290dbe24843d8901d0462031c22586e300c2106c21482d728e24a724f1c3d71241248e4f183391245525e127824d062207f4a2b9495a92a247419a89a6a92b0cdc19c8910a7771b7c3df88c126324a6c490d3bb13520cd449053bb866e0ce4489492f8dbe018449794472536008c4b0c96113520cbc4b5496186660cdc4b0492f80c21b7ca4993bb2536166449753bb8dbe23b403087b10032093c126802704960c440fe844f084e10a406394711ea14c66127824d04a24eea497c941066624ba501ca032631524e95892c8a6a74d4c1998339145530b604a945e82a708d4a1680912606082c06f8c2d02a60642a48c7970d99523e24b92f90df552360a0818ea4030f24900548b8bf210b43cf548980c21b64a41548188461b643dc835b2901521e0fd85808a7314e46f85485a4c603440238108a9071b3437d5475834e1084a3a5481a8ea0ff4a3fc1af05a951f6105810ca8f7082c08545318a62) (ReplayFast.packedGroup 6 0x7dc0af8f33184608ec2278c5308364fc4202821917c230943e682790bce2ff20afc0d502be07dc111831d04be1ec431f8cf90386173c1de41c38f6218fc4a08cf882bf07dc111831d04be1ec406a863f19f2006c0af81c2839307e49ca41c3863a0ef20afc31d0f6218fc5c18219047a057c6668733017e33ec3e684190bce1af4036947319e1057e18e87b10c7e2e0c10c89a9134e10dc03087b919c204c40e48cfb28d6333405f85e303961e7c2f5871f19e226d4306819f19ae070c06e8823104a20b4457815f02ba388c6758c8927d232aa0e5c31d1706338466685e3017e04c410c84050846072c21a8cab10460b0c0ce885f151e0fcc3c3876920b217ac67841c9839233320fbc1f70a721b64111831d00c24e6c4d689ab25b61c7ca4141f78a721b7411180d500361ec40fb886301aa006c030884490c714e436c86dd04460c7406a801b00c21ec40fb863f170a26b44d58ce3012604c496d86fb0212168c4309481195a2ddc66787870586178c82a879d20b1218636c86cc83ef0c6ca008b55180a3b4493d93f1083608641e28c2717c62f6c228819d02ba07dc4314539a9121ccc29c48458db61b743d887bf01260424a3388110496096c96d80cf003a028c08681fb092a14c424548138b325022408c2bf078e27223c3c04b019e00940ad45f9902642ec16e90988a73035429c85f88c4f081420145f981aa4e4c111831d0a6b16645dd427988a20674408886305f24c52111c25f003601843dc87b10a6a31bc13c8b6728d6088c93f859929163cda111c01b0a6a097c626827916ce31bc3d88c7115721af461f8223082a492443588d91cda316c2cc923d1e6d09e612f801b0a6a31bc06a827918e217e4313884510c1189e3d885991e6e08f431345f98a6a097c00d8c6f0b2e316a13cc21904be006c29a8c6f01aa1ec43e68279047a313435e85e7017e3ecc61881c918b617e461f841b250517e620c87cd0432492443588d91a5618a42f48c6683931f340e4427984be006c29a827918dd14d606a853527e217e429a801b0f0e4e6c5b447878bf2006c639806101aa14d4627927b080a1ec405f878725f631b23c3c2190f0d17e606a85350a734e4c430453581aa006c03094890a6a3104a1b8c4f130e261496d86dd18ae1b642fc8b690b1e16546318c5d0a7217ec63484af0ec117e636e8c570a0a1f741118987130a4b6c2ee80bf0c3e22ec41288a9290230ca29ad48901aa006c03085350bf216644338407121617d4a3a8c2e9217243448548678776088c3ec8061088a21b4433894b0bea25fc4c08bd69297252c36e806116be2d9448593090b7e17ac5b18e231219252e5ae85f518952436a408b588bf314d45ad8599187a17d62fc93088a6b018410c890d0fb20eec209844510da209c2cc894b0bea25fc4c0853525b517d62fa93088a6b1b6436e87b9189602fc29a88a9290230ba29acc4b0b7e1744632853525ea27724a5d3930b2e3162486c599272630f2485c94912964b6a3c3c987130a4b6c36e8c570a0a3e0c098872118b91b3e0fd947a81ab006c3d880d501fe1b3c18f831b13d2514436780d5063e0c844fe831b13d2006c07f8a012736279c48680d50d9e0c7c4ff832113fa018400d80ff0f0e27ca44dc5df08a2204443182f9104e3b823c3c5df0f9a1af4408947913dd1b3e00d80d501fe27ac1988aaf0f0e1b3c56a478793d603fc0308331155e0ce456b87870f6251423c3c2290dba2b3c28687b115b6226c54c87871599226e36e8acf0a1a02e42ef8e1f117620947709479159103fe9f5831f066a2b2a06ac01b1216285c50694310d9e0184485801b142e283406a831f04be4b1c07f8a949023106422884e7a3d64d9a07fca8d0fa2298c36e87b114d229cc2ed86bd0c3e22ec46c80ff142247b49ba8a4d080a4d9a07fca690d7a2a342ed87d114c602fc7d994791499035600d825f1216285c50692c7286228f4367801b18da006c63987d10dba315c286822101aa1b4462785db0d7a02f430f889b117622f423a88911022139c07f846300e2124a50bd4891b6125d62cc8a489217006c0308a171b6232e4485833512e9360e2cc943a92eb25cc4ba8bd6921732e400d8a171b620184484890b17ad337e2f586229973006c50b8db100c20c7c18e891112262f5e38f92da951f02fc09885e31f7e3fcc1c0879d1ea129265248a3d066a3102524c31f063a297250bc01b0f62285ca289430942f285c4304a0d8036218494889190db24a0c03087b1157251e41bb84350d9a24860668f5092330f5c765486190c24fc44308921063e0c6c3d8859928a22892465c3d708952186490831b00361ec4368859919721b744308ed124f60f5c5eb8c2090c31b7418f831b086e01843d886d10f7e2a3c48c891714de28943e692db0c222ae41eb9479141a407452481fb08a21d94a27886114821cfc4654cb98b32248418d825f00361ec494c863f1839314e55c926d0c7e2d4a50cc5052661277625985b49243097c00d806104f216644bf898125b6165c3908c58917f164462f42798b3231aa12fc01b04be0c8419987b104f22f4431f8eac84f309e400d8e5d04bd10d635682d284f3006c190833704f2166461e427984be0c8419987b11da216641eb8bcc84bf1bb47658db124861664367922e80371b7c00d88bf04be09e45808b3f066a)))) (q (q (ReplayFast.packedGroup 6 0x3f341738fec85db0bfc1764187830e0852629cc1f182a164455f4c339866358a627c28f105530f61918c4c96c7018c5b14c3b8f721efc2c282030b7117462e885dd1abd1366332804109b12dd67ea84b91fa515be7cf8b750a2215ba61cc58f19d530ce6198b270b0e2cc2619c5951db12b965728323067a31aa617cb9d081232c256acad517dd2fee5608ab506562aba55ecbfb1586163455e4bfb8b324b925edc58f182d2f5e197833319990bb6176830121212dd65fd850b17ed2a3e547911b21c60a347dd4a8f951e3e841478fa8951f0a945ba4a37946e2a3a5e3c36b06fe4a3c553409f813e514a5a7c5c1169d2efe393801a97770c1c35f4b75a11a0a648714b69822e15549594b658cc2197487146638cbe198c33291ac96c719fc1404b5f851e3daa35fc2990d7d2d76025856110890b6600b82d896b32d647db8f9d051e3e9a5accb5921820a6483f4b59851a0a948804b29863a2f1a592c37f03212b96679832718792b6e5f0840916a52b5660e832b17992b3e05280ce95971cc45eb49a9806648d491548cf919e00d47c647c784a21f1a38ac71513512b267dc919f2186462c01a8daf26ae5122547ca8f17012a668f882f3205a0bc48f84a958e621c7c4da4a8f881a32a2539c5c71a1d29a6125825b005928fe76785358a6a28fa172d01922720b948614a63875e0eec5724a4d8032009c0674a4586ee0af251fca3f15fd26ae64e83ad167d24d64d58599126928fe2c98af8946f104c2038b74942f356c2c78b2894231c1496e827984f22c92506d2e128fe4aba502ca05099a12ec8c14a05a31e12e48c34a019402102c20b8b74940332f42048bbe90cb387c43293648a6f06b429b44c5898a45c24f9c0bb1f6527be2f2932493bb27745038411148d139e273936493db245c4d1832912fd279e40e88d493c30afc1cb82ba93bb102c20b8a04939314246a649ad898646c23e3c7c700590c36186861e935304ac2a24987930e27b41dd83b5147d261e52e89ff075a29124c0c5f726c525ae4c08987146d25864b58960930326a4196832919d525ae4b58341130126a661d834118c125864b08a8a930f29541958a8092d733cc1948c6a9297252c4b58cf9065231ba4b5d1d12569252e4a58a908d3b25ac34e89f1065627aa4c0c32d187925ae58089fd06522b5a4b0ca39065629624a5d1d114b922fe2cc88be928305dc63e49338f721efca124913a0ca1bd4831490d8cce1b123e3c7c70f8a048c641490b835e3aa2481c23d01ca042a462d3c910d122a64f089ab06562612433c7d90889218e5c08ca9082233da422c12102b52096855882d104a2cfa416c5990b2235d2412c58d1661208e33e848a9023465c37891948a6f14dc2de478781ca13f229bc5bb0a6e181a375cae5075e2c02355d1fb1d3914e6299858082e305c4a11452383f63b8a21ac1fb28f9109678d842519aa141c66544258a161444661430f8f8e1ee43e287b10869097e35584b282a71f1c3e28105814a028c10a408f9b1a054c50f401b820a023c00d87b104be1b7c93588ec84bf0414047801b0f6249ac5174223a4fe03320a9c5051439041600d809104460cdc1978441003608d404780610f62054c36f80e3288e3a9c4b0810525364c4c6aa87871839054e11184410036023c799810902a6523a111c01b0f624c4c00d808f061e1bb41998223084a2fbc12f8ea6884b02440718235020a1b9c3d884251da1097e11a809101c60414030944704be0ccc48142238f62006c04786ed04450c3e00d8235011e1ec404885390a4633e46118ed1089e0c6c63786e7061e07b2291c0610036023c0488539046a1bac0719447020a097c29187d7804633ca291c7b100c2006c04780910a72148c37587d715d208d407181050dce473c212c44f061f1094929830e8faf02440718235020a511c4b58c1d253635543c3c58d182d1bae3d8822384463cca2e7c6ad05a914e600d8153285a0244a474523846a498c1118105086f038c799422387b23b4206ac0af0429023e00d80d5011e088c21b8335066e2a4404a83dd28be385453c8589150110de00d8223011e1ec49a583dd086e0ce4774809528be38547b0858914a910de00d83dd044603543d8934b19f20254a2f8e1519c21624675422381aa1ec400d934b011e088c19a83371522231404a945f0b2629e2111c01b0f624d2c047822306723ba452c809528be164c7b04223803603543d8934b19f233cc04a8222886b4ae414243bd82ca5234016425f8f7e3554a2c929a8447164ca2f8ce083ef0db420140d58036035404786df0f624d2c30d933c8397122c24a408f811e006a0afc2f3227103563d8801b26961b7c0478a4901aa057c61681f7066a072a0fbc5931871072e2c98a3482bf28e419a943a81ab1b7c18e943b063e0c7436d80610db2244448986570f7e164c52994450b1a2952047c08f07ba4c0c10592368037006c0af81cb01aa4dc49bb40d58036057c0e587b10dd603520e5c0d52726006c0af81cb04460354a0a825f03ed09e62c68b2083ef1f5ca06927b2736106c9f881f70b262b4212fd40d24f6106c9f8940d273601843eb81f7126224cc39092da84472b6418d8ac283ef0c6c54b8ab311362b120e5c01b01aa018436c87b101261bec40886cd04b61ccc29141c38ca615120afc0d500361ec412f82230636) (ReplayFast.packedGroup 6 0x4c4c38092710c464cbc97d81fd03fe26dc4aa8baf0e4e35ca4aac5bf262612843d381f30f4a183c2f589d312aa2c2c5518afb13f2105c9d1933e92ab12843d381f303e21e943078a8712aa2e2c505851517661b7492c871b1769274e304860f1a42274c54285151afa1b7492c8e13176b210c2408e730ded2a1e20c89ee936f35c45998ced176a17ac6bf84f9882e27ba250c4a103fa082c27c89b70e0218343058d810e8e491a4dbc4f9094203b4072820b0a9218343058755136e2a1c632847f13da165c9238b370e121cdc6ff832919dd3d8e247940509293d7e33386f6936f4e0425044f9894207f438084f89277134470b44f9894213e42c28f5f0b6213ec2d584a70e9e1d1c10886091c2603b4072860b127626dc4f6c66d091d24ee2a4860b13be3cdc49d8dff13d9277e22f8f45230d24ee4ef859712753d7e27c84a10b0a339c2d8c7b70aee460a2c2c211041618243e4847f0b0a16c427d44f98942082c3df84f90b0526ae4d58cf29e8b39cc3368e869e6f190432987369d0f3a1c79b45ad8c123a1c79a87c90b5a3cde79784cf1f093cd66cb84cf1b3d3c7e42191cf23d21b74a3891d293df17949d189ee9d0f13342698f3a9d03182470987370f9219bc2d68f811e5e3e1474088a38dde133c45144898dca122428044a18942389c743870d1d1b11fc6734e878f7e152423f91ca9ce7117c3338f9a89431284713c47f0a0126de22f870d0b56195c31189b691173cec2a685571ef616ac7c244a1911619b425084f3091d26ce26786ef1e69222e4d9870d0f7e516437086e523a2195a250c66d0cde47a4250888b1e3e3cd43778f449117222c7138f5f1ce61bbc451488b90fe21cc44588a11e6e379474344a1a3d2199c3378f631f16128474651e98cce19b48f3d1cf23a73d8c25c8f3a93671efc673858109e626ca8e8c549003211cc9c351cf897a133c78f51a58bd24ef40fd86249b0f1ec43d78d868c9319143248489230d46560d6802ca31f0f840ca4c6d8a2a35322bfc5971a9d05ce2978c6d27f615fc3db874f040605cc32b84ad0b79461e4da84fb0a02129c1058e6d0cad26ce101820b136616f265fccbf0b01368e0be8da2a307081427a85bc99cf15fc2be820b0f7e14020ccc22f033129f6307860d14fa35ca609c13d0e8e521a53ecbaf0fda35bc9388ce71826189411e834114f9304e307860d0fda35bc3088d3b0c42346428a8a7d067a4f446094bafa4e2183c3068ce70f4e1e9431192fb265e16fc53e8baf082e460c41388f10f0a0d0435a86fb1add460e306860f03e64cfc68c512d8fc647ca6a3ca6d0682351a855c4fb09fa1efc82cc20b0b09409627d84fd0f724e822dbc5b50b6e1ee49d5501b83664d327accf1f099a3d627ddc4b909763cba499c93309f51dce3b987770cad3ede36e88429f671adc7c24fa981ca14027d3c7bf09e616127cfc0190056056a37ec7e10df9382626984d708e6013c7044bf18c22183c3058d4117e234f27cdc6a70cad3e3626a8e169f074bb497d80cc9ec308bc0854f458c22182c25e8e270a32228444544a590fe1292318c5ed18e91286308860d0c161bd428c889f114a21fc46984a10c621aea79bc6110c16133c37785188ac315849624aa182062a8278dc0a900593ba6053802c97f3028c054884297ef18443078bf708fe2fe2713c6110c1a1a6c25042a38546389a771c1210059228e308860b11453b86383834e9db31f9422544a58d3612923edc7db0c3d393e1158e4e9d9f08ec9e84ec7887a1d243e44ebd8dbe04da56fc0b315bd3ab611c86249d53018437f4ea78032009c0654e9da3a60a12736c74f0b053856230853325e11c4e36f920f1c2a0c4a075c31323fa03ac14147118e261c443e44e5d96e60474711c0e723f9385607382d69147379428c8877914621da709c70b0e121f2210dc21b083202e40e34157828a055c9784daf9af2102c65947458e8a1d0c32b4da78fd60f6c9464d8d8e2e4bda6c3c47f248e082c2804d658fda1bfa6b1c42b24f5355636e8ce38fc21bfa66dc7470b0501f63f7923e80f701f4000807a97e31fa43114a15942a2f3c513832917e1333e35384b697871a043e44a1597860d041958a1497872f0c1968a1a997b4ec401692f100c60c5a65ccbf314520d046114cad85120a6c87b4ca5849a0c6264ec169031d14fe386853e94a7294c19a8c9c94a7294c19b8a78993b3d846704c118c72369a604c1bf001d2dfe11c813d8fd21c0209bc7e70dfd001609e8005026d2dee02d86f10cb60aac75e4b6596f632942088cda95cb2d345fa841117b928065728c110b8a3022431ca0110c52d8e1858b62969f17642e08b7e95cb17645a74ad595ca2b5206dc65d01b52d763328b648e9707745ae45318e9614c263ec7e528a131ce3a6944e98df1d34a2e4391876a0e42636c74b288531a63f492fa98cf1d3490049238ee6248a497c775125d318e3b793e298c31d2ca2248598ea6216262ec6851f3511f6306847c98b31e641c44c57867a0cac5e244cb89960bb617684cf09ae12f480d4a17942e315c26784d72001315e80284dd22d5285e8bd916f09a2402a382c4db099a4012180c04725550b9e50b8d6484f31c1413c42e585ce0b92175c425065e15ba173c2eb05cd0bb617684bf09a24692176d02109724092175c30105d60bf47e442e785da)) (q (ReplayFast.packedGroup 6 0x14b44e789cd0332355c2798d790e5e1c743068d6d0b5a1dbc4da93ad040a13d42dc8563091d13ce296860f0c1618a46ba877d0b5a06646ab860d1ada346c28a8a7f01ca13cc2db85631e3d13ce29681990c16183c6ab85ad0c521e1c6ba8d1b0d6e1b943be89cd139e18346b68609094e13cc4868e871b3e19b470986568f0f182c3078d751a36145453f80e50d6e1df43068d6d0f0e140425387b9121a3a1c7c285630bce31e45d846e58c16183c3728d1b0a2a29fc2408fa88c531df42d681990a5a182c3078d57139a273c3068d6d0dba3d7c3148bb1124606a43bd86430dba3d7c36692128f531b740fe879b890214023bdc7730cae129c2dd46298b5a14b4305860f0c1a35b4314877b00fb01f4307860b0f363c4203ec1b70efa01f4217479b8bce346a3bdc60b0c1e14b43068d6d0332355c3be86dd0e423d7c2d689cd139e24b49938563094e346c32b834d1d0d18a62028417082233a465981b30ef60ffc1b5844a8b5b48fc296860f0c1606646ab860d1ada17c45d88d1b0bde35e42b485bf139a273c3d387a51aea1adc28a877f14fe23bc47880e511be209c78f84a70c5230543cd8a650e321ca43a289b5286a16b23cdc7a90f4a183c305868b0eb60cf41d48ed119d118a60f981f10c1e182c767809319d2105c90f452d8c4614b431485e9225a29f2314c52d0332183c68686291ab2145497d8a748c531b7430781990a5a271c304862910a6384a314c6dd1ebe18ac0fe92131ec6210c2408e728a5b1c040fd81fd264512862af8e8c87e316ac746421b826210220ccc21b094206641f8860d0c1e165c3808623047217ac59643f18c1e0fc4250819904364c4c2cb8b3487e3152410d87550c521cdc384870b03321284307879b1c4214b41f888ad0dba2ecc28a92fb141522b630487c910a707fc380452d8a92086c3aa86290e6e1c24386870b0e0626c430686090c1e2a543e4802f1b32364408c852d115a214c1a78351071a10446c9837b1b292a560cc821b0942183c36e870125f608e438f8597166214544fc49d389ae134479d479b833212845d7462983321284306860f0c7619b433392130c5238846b98d6f1a321adc8f48f3b249a24ea314c667242612843078629176e2ecc1f886b70dea3e2a314c199262606643cd86290cce484c336821b0942183c4e98d211afa47a4542c9b31115274e333866d0c1e49c438f91e90b56165c3e9c7a703e607c43d2860f15f62cc420b86b70fa607123cdc21b033212843cd870092ab0f14943479b8c1a183c11c8597165918a6333866d0332086c250860f0c523a1c11c871f8b2e2c2a1f8c60f1715066610d875509421524306860f0c1635b41f881990e3e2ec439887370cda199c7438d1a8e631c2c3868c788e3f183c3058d790a9218242f28d9b0e3e1b747098f5f0e6d1c7e307860b1af235d468d83651f6506661f8821b0eaa15240cc8f3f0c96150e33386cc83331284307860b07e235e43068d6d033219b49098d751a36114622891e883331284307860b1a3615241f8821b0eaa1cdc386870b0b7e1834305860f094235b4303883f0a864bcc2398049033229fc28a92131ae9150e306860b0c1e12846b6870d0e1620fc38483f11af2086c3aa85491e6a3a0436e8d7508a31adc44543f18c1a182c30784a11ada086c3aa85490c121dbc22883f10be61e5c68d854323d21c7c42184fb042203948c18e13255a005c6e8847309951c7e307860b139a273c54a45438e62182c30784a104361d542a4845107e2346c3cb879b081247e4306860b0c1e35b425389cd139e1c7c54a85430cad1e6e306860b0c1e12846b684a704361d542a4845107e2346c2f98bb10f2e27344e78131165e1c7c54a86570a864bcc4e986f71ae9150e306860b0c1e35b42d686810dee14046ba80e50a2a29fa204ce5109ae133c6ec8e911c650fc6306860b0c1e35b43b789cd139e152430483f1094e346c3cd8bb10bc63c442a1892d196610246748dff14c1150e788860d0c16183c6b6876f0a923b542a185b31c8a0ffc0988cb3165e10246ff8ce88f371dbc3cf8667035237c43868ed50cae26d40f381fd03fe2f0c28044518c1a182c3078d6d0ede1e6c3cc83f11a363a1c33692f3089b38247c68f8487e33b6c38685b687570f9c226421b92aa183c250860b150a2ec41f88b2f14ca1c9c1f08d790bca086c1d5841719d2113611b844c875712844aa8a650c16183c1f88b2f150a2ec43938d790bca086c2a486071e21086e307860b0e4e35e43d381f303e21e9420283710f060f5447888e911e6326c413885f10de071c1d58ce9083632cc10d845114fe008c62f43ab816e07c43d2860f0c16111407c83ab14fe30540729346950b255430584a10c1e0fc45978a650e4e05346d38ce9150a2ed421093b3063a317a5dac22d0c1a182c3078d6d0352079c0f18e2d1d22156c78249d38c1e182c28a926f14fd1f4e7bd85551e750fc6250895514ca183c30589d3176227344e7860d1ada1e9c30481f303e21e9439587270e36369c6bc89b519d22a145da923b1966178447488f310be21bc1f887d3068a0ea41db83ad182a326c76383a104ee1dca2f0c7830bc2346a5dac7491936346c1d685e11bd21112542c60f0c1610546bc49d38c1e182c3d381f303e21e943938a871af1255625087a70c1a07cc0f887a50c1e) (q (ReplayFast.packedGroup 6 0x1b6427b86fe83531844305807d0c1a351422685f3040e17c432587371b4e33543078d3d0e8e1ddc2508d050c12365c0d48a6f0a2a353436c84f70f9106a66cb86110c1a182c6a281a9137e26f43078d3d045e02440498b1918020edc775837f06f63a84061810126fd16ce26b84cf1bf11286103807d0c2218343058d45089a17c42398049002a47e47488d050be635440d489bf137a183c69e84a10bc21dcc58c840916e620fc38687370cae369c3a38cd50b6e1aa47508ddd14de16cc65845b786f6372c36544098b6e10222f0c16b045a06422dbc5b709ae368a2dbc17d1ba51286308860b0c1e34f42428f62889b128410386110c1601f44df89bd0c1e34f43068d45089a013c2398cc102e612143b9444d894247e4308860b00fa34143068d45040e26fc4de860f1a7a2e9c2db92d30ee6330422645b78e6206a44df89bd08be190c2db44a180fa1844306860b1a8a1cc40d48207137e26f43078d3d09423414743845f0c8616dc1c291e125a516de0f587990d9916ce20580f91be5128603e86110c1a182c6a28731035212822c2c37307fd128610386110c1601f44df89bd0c1a35146828e871f76117c321924f1eb1117e3b98e730b75081e10386670cde19b431d807d0c22182c927845f1a0a199c33689d288bf385c7078ddf114637e2103c07d0c22182c8f48d0483334ea43c1407d8332361c03e41c5838a0ffc431407d8942183c22f860b139a273c2c2820703321ec468d807d09ee35d428a8a7f01ca2e4a27bc7e70fc21cda03ec60f0c16117c25089cd139e1614103819909ee4ebc25386570dca35d43f0819908be183c3058d1b09ee128410389cd139e16149d784a70cae1b946ba87ad00fa1ea40d48c7902b2158c0f387bd1d0d01f625082070332117c307860b1a3613dc4e689cf0b0a4ebc25386570dca35d403e892d0ac61b3474344f78942183c22f860b139a273c2c2820703321ec43d685690abe13dc25386570902123a250c73508be183c30581990cce19b42c28d1b1d0e1e446bc91e91aae1af4445407d8c16117c0cc87ef10c6183c5d8807d1af1117e2c281990fe21f8c3f687e9040e1e9c0f887a50c1e12842d9845f1a3a331c69085b70b7e17a42f687371a1a2e2c336871f0773105c296848f092e0ee404a8bf68b6f1e9c0f887a50c1e3ab463a8b0b17160eec20b84a98de62cac433445f8b0a06643f187ed0f5a117c2f493af0c4a129c0fc890d0b72158c743445f894216140cc87f10fc61fb43f482070c1e1cdc1b2866d23d23a1c2f6845f1aba2a146be445f86ca3a1c2d587a703e607c43d2860f08be222c35b84cf176633ac79484170a9e071222fc3651d0e16ac307845f1ab2125c04884a88b6712842c281990fc61fb43f482070f62183c6bd8d7f1a3e145435b8a83047a13fc31285ab0bd23cfc2448d5a8b63105c29645ad847611222c2c1990c1a183c30585851b0e35b22c2c4a103321f8c53e44a19b0e06621f8c3f107760ebc57043f195fa0ed464242078332081c3f184a107e229f2296c78326ba219a103c60b094218340cc87af0f621c3430782071ad9128638681990f5a1ebc307860b094216e463c82030e4214b42c285811aae2ec42f18f710a9e153472291f91e5d161629681990f5a1c3425085b904061ebc307860b0b02346a296c1990f5a1c3425084f38b7207e431244a18e4206643c887ad0f4e07c43d2860f0c160fc4250860709e635e46ab87e70fde35dc674892f1b5e1784479886f10ce0eec1d78b2f18ce326a27bc4fb2306210a279c60f0c1635d46bc8d570e1a18f43258d1b110a1b1435b84890b7912861f881990f62183c3f687f109424f5c28080e512d512a630785150d6e122453a44a18c9618f40cc87910fda1b143f486210bda1fc41f8870d0ca6194432287b50f621eb4304860f2306210c2d784a9042a13cc633816502a2022c0ca837d06f60f74928849709ee1614377852d094235722c2c60f09122a3c603452d8c1e1bbc35b84a11a1913de6758bb31afa305c20b8b5889e7192c31e86c50bda1c343d3860d03e607c43d2860f08be26dc24484f30b2e2cc2279c64b0c7a1b1438686ef0942165c3078b3515461f4c58544a18e1a47e4725854f1ee912264458f7b23f2153c728445f8c1e35746ad8d5919ba34345d28b210d6e105c1dd8f1906f63bfa1f8c1990e1a1ec43d7820788fe4164280419989e60664386820708fe42aa0ccc4f3033219b49c342078912081c1f884f2833313cc244845f0a5a0664304860b0942272c2978e8c88bf118422f845d126512864da8649230e1dcc32b84a7108608442d887c88913081c279852d0332183430584a11abd081e279847f09e6081c3868ce6840f1834296860b040e275c4ea84f30332357c4f689b50a02082c2448ce71cda158c7398e871a451226296860b0c1a081c4ea89d709e613dc24490ab09f61c344da44f78c1a182c8f48d22891311fc279420789e6081c23f9024840f13cc29681990c12182c1038205042213dc27a8e130b0a1edc3a785b90a5e272c4ef8d10840f13cc10387b91c4d081e279848908be14b40cc86090c16081c23f8501187614bc2d989cb1a223d143bd42078e1a16e410182071f4e384a279c52d03321834307860b1ada273c4e68d570b5a13cc6bc871d0ede1cbc4da93ad094e195c3cd860b0c1e) (ReplayFast.packedGroup 6 0x5cc33380530c6206cc03e86111746081c312862b0bd22e7c5cb8451170d081e03e861100a618c43078b9903f208e454f82071826060c5d085e90b2e2e5a103c0530c6201f43088173040e16ac8f48b86840f05cc03e861100a618c43338e87170d05ce029863100fa184430781730c8a056c0fd8239040e4b4c5cc4207a5a6071602981b324e201f43d3861103e607c43d2860f19a2350c58a841709f234cc2f4862317e21fb41dd84a91a7d05ce0298631036649c403e87a70c2207cc0f887a50c1e05cc385870d038a33445cc81f50bd213ca0e2c70900a646940e241f59a8634cc2f284f9082e2c545bf8d4118ce14b41d78c90838b1c24386870b0c96014c0d9927100fa1e9c30881f303e21e9460985812526080c0fd862b0b7a16e42f6924f06ca0d140d4c1b1170d05ce02981b324e201f43d3861103e607c43d2860f02b608e41198173035226ec4e28953126e267c29784f9137106a630787a503e207cc30887a700fa014c0b9846102b607e40d987730cae06a42f4852f08be3a1c68041b38fc6337a0d4c60f0f4a07c40f986110f4e01f4029817302b608e40ff92710c121cdc3f486230b5606a40d891e70d461f243a38d3319a2350c27c8b148363330c6858b0709f233fa0d4c0530fd208cc11e81ff00fa1844304860f173228245c387470a2a1f2436c8b9e82e7056c119823903f249c40b981830bd21cdc6098d3319a2350c58a84f91731060e2dc87ad0c4505ce2f5920c82b71c04312813d0f2217a439b405382b61cb40ad871b0c22182c03e8d370c1e34f40ad874702e612140c18b9d040e26fc4de87a70c1207cc0f887a50cae014c58c81310352363c7258a871aa21dac3b686a31a9a1bbc72841a9963234dc5ce872706fe35443ae89ef0fd6105c66a40538c22182c03e8d370c1e34f40ad8747040e18346a289bf137a05cc2428773090e060c5ce87a703e607c43d281a9025e06cc24b805303621c9c1f08375070a354492a81c4836704bc69b8b9d137e26f4022818b03621d743938375070a1fac0e28d508353183c305861100fa34f40ad8747231e024404a8a6f18020f846e5833f1a99056e0b9860f0c16184403e8d3d090e26fc4de860d1a8a06cc0ad81f9036206a458c808b02a22d1a0d4c6110c1606a20adc20700fa1844306860b1a8a26fc4de860f1a7a05cc242877303ea16f42dc815b002a06cc69b81831a0a181c5b987910436097a0fac15b0c22182c03e81b31a6e081c3068d45137e26f43078d3d02e612140c18b9d0e1a07d422f8d050bc63a1c7048f8483eb06cc103870d0e6e05cc305861100fa060c3068d450b563cfc68281f504371234029804f089a102458c41f5892e010c176415b8c22182c03e81b31a6e081c3068d45137e26f43078d3d02e612143b9848703062e7423983910e1a14ec32b802d092e341425681f50b762c640ad8f3f04350e4603e86110c1a182c6a2860f1a7a26f44df820702e612143b981b308e634dc0c185b90b7a341430387970f22097c05483458b6624ec79d425f8c22182c03e8d050c1a351412f86f7150a35320fac20700fa1844306860b1a8a26fc4de860f1a7a05cc2428773090e1824246809114de07d4386853b0aee1cdc32b802d095a34142dd85151e7e1e446a68f3515961f220fac09102e61234307860b0c2201f469e8d37040e18346a289bf137a12143b981830b7216f494987090cae3cfc256888b1a0a03242d941b3840e01f4308860d0c1635144df89bd0c1e34f40b984850ee6121c29781f5092e06cc58c8c612526024404587af0f7e29bc0d885bd1ce6341437b8c6c83eb15a423885b9036306c48ca41b38c1e182c308807d1a7a18346a2852f02e6121c0c18b9d137e26f40f887a5092e07d40d881b3035a32c401680450112010c2b88a6f0b7e17bc6828d510b6627ca0fac60f0c16184403e8d3d0c1a35146a78345277a1efc3d785310a5e486c64981f5040e26fc4de8173090a1dcc0c18b9d0b7216f42f78e730c8e34146a886f7076e0dec6a68ddd1366128465843458c16184403e860f1a7a18346a2852f2436324c0fa8207137e26f40b984850ee6121c0c18b9d0f4e1e94101816f0b7216f42df85690bde125c682811d1aa20edc24485b30efe23bc42b8391068a100c390837b196239cc250c4111e3112260218f1a876f01f477584cf09a23bfc8ee8dee82e7182c03e86110c1e34f40b9870d0e1215f20b9c60b00fa18440c18207137e26f43078d3d0c1a35142478173076e05ac66d873708e61136307860b0c2234f40b58b9d00a601240278d050322065411b823519aa29bc5e3837b017630bc6f943b78c22182c3068d450c1e34f44de89bf02e634dc58c83b70afd05ce2388172876f182c308860f1a7a18346a2874727f63d8a0fac3a9076a0eb46a78cd50e8e1fac3ae41a99a9e165c69b41838c1e182c308807d1a7a060c24281a88307060c25086110c1601f43068d45089a34142f985f11a6e081c4df89bd0ee6195c386883f249e16cc3668488830712840d48183092d06a6250848e830701c4308860b00fa18346a2844d0be6081c2f8864b0e6e369c66a8d051aa234dc2df860f1a7a1e9c0f881f50f4a121c0d484cf0efe23bc41085b714de02440498b1918020edc2ad81828b6f192c308860b00fa18346a2844d1a0a17c410385151a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e411fc01b19c607be26b8b0303de0cd44ff41ef83de2aac11784e483df13945a484d7047e2d0400d84e303de2c742828b1089c72c0c20b85df1c3e22ec46c84e31bcd139626b8b0301c60cbc9e78ac289af135c01189fe89c71af458844d786722d14262c01b26bd08fe26289ff06722d1411f83351605131600d8d6503732d1401181b8894f27fc1a0833f160631f456141ef84762c0c1178aab047a2d042ef81ef1c3e0c7445d8ad91122482c24c8b11017e1af427141ef847a2d041178aab0bbe08ec58184130fba085c0728843093207bc59d819f0ec64ca445a88af105223a40e382f90f0907be3be823b160608bc555823d1682085c2538b110a222d14262886d03de0cbc1d48ac30df6024c366866b057d131658886bd045e2aac05f8499047a2d042ef823b160622542728463065e501c56144ad8af6122a254c22f03cd12863558b44890f0114771447188e22cfc5868507163111c673d8b3c88c3170c24d861f270a16a21a2c461164e0d1419c89f688c30d144fb831f15a2117e36f935e88a31fbc225444d8eea51a2204c23b274d0fc63f78ed0877308ec1e28448876f107c2274345868a2c9c190802315a10e461eb8448868b1fbc011863f15a20c6c55d432781c63adc8fe82150dce494206ac2d10156035218cc3d10e921d72176c1191dc10b8e17184d109ba470a171d1ad09ae46a2119c7b707fd086e32786410d99073e0e79001200a12e480141cf839e45ac25f9168839f134426241c383862f9461a83271999070e62b8c3d17f9017e63a805f03ba184c11986310e021ebc3da8089039e086a02fc63118ea17dc11987010f5e022410d94590f6a4e4c09e92ed0c260b8c0e186cf1e6e017a0e1d4590b02160c03281c3042a037c08080e303c61b2c7a8842105a10b8e119939318ea086c38087af0c261ed4a2c824b00be49c408580e303a7024c799405f8202030c0e9805f26fd070e09481c30349073e0e786cf0b020b8c329856085c751642c08215024224a211cc5790429086e9c992ed0d9608cc318870105da123411c82e301ca2b7c04987b1043647f462e421b8c6208e411987010f6249c49c9831904350b8e1718643095d0c6656f809302020c64799423998ea17dc0488233027a08e4176848d01261c043d89271272613fc26592ef0202097a176c08904661c043da87b118ea17dc93893930c26024c2478f6308b618e432082ed086e042a176c081034a024c08080c3042a059c95e825f862e3cca11cc23904be347c2c58b1084bf162438f4239961234342c88d148437240c9c684b0840f093c65241f5a43647ba0f9c43f0fda1b7c3e441f18fce0f4c3ae41c5887a05b464181b18e920e8a0ccc355073d060e0d281e28107020c79c82f905c22dac6fb408381064d84742409b8cf21a42041c09b1e064d8475d82df005e09841c1808306f20ae204dd3611d76026c6fb92bb05b639a204dd36105be3aea04cc46311ea1344266903080ef01dc6e680991d061f1410987b304021bfc0c1819901363e1c7b4800f0dea1f143d986ff00ee373404c8e830c32498c31c863b1cee1a847a587c31eb506663e287b30dfe026474180771b9a011c10982012556060e15882b5062e40740498db081373e1c7b4800f0dea1f143d986ff04260804705810b01f22b1a03bc0991d060924018809b00e2060c00781611ed21f1410987b30402185430c86ff021a1bd415580fb14e2246c48f80771512200440587f311aa127c64b81991eb506a62958078833338347c3409b8c2e186402c805b013502660cc81a90cce0bbc04c8f1283530b6c764419985e63e1a0c1c117022a3b745918f7282e7010401f903882b71fbc37c40bb83f6407203ec7290e32195a029d2db0dfd01260298173036201240d9866d0c4a188c0fc87e903061c342b187368093014c0d88631036605cc336927100fa1e9c30881f303e21e9430785e9009233445cc81c503ea08e40ad404982e619b402981b10bd211cc00a807d00921c040ad87af0f5a192c38684b3197d01260b9866d00a606c42f484730092006400a8e910b7e47e431881b308b649c403e87a70c2218240f981f10f4a07e40fd81ff047a08e431092d30176066420481a883331dcc5b985bd0e1a3cfc32b87470d461f2205dca9f13ea2bdc58f8b07082e02ec0cc41b182e619b4029807d0c2218340d885691d22340c23991f90092081c3f187970e02102411c8b16840f05cc33681b10ad21e940f881f30c1a18443d3807d00a6183c69d8473009247e46818e9124e2334c6a58605040e178409e862b162e0d94204417380a649c403e87a70c2218340f981f10f4a183c0b98d3b19a606c410d8d4b040e1c0409e862b0f5e3524176807d0c221834681836504be479a176c5bf24e2334c9f3855f24362e6c94983f10b61097e03e84af24c21a9c1a2421b80fa184430687971a06479c9308344840f08cc5cd823d14da16fc20b81990176340a0d8c61100fa1834029927119a61894311823d0fda351a0b9c05324e201f43d3861103e607c43d281b302e6199c103825f03f208e410d81831d0e071429781b08437014c03e87a70c2207cc0f887a50bd2086c0d8425f840e05cc02981b324e201f43d3861103e607c43d28625027a16fc2f4821b1986342c68483b90361086e333863b00fa47a49278344840f) (ReplayFast.packedGroup 6 0x94c14d85f70a9206ec1cd859720ea2b04938809304f20ae21cdc09501220d142c98c1c868b49c4476427996021a741378a628377001429285f70eaa006c0dd41bd8e1a39ca0ddc5490eaa1bfc3f086fb0cce386c39b414980ca117437f87ad1c92032c0a484890146210c977414980ca1a1493a944b08ba392406680cb0912341c7bf839b2436041438a81d92659046600d86fe800b1d6400241138376044c09d4005800a0dd4002811906e6411a08cc0050a4a08343aa837302fe156c1b890d521820524387844321be046430483451e7e2adc37d8ce0823343542ad825100ca117408c84b909a24acc8688fdb0222122208cc25106e643545ae84b909a21c3c8688fdb1ce61a9c240924e800b1494032845d023242948ab824b008e0e1c1c1866f20be454401f855b02fe05248ac800510e249e425c915b22aa1e5c241400582fe21f440e8005027206f40888ffb005a029c16e911e8293156c26681c10b6221c208cc5250232052413c8095155a12b486a9047057200fc08a855b02fe14a4342813925660ebc90a8b5d068a21e439088711ce612e486844ad8ace0ac4294838d095909e60a482790ace14a41c5838d23de12b22b3c38320d114a608a855b02fe4acc3178c8e895b0e0c8804279a08e04542ad817f256618bc647838b071a47bc8454149870e0e148604119895a011422184050a4a08343aa806508ba0e1c2d9824d0d0a09e414380950a52436c2a6811907160ed47bf83450e6a1c840a48657253600b49788535859a47f21a2c34515f114a62b38e11108a4a8431885348233153438381191dc2214442688ab10b614a42c883be84f31a141268387008a003c032845d18ba16dc8f7830b243a3b5472690db016615340169423029205043d7827925f6025a2d9c4430572422c148838d0b6621641d092d923fe17b63d787bf0dfd16ce20285ed17a912b622184050a4a08343aa80650712092c023866f0ffa12b42d9904f05220e342f68c8917aa025400d8add0dfe16643f68c868b67045401f84050ab605fc09c92b3102a18bc330884b191e0d441c683eb07da443c2d9911b0a5a439a292c20d091a0194292916d0be6432c1258047070e0dcc1c1866f20da454c8c487fd02fe110c88284ad05220e342f68bd5012a2b722f9c525091a003c041806508ba094c177918906e20e1417882db05e6407c89d91ad0086093c29680a70cce31649ea87bd084200b445b91af2416481404992eb02024ffc0fa4525891a1d64292837106e6182a292c5f30a4a12343ac914d22d642a414f860f070a418401e81150486152c419863310960d441f582f105b60bcc80091230a5a45ba307c759091a182e30590a88be712343ac916b21e219e42f990a90a9600f483083850c170bbc8ae45f3870619bc2f9460588ae0b4c05583168be712348ae804705ea0b7406890012246024c75545ed9db2112c22492a10f5a1fbc0fc8b6f07fe31ec2088ca0895b11741cf83a10416059c3df86810e1212b432b84ab8956210a2d4cc730cad083624685a9041a46a43ac916a841b16a43768755041a1a2434586f10eb245ec2f690ad105615242ab83650f2e45da2f6c755070e0dcc1c18913229e45842ad803f022a4acc235859110e621f4453881d283604ec8ba81c10e1a45dc2af8f3e841b16a43aa9179041a43541c3837320e6455c2ad817f022a4acc3178c8f07160e342f5910e841b17cc2fb85490a9a156c2ab91bb20e646fc3868f3f041a26b48e145a9891a1bd42d485ed23c642c48b68665008218148bf85ef097213448b990090d4e50fc8be854d08d60ccc9ac4605899a17be19984d88bdb1bcc37a848d0bda46b433385a921961bb436586c90f321aa46f045ed8b521bd437687550bda17bc2fb86050c16437c30e86cb0f1e1ccc3118d108c1b341c65e460b8bee18143cb83650c13157c2b690db208e00fc57187f88c0b199c26684b921a250d43cb90de8bef0a6c12cc66504b117be2a4854d0ab6155c1b287970f3217bc83b45f3853613622f7c3651db21e3c3cb8623233647142218ed508fe10922f6c6f30dea3b345ae93f309b2010491584cd097220e48e491b910f611ac2a4854d0ab6471c13f8f2c8b531bcc37a848d0b52478c8d6838706e641e48eb855b02fe0454959862f191e0e2c1c6911b0bd70ac48f745a98bd61bd402387550bda16a480445ed8dea0bd41c191648bd719ac02380d10cd61d5404a80930562006c2f583bb0b3216441da8321067217b44c3885914a917b69388a39118229022f5c6ed06420ce419b89eb13e20c4c63e91ae8b673f9c880838709a216cc82745b798ba47bc961921d25dd16ce2ad803f10e221f440e8139000a04540de8ffa8b634a2c00245a98dda4aec049801b0d96032c63e8d071b61169e3cb890c80533174011845f24e200a22bfc50d163500a60148599270515f61e282371c562ada2bdcc6916fe025a2bbc0e3062d15860728fb68a5f1d1c2c0452d8d5225120f7c76903dd14ae0b492508a2b10141778e888a0f1d4c9dc44ff8b561c5227cc37d06e64872279c05909e507d60fa92ee89e70a54a2044e58abe0eaa271d2a90d25135e33780d0894f2b7c96184b087c7019c8fe43ab8e1a16ac2a2423f87c62ada036c5d300d9087e3f583aa83df087c2e387db270a169a0dcc1b9047e2d1425381ee8373)) (q (ReplayFast.packedGroup 6 0x19422e829f0512379443a88a105b6439c127833306620bc4177851d1fce440430e8043014e445c01681e105b10c8e3548604833f12341a793fd050e019422e84d1099a12e419181cf0c3213d4353819f0cca010414f8289023211ac88b802f1fce21cca1f80430152493445391130b3616bc1e090ed04a200b40918aa11cb608520cfd3fd091a0d3c25c81cf064613d490484cd033e010c05493d507de4224916907b05ba41fa1f7d3fd091a0d3c25c81cf033e0c8c27a920927aa02a402184cd0526427c86f82dd019e0784860434f869e420414990ca869f0a7c144910486474ff426884b9039e47740cf829f05123f9a0e7c1cf053e0a2488541cfa1a20a4c841419fa7fa13447e382931fb5052622e87210cad044e22e84851b3903ce47281cf029100a60fe8316800b1d540028029012a024404580fd0646131437d845d003628bc180811306ca067c9cf80f286471d5400d88ed1d962adc11b841b203a1ebc2be91ef06ca0c5c18980d1043b039c78a41cf864a0c8c52d414994760cec61f40fd841a0014014808b012202543aa845d01fa289c00d88ed1d9649c455b8113183a106c21393b31406300c05c850d200903f61068525000a00a40458091012a12343aa845d0df61314a1e801b060228bc37f87e1029203f43338113033e14a425680f38d0a03ca089d3b11a0e4efc0b2814d103103f607e81d70225052685884d903ae169a089c82b09b2155c2b381ce81fb20ac26c859325be289423f8509180103ce29584868053083402f81490052024c0798599183a0c6c19787d718d503ce560831b065e2b5c0118b0080531d5400d814900be0014292820d00ca00a402392cb012e0a1c83a88250b52152423f821d009203f407980f904d6044c2bf9008822719743ab846510e621f443a884b103a1fdc348838707060dcc31986790cea412c8778e9721d600fc08a811306a20d3c09c83ef1e3908761299179043a197433c8691070e234c831887b260d00a60148525000a083402f814908da120c3aa801b20ea20942a4847f04b216a407c8fcb0aff16c42cc857e8b630cd418f8cf318d6341c9df85ab884e4a822d4cf79151500a60a48005041a0a1c1b2802911d9120e8bc90ad053e1362236c75520ea20942a4847f04d645e48568393853e20aa135c4710b32272454541498df60524180846d0df60524335824b09061ad43aa84c500be0014292820d091a019422e82870126006c15886ff0f961ebc3f0826b005a0e4c2d585a902de160429d8533189231445668c4b186a311c2e08ab08b571d542d5816f0b0214cc18e8a3e8b5703fc18f8ec086071174242816f060516a645f80fe8727032c36686a7039d09ae335826b0d9a1aa435381cf072645c489290f3060e16a405188428b5331149ee4393897213048939177244e0b748b0426b86e60e1c1c185ab0b52197413584650c661cec33c867510e63a5c74c904b21d643bc425811507260d4442b83ef118d16ae2cb8593281d16a68b282f52012029c16e912a84d7119443a87f710e647dc2d48691001a43dc8b2826b05ea0c1c80480a7225516a6232887d10ea20743fb869122ca419401f813b05ea06dc066900888db1bec0a4866b09061b7c2d480e708da0c5a2d4c6df0dfe1ebc37d81490cd6092c241875500ca1174a1185eb06261aa413c453d8cba3a6a1cdc6df08ba483c189820b00d21aa4181c5810a7a195a0a4c4830eaa131402f80050a4a0e6c1818093003605240ebcd070195052637f87b30f5e0ae4342944b155a024c14386fb00ca11747bf93d502e202a405188430916486c90e8579020a09040eb81490a92096484782dd214d0c0e1cd84830df6017c002852500ca025c18192eb06ca4f542d4907d211e0c1c557859917990c0e22e824d18ba47bc36f93111a0e0c0a2d4c0410cca48ac41c887b08d6165c2c98abe8b4f45e4268900887371bec002839a8acf15248bb854d0bfa16ac8ba45299f96134485644ad86ca13647e590b120fa00ec32e86791d25121e22e824d0d0a16a48f744838df6001402180470737067c9cf839a8903289420bc59913d10e6e3aa827886cb046483e8293216109e637d801b0367338c366419f8d524a8a08cc29f1959017e3aa805f0fda046202fc0050a4a08340cf81b30b2e16242a6855b0aae2cc423f8b1b04f2017c58741c7a15e121c81d405fa4e2010c28489fd01264bec02f81c684f345dc8ba874b20c5087685692cb21e906ce1068525000a067c938861b0366087406680f10126040497d87b104f20d9432e846510ea228428e90ad0cde1ff418b81c286cb45e4858851d257622848c088750cc2119213cc4d91bca0a7c43a91791142147210ed3e71a2506ce1068525000a067c021927103664f9c066809325f6071e3d88f330377341c06741b3836649c459385911ab206ec02f8a52837711fc69c8d6b24e233840388bab044e29e404991f483671f8c7c1419f891a06cc0cf81cf142e1a9c38281bb09a2169c8bb41bb8b4e401a0cfd2711a264f9c8968b91161e333469882190b221f6468e819f0b7e174c3118d250f5e46920cfd12d1a6249c4666821d10d623644368827082e06ec2f48d25033e34ac17c81c6837718948039177047a51520d9c48d0eaa15242cb8589166211fc58781cf142e38040d98364800b14941068755000a) (ReplayFast.packedGroup 6 0x91432e8011030a444433c80db05221a4c469887b04d20262148c75906fa49ca06dc135030a444433c82450cba004434888d310f60a4404cc65d205a00ec06d846908d646cc04c85490a9a0eac8de4291830a1174032824b008e00b4134c0a7228a0b741c19196830b1174032824b008e00b409a82450cba004437a82690b420a4434b88d310f609947f48489014a028c88684b903090a463ac8446830b00bc23288710a9a155c8289115030a4462134c1350dea1174032824b008e00b4122865d0df6004424686790d22234c43d826504d212240538eef05223a6c2348307007e0e1c82e42918dea197433c869111a621ec46691f7097213348a091b7060e001c5e7846b012a15342ad91b50e9641c2134c65d0cf21a44469887b119a47dc14884cb013202cc0568ff706220c1c5e78007056a11ac80585490a9a09a481784ff1ff90a4643883871f8909962688253807611a2122c1350df60044246806508ba09148d586f504a644f412781cf204203e417890cd008e00b405984cb17fa024c5334253891a091412982db2199094e2468245220e0c1c09a91ab0dea004412982df2041094e22e80650496011c016848d0df63bbc5e78095056a2b5c8b7817f070e41ba122c48d05e60be417082f7048a47941c1912e848b12340e78fcf070640320e7c24f00ca11740218ee8826b04d41298e31026a019422e8043048a00b412781ce848b029c0e7c2f303370b6c8a44135802212340cd81cf05220d3c13281350152029405386fb05c609148e191a91bc646c42618c4c848b02a405386fb07de44148d6824522750fbe05480a70ab60e1c827905b20f20916183824518990b8e00782e30de646b47c4854d0ab6155c8e38f27239206160c2874a869f019422e813504962bca132c3ef1d9a11b413286fb069e0b8c07c832114610b8e8d4855b05c511b681986f320550fbe13286fb069e31345fe8a67065202546668b0f24e20f9e2ca8d28852304d40e786fb091a019422e824b008e24a401680ab014602b42658291189a0c7c53342918d1a0f9a0e7c45d039e04d4125804725e1073e18b8135008e018400d939d01a1066e22e81350496011c148819b25e20c5c371867d00fa006a0cdc1cf08ba01941258047005a1bec246819b016602ac05384cb069e0c841f3c33914610d3e049810b0476070a0cdc1cf0df60044346834f0122024c5578f3324e208ec5e693a703350d3e37d83391d96025415a89eb24e605fc171c3871e4d0a460e7801106420cdc14880931792008c5f4429186720c84023824b08ba288451a82b525e20f9a0e7c45d00ca092c023802d039e0a441a7845d00ca092c023802d0df61234171831f01f240cc0bc82e105ee3fd480b80ab06ee31341f3c289062d0b8e22e824b008e1bec0088a27012a0ad44fe828905c64edc54592711b610d3e8e182f920550b8e7a7858f14e211fc54042918df6029c77780a901463b2c6d882b524e20a441718a8b0512210c98e42e3863e31ac286828910863152148d1c305c2450a144cf2300350996171903302f30b8c0bc902a848b133c1f741cf88ba092c0238011012624a40e7911b0df6034431d8061062e2f3c799830704764f2c8a441cf88ba011c125892901261bec00880d100c20c5c79993f11d3d05e617184cf203d04d6871806508ba0b84718909f008604d2008c48d00ca11740bc86fb08da4ff41a784ad099e1bcc2928529051200440e78043011251547ed41cf895a0b84718909f026b029c127802c80231234236834f0a6e00fc9fe8179095a133c5ae85250a520a241f3846510fa207437d8111002205dc0488135036e1bcc1a784cf14ce03e46e88fda802300940888017091a11b41a78537007e4ff40bc84ad099e2d74292852905120a441b283e708ca21d4450887d048a1bcc22986fb050e019404b80f10a3a146c30d861d09d2437c2b38c3320ea05bc297812b0a76141c6b08c9504c6099462d801101c6127c18b8b13039d159e088834f16ba119443988a72566163c2af90db28360dac852453788da05e425685250a520a241488365208e0bdc1bc90c08a531494236908b02f20bcc256452588da05e425682a905260a7c1b2850986f60bdc83f43f587ea04b2256c4ad05260a7c84644ada1c60a2488d446d808e0a1c26b444786fa43e21f7c4bd234505e6143848d02f20c041a783e78ab60f9c1f782a9053e0d941bf903487df0f9c845904f06fe04621f3c29105260a241b2837f208d05e6143830102f10f063f38052833f14dc3014179850e019422e93fd033e0f041f7829105260d940bc804308da427c18384ad06620cbc1f38509012e040c292879d03c21b2c98b89771df60d3461a862b0ac2122c22386031d521dcc9a44525a1be189430e8c4a8a13010c048922721be3ab430e8a3887cf3adc98583130dbe006c1f388ec895b0fbc1e0829302f211b484f82dd218111b6021806508ba093c9ea80a70a5a00b4256846d0356121c18b92af00c20d8c94d44ad80864f542568799090d12b629693d501c61084902417987de0a4c1e08fdb05ea430416f8179213d121e18b920f09070184a3843ef8782067c246834f21161974232887511420fbc83f93fd21161bd4333833105ba147483d861d0d525244844446d81c639221f7c3c121160aa41bd83648783067c246834f27fa))) (q (q (ReplayFast.packedGroup 6 0x83415c868524ea051c3af87eb03fa0c643ae8f7f0f7e1d1c3a18e4d07cf47f40eec72b0c8d05e637d81790da63b320bccd1307ce2c3a090c1fd23f9026611080990de205e48df874b237502668de91c32382048442281dd0131088629486f51e61051e1068aad011a025414384a524e204f437d806508ba01c400d8c7d01fa0884766848906420ce43698a3d13fe2a346838595005a4efc0a38a7a84432a445a28d85258e362c11087d10a6e109c20d8bc1276602e42ef8d5327b2035c1864537a58e2a4400d8449254207f45e091fd01721064902901905e63f32294d1a90de646b2292cd07277d0836252806508ba08340018017004a00ac04b823702ca14260a08192841b47bc10684b58fd60c62106d1ef094a49c437d8065041a1ebc3a9901d046e025c0228824841b01948f784a5041a00542be8096841b47bc25292710df612d40458045041a05d4412420d827a129425a8043008a3d448f783a306a61bec2468655099600146974045808a022c09e8ecd24e63c9c14d817f041a2b0a25ac0650d0a49d48f78c5d049a117404b802d02ce08dc9088192894b49c421c845d0112024c11d8ed10f5e1ec43d987eb094a093462e91ef01c64a049908d071c6e073a252c09301221bec0088003094a49cc04d816f0b020484793817f000a2b0a252c09309fd04f637d837d027a024c25284b524e23b443f5802318ba004427fc1852446308a272cc1d181a4bec29987af0b0112d6252813d01260df437d8005096a308c26ec32f19f112d637d813d094a024c048804700ca1cb433787fd00220b8a252c37d24e604f404980910cde0e1c793838302fe05cc2d687fd0886004455a446d92c21a742c7896a867b32e4236833f067a2972236ca91067633e209ec6fb08da23b4236837d000a092c37d845d012a0ac412e8ef10e5a1c6c1c3838314a604f49398f2702e605fc221833913e104f66d8929b062e07f409e84a5066a27f42ca8a8a894b2c042ca8cf288db0df400286fb08da025415883870df60e0c224844b03fa1ec43f58317258e1226793927302fe0ce44ff446d808e019404b8ab7046e23741c081931d96006c105816923de0c5a223c47f07df047426583ab865e3332195c1ab276607d2148cb550b322a5a136d3ff048b073c0854173a3b2204209acc1717960cac5f5409b957a314a041c09707b22852003c5930b0e3062000c0030022123404d8083000e11a401f80012092153409090dc800300fc000854d026a0484095903502e619e434888cd23ee09b41c6903b05ee0dec81e4185812602445604135a10e410c33c811f0d22428c46691f704da0e341bf90ae81b715342ab90d902424112041d0cd05f23f3c04190c90ab24b04090903e810739ac041802505ee42d445b88ff03c240fc9df854f02024ffc863409b8022123409a80db01360be4866409b88ca0be443a908d0fee026a09ad0c5210a119433c8cae81b7000c01280170df60044246800708ca43348408fcf0cf21a4446988a505c2424c06d90c90c3a48a428e40db9a26005c24682f7216a078490280930e5a0dec01dc0051845001e43a87f70d221a5c33c908d0eb2142483e4003802204d4122865d0076036c37a800705e6133c17c818508ca004409a824501b6001c17c84cf0cba0bcc37a803b0aae000c7ec9089039e3a6c183909c800709142ad854d01b6001c00881350cba00ec37a82f3099e0be40c2927900060a447e38fd71f7a19e42728e110d223f4c2cd84a511990a46122855b0a9a036c00384cf002204d4179803b0df6073c17086f50cba40dc83d909b1d361d2c1828253812a0244765418590ea1fdc17086910cf23f1c0e7907a800f04d406d86f50076091432e801100ca11740c2908d0cf21a4446688d323ee21ec1328fdd039e42841838e9b000e12e4266846b21a643842a684890152437432784b4830b04d406d86f5048a19740088041030a379423584b9099a15242a682530cf2152a129d10d22320eac88a418590ea1fdc17882db0d2219e47f481cf21d1036e01d8135048a197400880db21ae444433c82530d220bc40c2867a84a7234c43d8099030b073c7a440db8cba004424686f105e6421433c869111a621ec1709099039e3f5475882528077036c122803b099e04d437886fb002206141488bfc85c7025c6348f3c8523133c32e86f100221a5c469887b08ca152443888a500ca025404982b505223a6c18282e307de16542c389fd1662143423f8b1a87df34a430d87e90a321d7427486810e8e122a171d07524e2252a148c38707060bdc826418580220df407e403b826a00ec0c2875906fa43d20c2c03b026a036c378845d00ca092c023802d048a197437d80110cf21a440c282e10ab6165c134838720ad09a624681cf0166132c5fe8095161d00ee09a80db0de20044122865d0d2e061422e80650496011c016848d0a9a156c01d80a70706395a01dc6f10cba1a5c469887b00763f94922825280771bc432e869711a621ec46691f70cf20a44059803b08d2137447a84e5204d00ee01d8269000d0a462658e4700760e1c7e1418591a621ec46691f701b61174032824b008e00b409a82450cba0044475846b1a6a11940c292452046001c0598269860e3fc20c2c45d00ca092c023802d0912029c884913f060e001a06dc45d00ca092c023802d026a) (ReplayFast.packedGroup 6 0xbbc0b988b704a6020c0498db113d64efc21c927107ca036c4a040838df6020c1908f3324e22f32041c6fb1d960244041832126e22f442c78595179602c45e440838b324dba03ec04500be000c00b80110df6019403e80950122020a03ec04500be000c00b80110df6019403e80c9012e03bc60e927118d20fa2077c6fb008a017c00880c915822f6c022805f00221bec064807d00ca000c00b816f01de0fa40bc82e281df3d341ed8c22819301141eb80c881b7117423f80ef24b9032604980998df636c203ec04500be000c37d807d0132024c1e683d312d6252c2c8869c8133011402f800300fa004437d8ac1182e0f2c2c88c2280fb141c095921a80bf0acc62e4045808a024c03e81470df60014778404580fa051c09e86fb008a067c00284dc808b011402f91ef243a01f40a3813d091a02647669273044203a4793800506de2fcc2218172813301f437d803a80bf011403e81470df60044001885901b605bc37d8091076649cc61181850b32165c272404580fa006c03e8147015a04f437d806508ba011400880030572005c012805f012202649a8868109164ed4799405f80be011409e82b90022051c37d8a15276a0474189405f808a000c0128017027a0ae4008807d028e02b437d806508ba017c245868126a2049404cc6fb076649cc8ff405fa76a210c0728a14808b4bbc022920b01923172022d2ef00be317496180b309ea13a403e80ad091a04f425286fb00ca1174022809924e604fc412861b026a42cc85490ad099e1464450887508ca21c42a681c6826b49cc14f916d22f2460402084cf0a3221dc93c409980fa051c09e86fb091a4fcc154829b219643542678099024b024406dc0050679026609e8ecd21aa123486584a50df6209430d8519114221d406d834e808b47bc032868524ea512c03e80ad027a1bec246845d01323b340228221005a059c0748f270236047c0c483a30136025c3d792fa8133308c8ff8c170a5616342c48c1d181a4f04968405fa5de1a141438095011a032413792c30d620264939807d0df62094056805f037235ec2c58d690e6a052204cc07d028e123409e86fb01fa026425040c981260a1c03e81470df603f44a5407d819201f404680931e46051c37d81d71b61032609e89e308ba019403e808d015a03240168093026a051c37d81ad0fd204943968a52835b11743ae85350e561d12092c1471e4601f414380950126123409e808d0132032422e8065015a00b409281350df636c413785951355049637d869d04d2388a064c48d027a01f41438095011a024c04c8135028e02b437d80c90e1a04ac09281b1035a1d1c299875d0fd2294c4f189ab0b2a485a0d6cf7f04c230243428f2325de39340ee92c28193009422e82390192098460486851e4601a4726871b1e460f9a04cc4a51d9a088402080e91e4e09642a485570a9a17bc915883910f6026493c86f50972471c8e4827f237103a62ad825880fb051c37d80e900f9067e766829b24e501f609f813523de31741308c091e46019404b80e3264201f411781c5048901f609a8c5d1e46019409f809701c60984604929723de3b1c3f4807c827f051c37d809111d904d6056813d00ca117400182b9002e00942bd8135033e0594116813f0325067e09e82b91e46051c37d825f027a051c15c8003002e019404b86fb086d04d60018017027a0ae40a386fb00ca01f40fe820b026a10dc04b41358a12000a03ec0ad00f902c629980c8815b0934015800280fb02b403e81350d0a02c209acf23015a051c37d825e819305bc29740b19e46117462e91fd0d6214a203ed2971e4602b403e81470df6019422e8843016249d424587470eba1ed406491ef284603a604488ec81931bec246801100060c5c50a816f0b02070c9ff8103099502c637d84850d0a004418b8a1515aa04d4048858f17f501f622e8015004a009c00182610d0a31748f78c0911ee47f41648ec7016602bc16693b30fbe39349a4807d03ea1c342a240ad9e464a5c0a3813d08ba02540498aad05720904130944b0d0a3024064807d01d212ac97780ad033e47f43598f7f0162502a0cfd44b015e0b341068214815b02ac05686b281d304f415c8685155a1174064807d028e0254049808d091a0194016872504c23024a2582411e464a5c074811b038a4ffc7bf857123fa1ac40cf40e9841603a497781798e8e14e2074c6fb08fe03b423640c9827a0ae45568093011a02540a3848d00ca11740d6820b01d200b4064817901da08e67bf874902e105e697787470b0214ec258817881d30ae411c80e925dd06b615c8261181209045568f23252e1bec257853706321a14a25845d005a07149ff8f7f23fa129c35881ad0b7212243034537895e0ae41308c0904822ab4791845d25de047411c91fd005a07147bf44af85723c8c42192ef047203240bcc4cb02f108e612082b90a6e08e218cc0b32586294c34e859512c108e622e8aad05721a14244860704c23024a25929708fe3c8c18c8179099612bc05880ad047216e229bc2611812090429a875d0f6212ac977831902f2132c0598f50895703a425545358d0a1efc3a487471efe01a429a40db84ca11944388fdb0a9a411c06d874b21b514a638d872b0cad12963318b5d219a196c86544898e2e1c8c32b4319a896341c082820d82ea3dfa0a3c13d00ca)) (q (ReplayFast.packedGroup 6 0x4df422b400582de47bc126806508ba011404583c9000a0e74a114045822605bc8f78c5d008a1a14000845d25964b5c02f83c501de115c1b885b681df0f1412684490712199c0fe8357027d017e0328045012e010c96b811302de3174000813d0dbe1bfc3f0814900be115c07792cf080a08140fe81e306620cd457240ef866231748f7921b0af211fc36f86ff0fda1ebc3f086b501de4ef419a8be717da2ad45fa8bef0a1a1932092c33517c9017e8f78149243615e423f813d18ba1b7c37f87ed0f5e1f9c3f086ed00ca011404b8043022605bc00086b5091a05e409293bd199e10bc2af818900be05cc50e418993ba297c0c2c413142505ce197817282f347bc0a4921b0af211fc09e8c5d0dbe1bfc3f687af0fce1f840328045012e010c089816f00021ad407793bd08ae4b3c10281fd27f210140b98129065e12020b9ca5913e2295c52f8a4f14a2141490140ef98ba1b7c37f87ed0fce1bb4077414998ba044c9d992ee827b01144764113a3de01140a483c511da47bc0a483cb07321a140328353000a49d462e80010dda1b7c71f81f3024a044c31391fc82271a1412686a9027a39343338112829301148f78353000a4b5c9658c5d0d0a093400093db0b6e0e249778b630836482c476813d0dda1bfc3f387ed024900160b791ef008a0934032845d01160f240a483d5000a508c2f6833c82df019434291ef18ba0114126800108ba0054073809718ce054e333813e82930f242be8237028f1ebc80e413fa536195c35491fc827b1a9c3338e730e3a1b32077c0ef18b904d6198833517e503be83a845f147e04d4077832f00fa289209ac335147d04960228c5d000241d422f812508fe298451f809b067629da094ca5d065e28a2092cc5d0dbe1bfc06481f481df06e4546859514f5036e5a88c01044e308203ec59300f90326333870d09ed01b60d2822f042a042c061816680bf28148c9918509b6404a022c0450002024c62e91ef01120194342927528960934036805f01061174392801b0f1e1e243e4874d0cce195a036c0450002024c8f7808900ca017c036874901631f7c3ae406d80ca00040448093008a017c62e91ef0d0a49d4126845d00364c84036802d08ae06ac77240ad904a0ccc04d406da3de317434282c9016602bc9d98e4d03ea487438a876f0f2e16ea02fcc5d0106038c8f78685049a117433386570d8e1d3438692cf06c207d40598560808b00040498c5d010601943429275049a11749328f09008a009402f932108ae06ac0368e4d06fe06f4096406d80ca1a1493a80931e123174071944b008a0004012845d049a020c02f932108ae06ac10a822f047a08ec10b809100d9020e35186a9264101b601291ef243614ec094853324ca3174342824d0d6a117402f932108ae3b9436593111d7a38fc3e583ff080a020c036832f157e307c2cb8c0a80db33dc5c08cef199602fc0364083947e0cbc03e85950b2606e203ecabb0b32303a022c09318ba0224032868524ea0934000845d005a02c402f93211a0e02cc72692810089017e36f801b00c21224a384045812647bc90d8c5d08ba0194044824d005a0e643428f0907520004071809124ea512c99082c1059202cc057826d042e08f4117804500be01f4197833715b622cc5608be116a621a42ca819d10be30341f993bd0ed2306a03ed21b0a3e11fc03e833317ce2d345ee8ab50b2a142c0ce8be9277a07bc5f6407d97062c04655807d0b2a338203ec40d277a33c49e280bf1999017e02f8cf306662fba02fc32f066e3072022d3111d7a1f2c3d687e100be0cbc03e886316a230840228bde80fb0cbc1488413088a21a442f807d28522b1203ed365156616645f1405f8d6a01f402f8b0515362bac2ef841909cd01f64318cf7170232a427385bf0bce174c2dd8cc880bf017c2cc8b8480bf50ac35a85df0832139c59c4045918a1112001d041210a431486a855b007e19e4657846a800304f403e8f491532073c724813d00fa3d2454c81cf0002017c21f804501c6040c00182610d0a3c2446d821527fe0caa03ec00100be10fc02280ad027a1bec032845d00fa024404480e300061a14784808308fe1ba49d98843258602cc01681ab15424a044818e310dea03241978b01187233ca064c18517b63072041c05f00fa038c0018685008a00047848089015a04f437d848d00ca1174041802d0192073c05992811c62132c37a83ef17f903269908f510206054a058c2cd0dc64c82041c00100be01f4071800303ea4bbc032868524ea024421f813d0df6123429993ff047608f40818e311ea21bd42238f3c8007017c056806500064ed418b87bf10461b8c030830280fb000402f80450df6019447692710106010c04b83cf23de00449da807d067249da041c6fb000223b49388045027a38c437a807d0d0a1b541e783d1292620942d4847f0662300c2868c1c80fb017c37d8011276a30749958a268003011409e80930566000c7248a9900be011415993b501060f9493886fb01264f64246813d000601f404a8287060a129471885a904d6000407c80b08107011404982b300063924246813d008a017c04982b3000601f49da86fb01063d42058c2f320423a6c7f44083823a132c666833514cd01f67668e490da5017e02280ad027a1bec032805f0022000c00b802500fa3b3419083390da6) (q (ReplayFast.packedGroup 6 0x4ec418889170f6207f41a09457134509fe126824f2449099e008824d049e489400880ed288e099c13f8257123a14344e1427f849a092c9fe42678022511c05d89db067e245a12bc0bb002203b41338257122d099e05d801101da145c28789bc84af142c48a4255880e104c4a74207935e103c4c74131934e101c4cd40ed81da1ba410340bb80224ec4126824f062207f48ea4011802225cc05d8337130502ee0988977017600444b9824b049e0cd47a8890904361e74984897f04aa252405f85dd1fe60b6c7ec42558496093c0988f51017610b410d4131826202ec125824f149a10b410d8f48826325dc05d824b049e04c452681e126c625fc28289791aaa262410d86bd0bb6451c16d90e0826300444b98335065e24249a7895c817704c412782210176095416d815e84ab092c1278eb321850886125824f02d607c67e682df212105ae16d82f11fd902ee320864f01761b22098c01112e6101c20a897104fe262205dc01112e60944013864f017625244bb821b1d4e28342fa8d5512e225fc4bc84b30fba08ac2828c6312fa06843b48460817706dc5264011802224c405d895d026226141eb8599252225fa098c24b049a02ec110895c8177004449880bb12de0b340b5897112020ec412b826704aa02ec4b7801112620ec41488da7129210a44c4815d02d625c412683850e5a25ec09885e520960a340f842919b4e2524008893104960e14396903b026225ea133c3db04ad0956128824b049a093c853914b22420954877425780220a4449840bb878a094412683a1073e1ebc05d401184a2093412b801112dd095e46e83d904ce25240b589711bfe26243b28985046e2bbc4c187d5059a092c320864f049a1b1c35c878111d2217c42a8257211a0e348594257859a261411b83d915de260c3ea816b12e237fc4c487650d721e04474885f04ae099e128824b029a109c1c4425782d625c44a482db26c9095616382c506920d1c12b825504cd0b360b58971081e10344c4927f12910a464c2859924e225fa0f8c219103e07c20b5c251049e106c1fd81f902d60ff213fc251049e108c970426d88564a12135c3ff07f61abc2d1426987ae16aa12fc1bd0cda1f9c37d805302121c6497c4253837a14bc3f386ff0e1a1bec33392da848b4b7c41742398cf2197c147869281e703cc50a42278e4e17f2110c3e50571085e3f5844b06da049204fc87f013d083628281c283eb229ca0d41f3883a073a0f8c41125cd07be36b888083bb05541ec8388839f069c1fd41c78fd6112a0e2c74903e1070e2e1937a827b1724712849b1132225c09e88b11172138430f854d0f4216920dec45b08ba123a0d8c42126b506b621082d6826b107409a41a3818e3d420cfc39905050626118875e828f08dc1e78169028e0e8a0b5c7ad089d0526286886482871f9420f9477255d04f64478893112e22f43d184ee826b476c97f412587a21d241d181fb234104660d1814503cd03be0c48a2481b708b49f2408f846e1fbc1e7901c80fb2ff419b8be480d31e4c3c587c880774304149907e80230f3c96c400582323c5c1b24003a0f60a4c84f40018002000c01d87e70dfe199c351845d000a0044791837d0d9a1b7436d86a30fce12243cb8799049e258c4b286230bf214144b3403b80761c9c001403b800a00ec03488ed0002038c24340699e6600ee0018005000210e43f5807d011e3b2c608848700d21d1c01d890c811f000c10093a680fb1024001403b8d461a943e44003800a004403e80ef000600ec93884fe807700140088003012203bc03e8ac11846164460b803b07d20dac283403b80fa03bc0028011007501f6000807d0d821b0c13c407d80060014975809101b6023c03e806126be50349c9881281b7000c9c98005012200444b689670b3224aa03ec0032726001497581490d9e0244008808f00fa2afc22e809b0b2e302c29892db26be502203ec08f00064e4c00292eb02921b3c048801108ba036c04d807d0a624b6c9af940c81b71664047c003272600149758091002211d460f8ac3184e2ffc5e882250fa2176c0478c0508fe026a047c0dd0dae505a001c0ef000a0044001808b011e006c37f935f0fda04d424080db0b32062206dc3351569023e5608c2311da49c4911400381de00140088003011e0d1460e408f80ca0004002801101de025c0018c2312d211742c68593182e30340b588ed00363b2c3658317276e0c4c70a92fd040a039c0a183f508ad000e0328097287a0524077800500220004246807108ba0c0400d86ff26be1f2c3d787b30fc228bc1a6821b276a483c9db806907363974069820503fa082c949853b0cb2484470a81930bfa0ea40f2813d024a000c06d8bee800708a40478a0100060bc4186413d944a287c09e8a1c83130cd45f74135945250c422f813482e70414a1c414982e6010c0a4800500364d7c7ae8a2e82e7010c0a480ef000a004422e896900363b2c72493b6829300140808149012205cc7999393281250040bcc599281905ce00d935f27e21b2c000416fa4fa49ec365414980360c5a077c14901de0004376925682931bb476580ef000a00040a487e500360c5c18981fd076e0c8a0a4c0050dda000400d83130d522432014c029089d04f63b08a2281df001437680ef234d044e181882281df23b400d857680bf1b7c67140458612) (ReplayFast.packedGroup 6 0x80430c812f02fa0644238434594d60cb41a0c6690d91016e02c805b00a90cfe79084cd1ea50cf630b861511f639242a385751ead0cee05a832d865a134c2638f52865b3d9425d8f6e816b185430c9261016a386426a8f6e816b134c26f8e04804f184c30a802717522e3c2e48bb8804f184c30a80b5004e34420c6c8c30ce503ce7d7826f18de096c12e80f3040e0a420c3c015003a02bc04b818d030d0cae2aa8e9123150a06986942105010ca61c18584864b1cac09b41cf8e561c6c0b64137826e1c6c0d140bb803202ec19289250852073a192c31f002102ee00c80bb084e073a05dc77d043602ea173ca1114c20b9a18cc0b30d620b52186c22d259a078a181c3c926350ba6201821506122382172c22d0406078c06180c502c9046e14f865f0066016c07d8ed71b7d02a6927863b25e649843bb80a9009e3684065925f0be212a42b28c78810f006421d824f010e040c080835907120ffc3dd811a85c7493c80d42d78dea03ec03d880b11aa0b3634b862d0d290b1e0188dfc858b222414e41bd837a0f0209fc1bd027d01b60de806c82a706f40a942a3837a1222148c1bd276d060e0de818280a706f40294267837a32f20d2c1bd0349098e0de8d8c84af06f43a24157837a055a12ac1bd0f8d09460de8a68849f06f44854171837a05c2126c1bd077908ae0de8928844306f4a11414b837a052a106c1bd2481081e0de929a83e706f499c41c3837a4bda0d1c1bd25b506660de91cc82cf06f40b34165837a0592043c1bd010d00b60de802c82db06f432b4163a4864b1a0afc1bd087e341c92d93be827b06f4044860d021504c632f82a281e705b40cc40ed8dc212aa06ec1bd060a004497840d784520c3205bd33d1b6101ce3e8889a804f178c2e84021a586359a00cc01100e6008400c8131004e193c18e927f03e6268c6aa899d0966267c631820d13410086010824f002201cc161824b2122190432786c902bd01ce128824f02624b84103402180320944127813125c202dc9768021080e035c6aa80dc8043008400c8131016e4bb403989a3133a3554282899e81bb26644c98505132100860768020816f068c010801904a2093c09892e1004e193c97680dd1aaa358c05b84b318c6058c4c7822b13310376008824b0c82193c127899b0d920b0c9c440b7803204c4976802101e602dc128824f25c20044013864f1aaa358c2598c6302c626644c98991132e03743b0813d0bf626520b1c011080e26744d1899f03862682079c24b049e0a449c88ff081cb039442140d793362644288899880e7269c4ce85111345008606b826302c603cc4af81f313460084039893483e704c4976801882c7035c192801081af03cc06b84071221035e128824f02624b8448780d704c6263a06bc0d726ea006206bc019026249fc06b40f3826249fc00c40d7803204c4008830525da2584079802100e61a742cc88a880e71c9c098402180320944125814d03e5006612b8021004e00640b1402181ae00849c5813080430944127813125c20884010825512a10086110890504a2093c09892e1129e035c008824d250e25546ff83d7004225344938073128d095e098938b01ad08860988a4d04ae094412792e104ce263c12a8220804304c406b87e300420064989809684c70ca40084257a506035a039c26300e6095c1f68fa484af0044126824f04c601cc7d140d781ae0b7416d825684ff373c00840d784a2093c09892e101ae081e13f8251049e04c4970801101da0c7c48740d7849e092c06b840d212229340b540eda4fa04c206bc0d7002203b4190895881db004493d831d12a1035e09880270032031c103826712a2255c6ff80ed01ad099e2068220840f0c7400841cf80220c7418f89108263004409882c3039e093c10d8267227104c6103813104ff004418e898e84cf093c12581cf00220b0c1799090840f081c128824f07f6069c52642078442073e133813104a2093c20a8419040e073c4a84267802204c418e89ae84af0044125824d049e4244183907e83e70f741c44131834607cc098927b0022087e18d896883e704c40eec23b0721068e1908010826307741258251071203b479b815902624a1c22881f30c82009c327824f00321b1c06382e50832035c0d141dd87ae07720f9c1dd124a0f5c22889e5065a00420eecdc10021068e128824f0832103c4cc81f312ad058e063822081db369c076413184a2092c6ff81dd1e6d03b6128824b07b6087c1c4872d1f3d035e493859912b502ee1258027049e00640d14011802202ec06b944704ae03b4286827f1239035e133801101ae093412794472762489418889070f6224740fe9457066e244206bc0d701e2099c008824d049e4ec491283110f6207f4098895f089e092c32080270c9e093c00c8ab90852031c3638f508263004405d80d702622ab41ee83df126904c69d8824f049a0c440fe8bbc81af02ec1338011058a0d041f5844101da09fc4b4813101ae08a4125824d049e4ec418887bf0da21ee4102820b2632262c0b183a9075a0adc04a893e82c71f7421888b31c9e21b42df889d09e213bc23a84990b0616ec4e889d90e82058c23e42c580220d04128824d049e4ec491283110f72189c4cd40ed81da0934127922513850a46125824f05d20bec84c40bb81760044133896704fe276c126824f288e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc30b82951cfa153c3fc8817100613cc0838569164102d6012807716d202862cf8f6680eb03dc03a80a10276016c6d68755001e302405a81611ed602b40208da901b236f209dc20f0c26185c1008b2505cd036602d8dad004a01dc748856b1b4a0bfc6ea40a18a92009403b856d0ad236a46de81f300b636b401280770b3e372408b942f10e621f4425881d014204ea05ac05b001e02d460440a1804a01dc2cf8dc906f60dac6dc8db3081a1c1c1a8407581ee0554050854900e902860128077041e184c30b82010c2a0b9c0d4819080eb03dc0fa837f02aa06fc3dd8617041201d4599817d0e660dec1b58d7f1c5e0ffc2078cb480eb05540df805b004a01dc3dd86130412185430c824503e60a3470e8e6b0b3e1ccc1bd836b02fa20ec229810703822d2473383ff1cbe2c7459d8b4112864acc02c8815102e1f4465b8af507da19843f980d9100606843bf849f00ea0284479428d8f76184c104828d02fa163c399837b06d6362471783ff081e32ea122c0250ad201da0fac02500ee15a407b81f50b220dfc30981bf0b1a24e430a8b370c322c6449e873d00b6009403b87bb041207cc1468e1d1cd6167c399837b06d620ec08381c11686399c1ff8e5f2566016440a88170f9a2bc41f6865d0fe6036440181a10eb6127c03a80a111c507d60df86130c2e07d4597817d06fe1eec309861704121ccc1bd836b1af238bc1ff840f196507d601280770b3215a40df805b004a01dc1bf81f3048a167c1b58e7d0382397c0fa8814848b009403b87bb0f66185c10082090b3e1ccc1bd836b166a0ffc57682450816113c57d42459e0e3c3c717866516d106fe10782011df1055634c815507be0f840be805b001e06fc39680b51575055602d802500ee05542cf837f1cfa153c293415586fe149c0be828c81ef09146db805b1cc6055401980f7100e485414a8ef7022e153c09c4295804a167c03b40f7806603dc3b38edf054a003a122c2451c510a360078c09058e20d2122c02500ee016c731824503be3b9c012807705fa39547804245804a15b403b41a9829a17fa060c2950c2a18640c084f31552201c405921510fa1fe423586611ca638f470084b91c75016e02d800e80f30dcc769405b804a01dc2cf837d037e092434f824500f215a477681f31b7a3cac0bf87f9052e016c0d4407986fa092434f8245004a01dc03c80c11dd901e61be869f04920914146802500ee167c03c84ed1e5501e60df8299049205ec02d803100f20cee40392150ff10a361be82490d3e0914136c02504da01da122c1bf004a01dc2cf82450676197414c828c848b06fc01280770b3e152419d805b11ce0a64122433b807e36dc6e48ca713ce1fe2196c44d02d90b1e91980f6851b003c02d8161041e184c30b82010a4e06441638a1109c503de0198059051a01e203ac05900ea03dc73c426d818236f2122d269058d084e01280c100ed043e4fd89f90b1a27fa003c6130c2e043c1228007183d041e73e8575020d07ce0f9803f006a36a20f9ce35006236f20e0ce7d0d1e38720acc57502b2220ca0d41598aea48e20aac17d02fe36da087c6130c2e091460740b584c2150414c8dac815b00f45af402b87ae2bba012ca6b0049009e1a68282804b00940db802a804b0094013810f02b202b43098615016a348c69685cb1a21043e0138025029a02b430986170e4e477a05ac0b50bae170469340b59a2e17146874027804a02b401380b502aa2a7205ac0ad0c262e3c2c78672804b16fc1048201004a0794015c02b0e66009a015c0ad0c2618540158d2d1a46174c5c7402b80562e542e28b8c804b16fc3dd87b3016a0094729810f0f3e0e0c2e6410f816a009472980ad0c26185430c9295021e1ae42ae8d0a804b070405685bf004900ae2e385df1a4d009630b86150a7e1fec396802500560b6472486130c2e08240f991de838302d430a861924c207041098f650e66185430c9261015a184c08792950d72342c2858f52842702d40e08213015a184c30a86190b3a34946918d030a161ccc69386b91edd084e7be8733015a184c30a8619021e4a5435c8d0b0a163d9a0e0c0b5015a16fc10082090c2a009c0f3821303823df430a80ad03820e0c1798e7c8427009c30a861924c202b42df87bb0c263d5c2a98d0f1a22344c2e28d1704da0cdc66241c18b3a154c6874027815a185401381c10bb229ca0e0cb8d0b822e220c6c64b0c7a1b2205ac6cb0c2a16fc30b82010412199c3cc86c903ce190c32586a905b24fb42a392750b7e080410481e70c2a186493080ad016a063471c8f0b1e8e0704a26418d8b7e080410481e7042613ac0c64213815a184c30a86191a0634142e38b86831b38f42df82010412079c196821303190cb605686130c2a348c5c7859d03823c3a109c5751ecd02d678682dd1d8502b605a80ad0976130479280b5015a132425d800f14d60cb402a8e051e86013c246800f1b8e0a6402c82610f8a084c100810d062e3aac76283070a42210440482c704920aec765432d867602d405684c90976381497c85491812119c77e8f670b3a045c2ba881b247102d670680b4815b0cfc53583450c960cb47a984d51c060d1c2468f4125f2184c30b86cb067a1c94048809301590d1e5358dc51ea6003c30986170c32125423a92ef00aa0a642b7834704920aea1a3c20f0c26) (ReplayFast.packedGroup 6 0x6ce16e82ef00f239640d781b303be0afc15c8063038b1f9c94b81c5007a0a120efc14d088606cc228943305ba0bbc03c8759213d06ce17a82dd05de01e47e48db102c34a840664079803201e435481df02c206ca0f9c7e70ee21b0c12b80370db6098a0d9c1df00f21aa40d941e981260afa0d9c01b0cce06ca0efc079039b1aa433386c8838f31041908cf8832700640b0cdcb0cce095a0a5c0190f7201840d1835f061d021e354854280ff3b64486407985ee053428a93f328da01e40d785ad03264e3c79940798a2a029c16885a30c8651b40a682ef05ee4fcc18c8443010e052c07885ad00fe0adc7d080790026012c1429049071605ec0b0407985ee0bbc8698515088606a4070827500de01ac28190cf038e01e406741c7846a435c2758cd919020ed457b41a9803200b414281ab06ba09aa03fc0a705a20064021807f049e0594135414b8a2a029c751814a82cb0d64016414b83be145405382d10b46190c17b82ef1d16053400c82b71f42071c0a580ff02f641249a0804b039a09ac0b881a90169052e0f480c702ca069c95b8171029507a6009804b193a0a120e3c515014e0b442d1864305ee0bbc74581f903f607f4135805b209205ec07f822d240a004c0e341df8a2a029c16885a30c864a842249205277e07e400982b704d6071e1a98284810f4e3c04381c71b61021e28a8087057d06be51784511d95064e0a684430b5a047c79986fd1cfd05360d782ef05ba0bdc17a908f21664f547e5411f8b5a05340c98019087a08bc08f80c50186059c1cf81df021a020403641df86aa08aa08fc22f00321b3c0848dd702160e7c040808903c6037c08f802c832708bc2d68f33261a18e43218278829b08bc00c83b3029a0b940c941c1969a0c745a541bf835e0a6c15490c0835f429c16d82f305e244848b393d51ffd06a61ae82cf0059068635586eb09410666197831b186d065e5df842e832302b49f6418b84ba1b320b4c1fd26a9054621e8169004905060a0815101b9061e16481af26d247f20b9d1d90d2105c603580670049058603d83bf10ba201a0afc48d2316467c0af837f20d5057e1be90c30ab60e4a0aac72102a5053e3c686cc82770f1c0b84007800e0ba209cc007272d04be0038186822f001c0af4045800e0112083c00702e5036e00380da80d3001c034406d800e01b206ac00701a90416003832681ef001c08240d9800e1c42060c0071c2502d60038e9c815b001c56940a1800e370a03cc00727c901de003820c80eb001c9ff405b800e414a02ac007033100f600392b88073001c47e4037800e1f22012c0070429003e7f182b11f29001e02d803900b6001c00780251cc2376a012c54900b6009403b86130c2a203c293400f8142003c01b800700ea00f402a4037800e00dc32e800e806f053c02d8037000e009403b800f0a4e09240b082ad00f239d423288730fea02b402a84eb020e11e2056c007001e016c124807908ca21d43fb81610a4e32641bf8e628143016c6ed8deb00b6009405085731c310286012807700b6376c17e81df1be9002e31a86330946002c23d405b801e016c1498c0880b7001c01f8037004a01dc309861500b649e4007865d274a099423584b91c8615242fe814f0f2e3d9203cc037000e12e426786150c323a3c7008e7480b721d43fb8037000e003c0b0865d1b6900de02d80368083118c24740379e86003c02a80070cba010401b80751cf2092405a817f00020ad47794075989e001a02dc007007b118c1234037800e009403b854d0141001e0128077041e184c10086150426001c6fd8037007a064c2b6880e807b00dc0bb802500ee167c1098f2b00820df40c58e6b1c6a045c2a8803d03d2485402d4037842600dc1be8e6b004a01dc1bf8e35007a15442cf8f2b022e003c60481610cbe0a3c056922b284e20cc2c8836b114e506c769403784263bb40038dfb029e3c8401280770c26185c30a8619006e0b9c2b68e3502fe003c3ac8b1d1676126c8ef4037804a01dc30986150e5a089a003c0070e5a001c01b8213004a01dc2b68e35041e1f040078c0902c2098403a8eed074a1d640bf80ad15ce39ac1c6807880eb084c1be8e6b05f60dec7834037804a01dc2cf82131e56001c2b68e35022e00dc2a4820f040205dc0c9813906fa4854735805b906e003c23b8c08800f00e409782130082083c30986170402003c604805b05ce064c04a837d000e0a3c735405b8426003c0b08c090f661f043aa875d015a0df47354041818209b402d8041018201d406c828b0f56009403b859f1b921534a17887310fa229c40e884f0ff236cc1ba8da881b3030402d802500ee03dc6d282131b7a03a417f80d91b5103de060802500ee053c6e280f71d2236f207bc0c100b6009403b80e909b236a426180d99dea3752060c02500ee167c03a805b054200cc07b80d90a9215a412c80c081b301d41d4820f0402065c01280770c26185c3e0861501b1030679580c1067638d207bc0750752083c1008197004a01dc30986170f82185407b40c189e618dc24e405b80ea0ea402d802500ee083c309861704021f0430a81970182387407bc56d01b30b9c05885fc8183009403b859f00b636b403a818101b215447358031025e39f40e0811716d2030440a862f020e223206cc05b1b5a00c403a81810752083c1008197004a)) (q (ReplayFast.packedGroup 6 0x276051805d00f2027415d81c51d95027608382f505ba003402e8079013a2462051c05d020e003403c80a303be04be1f2801b26be029611186ca814710e417a82dd1f924f3405583d7025d01765178db1020e0bd416e800d00f2017415d8261005e02749ea8f99213203ec0f49093009e4be491080cb019a070484b80a5097642742fd81d9069a03dc4f080b4813b3f249e686a9003a02bc169814b0dfe1eb4752405d9b621bb45178287020e0b740068079012a023415980ff02be4f54910909f213241ec84b820d2126123497c9095019a032c4c0805d09d6027405188870fea13f43ff88cd154a0b3418f859914dd08366d886ed145e0a1c25c853d063e07020afca2f012a03fc03c82b31b621bb4143810705ea0b740068fdb1f923f547e38319279a3f4c055815f1f9e12347e884fd00ba13ac04e88870ffe2a9418f831d14a1057e33c8fd516ea197429e8691063e234c43d88a508ca165428e4107801a01e4860810727aa42440af90bb0dea083c1f2820d00363e749af80fb14760b0c52580cd26f21b2a0afcdb10dda28bc006810727aa42448608e6500f242ec1068f9d057603ec10990b5009e488406680cb038242e405184bb02be42fc7bf81d9072e03da109c00d217601e4860810727aa42445178db10dda07a4106c28700860acc910907f21720c1c0b990b5091a42dc162809c82e712e429e4107820e05cc03c81c5a6be0f6c00d4173820e00347e682df21221aa416993cd015e02ac0b941c1949e0c745184173945e1bb400682df21220c648608079217603e40af817305763dfc71f8c7682e70a1c159848d20fe42d433c811a82bf003485d90b9216e13f42758a51063a28ca08dc65d195e0992083c079123236c2019c83d0d220c7c76b400d801a0bcc177807900660f340b9810705763dfc0af93d51f72465c8cf811b2319057e16d82ef0bf244dc7d6811b2261041e0b98079001a00cc1f2801b08720bcc17780190086024c1598085037e0c649ea80a7240a057c168802d026a08c40d284fb0246041a0dfc04305b60bbc2fc913721ca488433c9133037e1aea0b9c00d00f200cc1e682f105de05ac8099017063240440b982bb1f2a3dfc08d900e82e70acc7f1867903821aea019c00d08720bcc1778079038a083410780f1086a072411d927b24fa03dc01280e104264f545b88fb9232e467c9fa91030066197c33c80591dae05ca109c2f305b60bbc3659138841f3b2c9ba80cc841b0bcc177800103be040c93d8101089e1ec4280820d06324f5408f9191232e463425684eb23b2300a106c2f305b60bbc89c85f9226e44c48ee86f5053e44cc100c4eb1805077e0218ecb26e64dd411b924a838b10e417882f305de00640b590192026405c9e6801d015605840978ecb1f2a4dcc9af811b03f6006c36e86db201e094c24541618476042a006c2f305b60bbc03c8161038a077c15d820101e2072400691391f72465c8cf80a702360b448c6826b04130e547bf400d85760a1c16d82ef00f24f542fc91371f5a197c019811b22623dfc1c58395223a090c2a589a9106618cc0068b6c840307140b081df05760b6c17780791b621bec9ea85f9226e3eb408d913103eb0f1c7bf41e988c6125a0efc2db05de28bc79980f10dda1bec9ea85f9226e3eb414f865f0066046c8988c5d21ca016433c8dba838b058416d82ef00f2010c0e2828701260acc6d886ed0df64f5491085f9226e4394899865f0cf21a440dfc8cd11a61fd443d809d226212340df912e838b0b6c1778a2f1e66000437d8e0727aa47742fc9137226244cc14f81c482c30bc417982ef00f205ac80c9013202e4f34354801d015e0b4c0b081091f2a28bc6d8811b0576052c80786ff1efe1eb463b416185de0bc40b583192022197c14f86f502c228bc1598fe30cf21a440e0c8cd11a61fd443d809d201e123480681bf897237920c9c0431d55047e0218063035101fe3ac901680f301fc03c82be80ff01e408f807f0b5a064a03cc11f063201e40e090b900fe16b40df80931e6600042b090b721760716275814c838301fc2d6811f00f206fc0b082bf00f206fc08f807f0b5a05840c9cf3302124f5437d416185e20bcc18c80931e6600042b0814d02c24f548c8918d09d6465a0b0d011201e13ac809414d96522f9a03fc1af057e06bc042808d0326047c15c81a91d1201fc08f8193035e023404282b903523a243548079218205340b08db0832706bc15f81af010a023417882f3023e01e415c81a92032064c03fc6a908a201fa0d4c5a3014e190c0d482d0832736c408f82f105e601e40a6901720321aa40b0c1930381027e85b8e07013e477485c411f823e07a40b08079023e053486082bf057202140e2875908a2112c3f58162838b36c403c81611cca071408f409f897219746df84eb013e23320b0c07902d6047c15f809302c2047c15f80931b620b6c03c82b900c644dc75c81c5829a07140e0c759149106ce25c84d8823f06cc03c90c1035e16b4799811f0fce3c8c37f41b385b601e489b82f3227206bc2d68f330032047c3f38ea90dfe1b6c36c82630d99047e0d785ad029a1d64a00407980f207a40d9407980f206cc2d68f330fce0064754813680f30b741778079213e06cc2d68f3305de0b7417b80792142053422182a9023e070473f879717ca4c2484e85dd2811) (q (ReplayFast.packedGroup 6 0x39fc209841516ad03060258041021200047e88fd51f9a00249eb80e3021608d41178dd702c204bc19782a91f960fa41ca83ff0caa041c5b240778012019436f86ff0f5a010475e92eb0dda04240498001009600d4071810b046a375c0b080f11d1204bc35482f52176044485b86770cba134408d8265055221d485388a107d2146c1ca814d07fe1952032c00900820424049800127ae0204044804b006a038c085822f1bae058409780651f9a3f547e886f51d2a01dc209832f16a501de7e6801919ae2e0c275840d1fa632ac0598165255d0196004804b006a3a2409786a905ea044402580410212024c00082f5216e19dc85d86f50012038c0b084d10756046a020c04b025e00240208e890d5203e424b4041809601dc17a8e89025e1aa400480f91f9e0104025807705ea04bc744800900020a1c7ed8fd50dea0c142468fcf00ca4ed47e38173023a3f4a032c001011a0a1c0328fdb1faa1bd4354830500320c24185868505663f2c3ac8443059a2354424834302d64ecc0c3802d0356030471f941e82d73f6c7e587590d0a3f5406086ff26be1fb475e93df19e9030621f866702a603043634077809601dc83f803b00123f34744812f0d52430433c90bb0dea046c0884077809604bc0048fcd1d121aa403b81111f3a430485d81138cba03d415586f509a2099446788750fee228416685990a3901de0258e89025e1aa40048077022342d407cc669014b1b2402f86cc80ef012c860812f00123f3485d865d060a1bd407c84d104ca21f443a88490fee228428d80771b560b341a190b70eaa1104000826f056602544c390a680ef13a41438001023a053202bc25507fd012e17982ef05b6029489c82f12032029c0048305233e0a7c02593b5220601dc071831700c2006c356875500ae47dc466823880af1efc00c8521154a0a747dc8057231a010c089802c80f300cc19c86be80ef0bcc17780a500120c14025910305de0bcc8cf865f053e0b6c89c82f12032465c37a883d03263ee2025c07905e60bbc16d80a52272002418482f12032029c03b804b2316013c074d41d0219012e03b8309233e0a7c0539197021a08bc08884b9099a033c8c8919d00961ac4a1f906b01d24662088c463159101de1858309233e197c14f80a7087e0064021806304ce040c088807700ea41ac8cc80cf036e06940f3832b0e7103a62aa825880f30bcc17780a505e2406416d913900f2462c0048309233e0a7c21f80cd00b603a4835405b814e016c0ea806b00ed036e18480a70a5a1aa421f80190086018c01681ab07fe0d8c091816d008a09cc08180c701b6025a052c00902d6017c04380a482d70734052415f814e14b418580e3087e00640218103027a06ac0228167024649449578c1081831e3c060410188923b640fe8486814b0bbc0b580092586477416d80a50dbe4c7c683811f225e0b6c17781010bf1047e02780ca820344dc14f81b32265029600480a5010603769fb9320814b0bbc0b580a511da0bbc16d816b0012006408082bb04e607a4897804f0cd2063472480dd027d040617782db226e17e437a88ed053e05ac00492c323ba44cc0df8095056609bc89081a10e5a06cc97c912e813b31ac2cc8ad680f3013c755405990265002006d0c305c2064c84840098202003402c8e8900f21bec04e81c900120b7417b90a11f42438c86b831928da168c05382d105560394321826b023e0aec79992830add047e7458395016a0a1411794188013040404e81c9001a016476686fb1d1201e48608f9d218642ec00482ab05c2424418c80a705a242e413584bd04120aec5fe409d801a016476686fb00f236c476582bb07ca0f3400d8f7f00120b7417b90a11f42435c867831901f6434c27d8b608013016400690c11f3a430c85d90b701f60b845bd909100120272080c101001a016474486fb1d9a057c04981030002113c3d88fa902de0b7417b90a121ae433c18c811f21a612b4100416f8002003402c8ecd0df63a2486190bb05c2424418c811f029a00ec601415f801a0164744804302be0b7417b8eab2141057e00680591d12430c1708eab2121040602c80a38df601760e98db080b301740b7810100f2057c0cc80a327aa003402c82dd213e04047cc82ab0bf21bd402e81c9003206f4140907b0066424c334825f04f21a94360840117a6103c20a8bdc837b18e43218645037a09e20ccc0a327aa17e4006805905ba427c37a805d0202072436592a503d2424c33492f90d9251ac89686a701ca109418e840718610166080807900b2057e15d809f83ea125202cc15f001a43040808f9d0556028c9ea90910bf2017400c809f216a19a412f801b04f21bfc32186a70fda0a042b0940920fe016418385051789027e15593d5212203c45dd809f18ba41fa0afc0a327aa17e400690c10dea040402e86cb08aa07a485a866925f21b24a35912d0d4e0394212831d18aa1414635410181464f5402e8093020200042fc816f27aa0034799925923ba01640a682dd212a13ac84b414da17213ac85b40a380ba028c084412f83e20b7417a8fc8814705bc0498001001a3ccc703805901460b7417a8fc91faa3f4418c810789d63f4a051c00d21763f3485b82df09d6424404ec319217101660cc814c806b430417a8fda8067016433c82ab006a1974019405d80ba01e404e812f041d) (ReplayFast.packedGroup 6 0xc240318187016602bc9d98a3716ca14340aa80c900b616f45a786012051018e08182508083018c020413586e60ca41d1834a825f0a1c80b90132032003c378803f01f6290c1d783ad05ad03de07b82f705ea402a074c2dd05ea110c7fa8ff10dea03a2072c0e505ba0bd47f5410388ae03060d580c081f300b4004804d01f2498c31c863b00c2033409788ed25420da4081412f819a01849ba80cb1a0e28ba081cecb11da0f1409a8283128a0f8a07cc0f902060024157802d025e04ee9508098825f00b406640f98012013401680f8825704ac19b9216825727c419c8b008247068419c898682330c7c6144103801200b408180cd04d236c402680cb003a19ac00c8137037a09e414280ed0231047e1dd8d8282330ac408c84948237449c89284bb2251046627c92ee822f070419a831f1869040e02680f9803201940eb407d97ae01f207bcfff05f2459a078c00f02f63f02072cfff05be448206ecfad02f64152054c75302ea03dc110404b9efe124a01ac1a1066e03c2016c04b001200d4049802d021100d6944948518ba18e49998490805b0024026804b005a0984017801901260abc21a81c90b5a00d437d9407032213b40d482890e5a30b472b8ebf08de03e48ec827718e603746d093d30151037602680e501ba03dc11e93c70776109206ec25d027605b43db87bf0d6500d6130802f012610d40e48019009600240c8940725f20abc14480dd037a1bfc3d7803481bb1ccc365404b8012012c071802d0012042446b8161008e0ac400092ab27ae1bec1758e6e8097012c08b804d01c6098401780192512521431d80611a0e4c844a2811925d2040c133816701b9046600c81c9092201bc8f7822106a608ca08bc04d0032024c0328eb50375012e02680e3055e521431c863b00c23c246839321128a012c0fc81c9035604f2025c0e304c200bc012810300950446157810b878a09f2074c0e9170503c60e3832101e1041e130802f004a059c05a406580c2036a016c009005a1bec032810725d20ee402e4107805a1bec17b82dd0012072424b9289055e16b40838e5722923afc37a844301d22e0c11784ed27a24f9c21241078012042402681c9086a0194130802f014e06a405680ce81f31bec23781a1066e0c849398c4101e30ed461440e98832103467d92a51955019601686fb05ea0bdc00480e300ca40b446b816102120ac400093d705d501960718261005e002400c804d00ca0ac49748103290a18ec0308d0704ce4c840b3894501bb06ac01240658012006475a84970ce2019499080db80361c6c10340c185960112032c009009a419a022c01904ba0cb2016c261005e002400c866b290a024c084843503920134032802d064a006c37f87af037a0114061822f027602d2022c261005e4fb401ac373191500b6004866b290a024c084806527aa0abc2d681c9086a0984017802d25f21b2c896872d185a4a942378035018608bc05685fb0232094201aca370b322dda016c0090cd6501ca42400b803e099a004c045001600d4004802d0107013c36f8d07009501d607c832f0662010202dc05b082a104c5d64063882a0612025c0cb1d6a033a022c00b006a012c004804501c600b402780630106430c17080752121020e01a804f0012038c005804b05ba0bdc8508075814e03a2031c0830681016e672841916f9015e5338337149d011601a8009003200b402780cb1a0e018400d82070e3211ca020ca070832297a01fc6f501f6296a016c497001700d40048043001600b491292eb1d5500ee97580431d564892016c0c1263e040c37d86df1a0e010c133843f0a5a01140d5812327c20ffa005c0350086002400c800b1dde00fc01a800900163bbc751400b80160bdc01a80430096002421f801900c600ec0718103012600049eb8041014e057c01690d7219e01d402d90d309d63b34601832f0046335a020c0090076002c17b82dd00964284990808300c2029201dc03500863aac00582f705ba00d4021804b00120064850804104e6075c006c06100361a8c1519470801700ec37d8035009600ec86182e12122029c02180090032002c006803f81c6040c040936b062e00b40d587b900ad0036025803500760032005c04b218200d40218019009600ec86182e12122029c031802d00120c2485d86f3087e196c01f80f10206024c03a8001217a4f5c85b84590cee016c85c814d0d3612f44e0851b113e1fd443f800b1061016e05386b10caa0b8c25b403f806a010c00c804b0076430c1709091014e018c016800906160c2485d86f3087e4efc02d903d007e025413782b3214e4a840d0872d0712294c095854f217900fe02188ed012e08c408b403b809600d400490c1008610fc00c803b007e1b7c68386ff04ce1eb4060931f0206024c06d80450c72059c92840c18dbe01de6838ea2807742ec37a8305276a00ec83f8eef23ba42e40b990b50cd2047c032c083014900fe01f80830126057c06e403fa176010c02082b3007e112c22492a10f6207f490291fc807f010c02082b3214e09bc04a8287244242e437a801903421d5439682cd25f2234c85a887b0cba12e4234803f032640f479191fd02ae23e2020c06311da025c55b92fd079e30441414035809600d4020800901c6042c117810902c2024c03286df00be1bfc9758ebd0f5a01dc7e680c101f3)))) (q (q (ReplayFast.packedGroup 6 0x36c437d8075001a0264950800f057a024c08b800904b6488404a8db10076006412e8287026e292407e848f25f215241b98e910ac600fc016914b22c605648af403b801e026415e8095012601fc004825b001a4a8416e82f7007601d407f8eab20ba05fc75f40758012096c0078099057a024c7ae403b85ba002412d800d0032003c04c82bd010a069404a809304ba4a84910803b1b624f5403a811706e63a4401f811a80eb00240078099057a096c0068019010a069401d800d01324a8400782bd012636c4004801904ba0a1c09b8a4901fa123a01dc25b003200ec777806500ea099a034c22b021900c69e6803080b7006418b829103fa500a018c069017e00c403c82df226e00cc8974057801e015c051805b00f20be48cf80332315003600680c903ba08fc9418287001e0f5c63e88cb057a114422487af0f5a1ec43f5808503f207ec0fe83a5062e058c07e8687014a039420080dd063e0ce404e40a580120b0418c80a50a0603dc074804501ba0c7c19c8c7116ce3154618814918d5037606e832113d60ed45164045859e0112074c251283e0b4206eca0f14962a2c54980731475028e7dc82f91f2901e680b8033201901a616e82f51fbe3fd47c880331fdd015e17b82f51f2e40cc7f49021006701e41908032801b003c0068099057a028c00686fb001a003c04c82bd012601a407b801901e60254091872d193e4ed40048057023a13b4265405780ae0cd419c8ccc80b73f8c17c9102801b002412e800f0032003404c82bd01260254064805b244a03941b9803f81fe04dc00d8a490dfe0eec1da87af074200fa02dc00d00120974354805b031503260078099057a024c06640c1959e31fa05fd0e505be3f8a05bcaa706990036004825b001e006404c82bd00ba003418b8291040a01d618980a506460d64553400d8dce0032034ceef277d00c67d682df1f2900b687e90fb097643fa007c02d001e00c40348ecb26ea28ba034c0690062003c016809925421bec4764069801200c400780f9005a19ac95580170026005402881eb00ea4a8447692cf00d2017c22b87b7004e069ca374075a556004c335806300d201d4476406984c200bc36f92cf00d230aa018c00f005a00241578031016e04ea05cc7ad07fd02de05b80310df502de004825b04e203e4157803101ee003c95082b1005a098400c807f030608b409580b701e20be4835817b1f7102de17b82f51f8a05ec7cb407f870e002201fc119130d00c60078009055e4a84016807f1b6200fc0188116807f003c00482af254200b403f8db1056203e416e82f5070e00fc0728fbf1f2205ec18680fe807f19ac01f407f801e03e4139807f00be03e4007800904e6006433580171c3604fa059cc8d076a2c1203fc019001219ac00b818d027d005e00c820503fa055c0f1400f81f200b4004800f002e3b2c0d78a2f00fe327c0ad8111003a173a03fd2ab0026042a00bc00f01f200b4004801700fe114436f937302b607f433592ab23fa0054354836908ae050c366407fa506002450180991db22adc224844b26a64b2c0fe87b10fd610648fe9493014a03dc03f841900124a2417c80b91f72462c8cf82a70226289c3e78a24814b19ac8d74075a556004c00a836907b60f1400d828318221f940a1844f08ae048200bc00f005a23b437d8099001e00b44768009251203e400c866b25560c04009801700a2017c03a802704f6029416f807b0d9a192c354815301ca037489b8169055227a2052d0171ffe3e548068fc10cba05ec5b4901506e613e43868ff9255a04542a48e4081330df4004407b866a0cc405c8b4c80c71a0c0cf40418fc21be4030801b0e2e068a007c009055e03e4016800f0082327c04c8449119607e40fd87af0f5a04d2020c009055e018c007802d1b62045c020803181f20024157825d007e039400c813704f21a9c360803105be44d425f9132807f4f3435482d3003a02bc366814b007d01066d8800904ba0104360805b8e4e09e201fc6c1279a0b4c00e80af01423b943418284801f002415882af01f200b4130827304e2016c64f80f7061201ec32a803f08a22adc46587eb014a002400782f91f72465c8c880f523b212fc533400fa02e4064007901120261bc407d84bd14cd029617b82f520663e5c3ac818125a900fe02d86fb01f2016c00482af01ee09bc158802d04c200fa03dc1870182094201fc009007e04bc17c8fb9232e03d48ec8a67017e283a01fc2f705ea110c8198f97007e40b202dc009055e016c031c4511db21b2a02dc05b04e209bc13983050012096c12e82b1055e03e401682610032029432586a90d4604fc07281fd01ce093403d8123130e1bfc03182df01ea3eb203dc72d09da125a02dc0f9005a09cc004825d055e0064052864b0d5204fc072820501d2017c02d40318032002412e8137055e1144016801b0dfe1ebc14380f904c2003c80980fb070e0dcc7e08ff902f600c408a80ff00f602dc61693431002201c39b806310964854381831d06a204cc0398a5e8083010419a831f188610645ad40638032097409b86fb0dda0a1c80b800f202603ec4c38177185a0b5c03d8801100a0dcc064884b108e3fe480a82ed075e0d0a02dc0190012097409b801b0dfe0abc22882b105ba0bd4221804100b63e4407d8ff080b709c413987ed0f5a006437d82af08a2) (ReplayFast.packedGroup 6 0x9403c8f508083009c0ad40258012008421380170012006c8fe80e7002a0084011831323de01cc0634023887e038c75b823b03da004e18a8105002607440604021802e0054004802311da48949678067050618e432180210fce017c0a792308043005c00a802311da4894967806705061a0c322863900120fa41d98025008200841c192a28043005447686df1aca005c961926315d20082020c017244a0c14008843f0012010401dc78d00a9009600a83b307d2005c01188ed244a4b3c03382830d06081436f800901420094951802706da48c43d68402804b008c00484210199008e00b8015060a004421f800901c64c8475b83150f720184009806b040e008c0cb80ad03a239c2011c023034e0302011c35b0805005e0128071002e237411b801b00460f3c0a3901d0f5e4cdc1848151015e049c0458266804701c4012801711ba006c00a8009011600ec213802280774ba4068841b043a0c5a011c071002e024401288dd0036149400a803b02b6524c71883d9007d005e00a8071004a00ec004807700f6006c00580230036056ca4980970086011c71883c5002d01de0048077084e0092005c01d001501de0048015004a01c403b92e9008e008c20d89a5012d01de03e8025007601dc022ce3107b6278c154804480ef01dc03e803b1c62009400a80090036056ca49837b002f4a444f182a9002d01f603b80cc80f70dc4092407986ee4a4403c833106663de4987407980120ddc9488017292501c6012807b03da00ec00a80792512125a00bc0710b32005a03cc6fb1c623e3c54c82ab00f101ee0128077019a109c00440798dea03ec51340778046009203ac14106ee05a2012c02500761bea039c04f0925009600a802511da038c7b08072804b029c0398025002a23b407181b100110096053801511da01cc0628305002208bc21f80e300120744012816724a2190c0d64073802a00ec0398077002a01d4039c0a700e501de000807d11da038c46b93d705d6047454c9289099501d608488ec80e7033c0278043092d01c64f483391581017e36f8305002210fc3f38257006d00ee01d87990011016e36f80150012101437f93b30fce1fb4010832f0662016a010c009080a0084077805f17ca286c5ee807517cd017e19a8417025100ee01d8073002a0004247403b80e6125a015c03d050500865fa83351455005e51283391839005600b807b259e07f401580170df6008404a801700be005c03d922504de09cc010803b00fe4b3c07381fd040a034c98f92c30dbe0c140088009085e055c75e86d5001210bc03886b5080a359404680cb03ca4a8c2df8987066a01e400a822900ee1f4495f80d70eca02f46514021802e017c010403387020de415f4021802e01ec9678205060a0044004807f085e055c4c6820b244a019c073803304a204b413981fd0dbe359424b8495010600840f285330109016e52f8a59148e1d9402d40858a7617f203fc0170df6005c36f807b00fe4b3c0738205011a099c1ac93e1080501fe00b807b244a09cc9678205060a00440048085057e0e3c03f83670805021600b807b244a09cc9678205060a0044004866b03ee01fe352877502d901ee00b805f00f5002e009800a80f7021c37d801680f302cc67e40778a261434661407584524e6200acc87002a33d2039c6691855016e02d822513e1016e5288a59149e286452f403b860a00441588065062500d699087b11da100c61fb81d1085d005e00b8383001100663a8874d02d9005e01d8031002e0a1c00c8035008b1d544f18e31088200241c2802902fe0f0c42e883711a204c476682cc806b00ec00b801913c638c415f809500121d6402281b8803300ec15f808d006200d400c81890512149202bc825067201464a0810e80770f5c018c0310076005c4f18033006a002404a812b008b05fc1c2802880630f7c018403b806a00cc018803b00863c8c0eb403b806a00cc02182b31eb900c601a80171de200ec7188031007f1d644f1403b803600cc03b8035812600ce15f803186f60022014c8c91f7a0be482440198036075a00bc0090f321b2a00ac3b515fd003e0ff82110219003601a846e8013005c01d8009001a4a2400c800f193e015c02380d10c76018416982d502b602bc76585ad04760da405c844e801f005c01d8009001a4a2400792ab0602005401840199e6628bca42866b0df5005e004800f001a00ec01f843f2512005c00c8057008e03440308317040a07f422483d902710066080836907b6006c18b83130052081405c8322802f0024007800d007600fc4769225241e1b7c10280ab002e011c180826701a248c431d87ad283e1c4a00bc00f001a002401d803f11da489490780ab040a10fc18292890032015c33592ab002e115c3548051089a05b405b836906a605a436681f3076600cc17a807b22ca43bc7d886bf22b900ce7c98fe1201200cc800403f8032038c18b8061040e034400a804726b631fc226403b801a002402684d6805b2f845e78b53183a01cc612400d805a002412d825d001a0264950800f057a024c01f8db10df6003404c92a1001e0af4049800904ba096c016803f1b62025407f8019010a069414381370036292437f80fd0f5e1fb4343803b023e039201fc01901b6006402d8145052100ee9e68045064500b600680992542003c15e809300ea)) (q (ReplayFast.packedGroup 6 0x440038005004e3d240098471278e02a441640038016006c0008fa900120ddc003842708360f1400a827d014e000a00cc00b000e017476887af2522024c008800d00020224040800908360884168827d000a005e944848e800b001c0138005005900560048377000e106c1e282d104fa000e0138f490092005425682f305c2000a00ac017184630945f08bcf17b22d4c60187cd086606743b2815d0e7e08640f7400d80121e6400686cb001f1f9c011400d80360024006800b01261e54214800e80230044190821e801f001c37f8f32801b003400783f10d95003e003800b01265004048940d00363ccc6b28812801b006c006935f0d95003600d800b012602240408091000e0024799827f07d238fc37f83670f5e00341d381bd2665003621e820304161b3c03693d50061002e00586fb002a001c004800f001a10a45174015800e003c0068a2f004a002a006c00b001a00242148024801b001c004801504c200bc005802b0fc21e3401e800f01761b04014866b06ee073c00d803700320a1400f801d038603643ce842d084600cc91f8d6516e616d40da800d032a090201ac59901fd00c6201842e805700a412d866b00120ddc00a898d001e02ec0058007026e006c37f87af031612540378f7f0442487407692ee8053003c00382bf07be292400d83dd01fe002c6b28599004350ec19a93ee801f002c37d810900120084216822f0016001c06180c503a20d3410d800f06da0ddc95582bd04c2041c017820b01c2322c3d78022801f0024010842d0016003c011c0230dfd003e0108009085a08bc00381d1069a00a400784350322002c0f093092736502499d81db0fce072ca0085e102f100a600a82bf04c20f1c01780b4804b1fbc9af80239d522182010c00b0df60424005802104764e9c26240218016009400393d50042002c004842f1c7e0724201836706de0d6c13f800b000e10d497180231d52014a011d40d0fce1fb402c40218012002c0118021004b1f845df86fe80470424004800700164fb437d8423002a26349ea834d050a0f1c15f804d03163bec3528402804310bc6f683f080170084011800b000e002421483c50d964a440128ecb0baa263410b8147243a015a012c3c50012106c21c823b0a463b4406a87af254e3d42010c00b000e009476583d7057a3dfc94885d5092613b43968c2d00410096005800908521b2c20d80230872001c11d852301aa0e0c7a840218042058a011c009004a008a013cf491d9a1bcc37a819a804b002c11d8009084e125c0278a4d05b201a2011cf550015008601085a9063e0272010c33906423dda00bd3711581004e0b8827c801b00f405a400b800e36c408480071e66005c0098021057a002c004898d243a013421680cf177e2fe4a2d400b8012004c21693ed000e3ccc00b825d0066008415e800b050a190c34186c90162008c2768c2d08de00347d582e11f69008e0038f330042012c15e402180120ddc00b4013802e001c6d88f33001226341bb82bd004208bc9e88013243a516a009c00700123ccc00b837700260af2010c009085e001c799898d0016005c0268acf08061de41bb82bd04ba092c3ba816d0d0a125200bc0071e660aec04f82be80273dfc24a400b800e36c4084800b000e0024053842305a1002e0038f33001636c40048109014e0b44009804d1ed9004e1e382be8017004c004838300163e3c0038f33057e002401983dd005205f42374013800e3ccc0048013002b291415d4013800e168c321800900623abc6d8828500d60642005c0071e66002435493cd26c20b4c00e83f916f21b2c31c866b00c21e5415d82bf006e0e641424007802a004c00080170012008436f8d65244a4c7c967800b03fa082c0118025000e2bbc0318583069a4af48d0808f01360cc402840258fc2009c3c6803880471bec01040078046005c01092cf03fa001c0a08302800f005c0109225004609ec00a931f0dbe4b3c10581fd040a001a011c0150026005c0109225069a4af2010c0210076005c0108023002e004c010802500120c4c365802b25d24b2c1b68146805747f407380251d463d42012d3211d6e08ec01a801b0dce468436a4023804a006a009c0170026008c01592cf03fa0f14577402b804600ac01dc429001100ae0118013096a1b2c00b801b23fa082c0fe93210026008c0048427078a40743d783a306da2482011c0210df6005c01092cf00260024013802303fa050490340278dbe0c14008843f0d821f84361878d003200da011c01700424b3c10581fd040a004c912827b0dbe4c7c00a8007887e1bfc3d6805b06a6001a010c017002a0c1400888ed00ca4c82009c017002a0024010802711ba006c18991fd00ce004c3f7815b00560102009c009002a008400b802711ba006c8fe807501ce082c11b80130076008c7a8403b8012010c3f2802b8f1a00aa013c009002a008400b801311da4b3c9128067050618e403a86830c8a10fc0238f510076005400480170042004c4769225259e019c01340478042005c00a8009002623b496780e7041607f4011c80d06f6063a009c43f01c63adc11a80132689008600b8021004a008a015c43f062647f4033802a8087304424180ea804b0c1400893a703fa0c448fe867f0dc6073a011c009002a005c010802300360c4c8fe806708520a0c02094931822) (q (ReplayFast.packedGroup 3 0xe0c022400d80160014003805d0312003a002c0030002001c00d80051d96056c51740058016025400d80030002001c006815b00090036003800d0002058c00480110706000c01f8e308023002c004800700ba109c007c00101990036005800707ae0172001c0090f321b2c0078002800b03fc6b289750041000e00080070d96006c9af8a491aca00840058a2f012a00d2000c00b000e002400686fb00ba10a4005800700ba08ec9d3800b000e0174049800302c2037c000800d0012106c16880171ea1000e005800700ba024c0488081011200340019291047610e4004801b00023ea4213841b0032029c00b80091df6) (ReplayFast.packedGroup 1 0x70002000c00286fb1d950016002800101760c940068007000a002c02e80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35540 : (runProg 6 (evenMask 217) (s35540,get4 s35540 0) p35540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z6972,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4750,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1497,Z5288,Z1497,Z1497⟩,⟨Z2397,Z6070,Z2397,Z2397⟩⟩,⟨⟨(R u100 Z174 100),Z3644,Z7178,(R u100 Z174 100)⟩,⟨Z966,Z4891,Z966,Z966⟩,⟨(R u100 Z1797 100),Z5600,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),Z6219,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z380,Z3915,(R Z7350 u116 116),Z380⟩,⟨(R u22 Z1096 22),Z5009,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2028 u104 104),(R Z5790 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6488,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u44 Z585 44),Z4356,(R Z7685 u116 116),(R u44 Z585 44)⟩,⟨(R u90 Z1331 90),Z5144,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2238 u108 108),Z5864,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3199 u58 58),(R Z6691 u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,Z6999,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4777,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u90 Z1532 90),Z5309,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2496,Z6110,Z2496,Z2496⟩⟩,⟨⟨Z218,Z3690,Z7200,Z218⟩,⟨Z984,Z4914,Z984,Z984⟩,⟨Z1892,Z5651,Z1892,Z1892⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4040,Z7423,(R u65 Z441 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5036,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2089,(R Z5806 u102 102),Z2089,Z2089⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6540,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4534,(R Z7741 u104 104),(R u15 Z634 15)⟩,⟨Z1389,Z5170,Z1389,Z1389⟩,⟨Z2304,Z5954,Z2304,Z2304⟩,⟨(R u63 Z3232 63),Z6762,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R Z7046 u104 104),(R u1 Z45 1)⟩,⟨Z810,Z4834,Z810,Z810⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6148,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z269,Z3763,(R Z7245 u116 116),Z269⟩,⟨Z1023,Z4934,Z1023,Z1023⟩,⟨Z1929,Z5707,Z1929,Z1929⟩,⟨Z2781,Z6318,Z2781,Z2781⟩⟩,⟨⟨(R u90 Z488 90),Z4112,Z7466,(R u90 Z488 90)⟩,⟨(R u24 Z1202 24),Z5052,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4637,(R Z7828 u104 104),Z690⟩,⟨(R Z1416 u26 26),Z5190,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2349,Z5996,Z2349,Z2349⟩,⟨(R u127 Z3258 127),Z6890,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7108,(R u65 Z116 65)⟩,⟨Z917,(R Z4868 u102 102),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6186,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,Z7288,(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4986,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z1946,Z5735,Z1946,Z1946⟩,⟨(R u127 Z2846 127),(R Z6440 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4212,(R Z7636 u104 104),(R u15 Z524 15)⟩,⟨Z1277,Z5095,Z1277,Z1277⟩,⟨Z2169,Z5844,Z2169,Z2169⟩,⟨(R u63 Z3126 63),(R Z6620 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z717,Z4722,Z717,Z717⟩,⟨(R u90 Z1436 90),Z5255,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2365,Z6036,Z2365,Z2365⟩,⟨(R u127 Z3292 127),Z6920,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z6979 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4760,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1503,Z5293,Z1503,Z1503⟩,⟨Z2401,Z6087,Z2401,Z2401⟩⟩,⟨⟨(R u100 Z180 100),Z3661,Z7184,(R u100 Z180 100)⟩,⟨(R u24 Z971 24),Z4895,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1808,Z5605,Z1808,Z1808⟩,⟨Z2658,(R Z6224 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3990,(R Z7370 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1167,(R Z5022 u102 102),Z1167,Z1167⟩,⟨Z2034,(R Z5794 u102 102),Z2034,Z2034⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6498,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z602,Z4366,(R Z7694 u116 116),Z602⟩,⟨(R u90 Z1335 90),(R Z5158 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2245 44),Z5871,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3208 122),(R Z6702 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7018 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4782,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u90 Z1539 90),Z5432,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2504 u104 104),Z6124,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7228,(R u65 Z227 65)⟩,⟨(R u24 Z988 24),Z4918,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1912,Z5659,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6272,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4053,Z7430,(R u65 Z450 65)⟩,⟨(R u24 Z1190 24),Z5040,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2107,(R Z5811 u102 102),Z2107,Z2107⟩,⟨(R u122 Z3005 122),Z6547,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R (R Z7751 u104 104) u116 116),(R u79 Z648 79)⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨Z2319,Z5960,Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6777,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,Z7051,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4845,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1653 u88 88),(R Z5476 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6158 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3773,Z7253,(R Z295 u102 102)⟩,⟨Z1063,Z4954,Z1063,Z1063⟩,⟨Z1933,(R Z5720 u102 102),Z1933,Z1933⟩,⟨(R (R Z2802 u86 86) u102 102),Z6336,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z495 90),Z4130,(R Z7486 u116 116),(R u90 Z495 90)⟩,⟨Z1248,Z5056,Z1248,Z1248⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z6586,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z696,Z4657,(R Z7849 u116 116),Z696⟩,⟨(R u90 Z1423 90),Z5215,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,Z6008,Z2353,Z2353⟩,⟨(R u127 Z3263 127),Z6902,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z7125 u116 116),(R u65 Z127 65)⟩,⟨Z939,(R Z4874 u102 102),Z939,Z939⟩,⟨(R Z1735 u36 36),Z5501,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2573 113),Z6194,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,Z7305,(R u79 Z341 79)⟩,⟨(R u22 Z1084 22),Z4990,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6454,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4242,Z7644,(R u79 Z544 79)⟩,⟨(R u90 Z1316 90),Z5100,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u122 Z2179 122),Z5850,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3140 63),(R Z6640 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,Z4734,Z721,Z721⟩,⟨Z1445,Z5261,Z1445,Z1445⟩,⟨Z2375,Z6050,Z2375,Z2375⟩,⟨(R u127 Z3296 127),Z6930,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6984,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4766,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3672,Z7191,(R u100 Z185 100)⟩,⟨(R u24 Z975 24),Z4901,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5626,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2670 u36 36),Z6234,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z406,Z4006,(R Z7381 u104 104),Z406⟩,⟨(R Z1176 u88 88),(R Z5027 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2044,(R Z5798 u102 102),Z2044,Z2044⟩,⟨(R u113 Z2952 113),Z6519,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4478 u102 102),Z7710,(R Z613 u108 108)⟩,⟨Z1364,(R Z5162 u102 102),Z1364,Z1364⟩,⟨(R u44 Z2252 44),Z5903,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u122 Z3215 122),Z6716,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7032,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R Z4804 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5451,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6130,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R Z7235 u116 116),(R u65 Z238 65)⟩,⟨Z999,Z4924,Z999,Z999⟩,⟨(R Z1919 u102 102),Z5683,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6288,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z472,Z4062,Z7435,Z472⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5044,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2112,(R Z5815 u102 102),Z2112,Z2112⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6556,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4593 u102 102),(R (R Z7800 u104 104) u116 116),(R u79 Z659 79)⟩,⟨Z1402,Z5179,Z1402,Z1402⟩,⟨Z2338,Z5978,Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z6818,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7066,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1657 u88 88),(R Z5480 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),Z6163,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3797,(R Z7269 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4959,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1937,Z5726,Z1937,Z1937⟩,⟨Z2806,Z6410,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z499 90),Z4146,(R Z7585 u116 116),(R u90 Z499 90)⟩,⟨(R Z1260 u26 26),Z5069,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,Z5834,Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6596,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z705,Z4682,Z705,Z705⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨Z2357,Z6022,Z2357,Z2357⟩,⟨(R u63 Z3267 63),Z6908,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7150,Z141⟩,⟨Z949,Z4880,Z949,Z949⟩,⟨(R u100 Z1753 100),Z5507,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2577 113),Z6202,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z353,Z3878,Z7333,Z353⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4998,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨(R u24 Z2872 24),(R Z6466 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z555 79),Z4322,(R Z7660 u104 104),(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5127,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R Z2184 u108 108),Z5855,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),Z6659,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4740,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1470,Z5265,Z1470,Z1470⟩,⟨Z2381,Z6056,Z2381,Z2381⟩,⟨(R u127 Z3300 127),(R Z6939 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z6990,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4772,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u22 Z1520 22),Z5301,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6096,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z194,Z3682,(R Z7195 u104 104),Z194⟩,⟨Z980,Z4906,Z980,Z980⟩,⟨Z1871,Z5637,Z1871,Z1871⟩,⟨Z2700,Z6247,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z4036,Z7393,(R u1 Z426 1)⟩,⟨Z1181,Z5032,Z1181,Z1181⟩,⟨(R Z2051 u36 36),(R Z5802 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u122 Z2994 122),Z6527,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z617 u108 108),Z4498,Z7721,(R Z617 u108 108)⟩,⟨Z1376,Z5166,Z1376,Z1376⟩,⟨(R u44 Z2261 44),Z5931,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u122 Z3221 122),Z6749,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7040,(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4809,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5457,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3758,Z7240,(R u22 Z261 22)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4929,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1925,Z5702,Z1925,Z1925⟩,⟨(R u22 Z2768 22),Z6306,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z483 u26 26),Z4105,Z7442,(R Z483 u26 26)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5048,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2121,Z5820,Z2121,Z2121⟩,⟨(R u63 Z3019 63),Z6562,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z676,Z4622,(R Z7815 u116 116),Z676⟩,⟨Z1412,Z5183,Z1412,Z1412⟩,⟨Z2344,Z5988,Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z6837,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7078,(R u1 Z91 1)⟩,⟨(R Z888 u26 26),Z4855,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6174,Z2541,Z2541⟩⟩,⟨⟨(R u15 Z315 15),Z3823,Z7279,(R u15 Z315 15)⟩,⟨Z1075,Z4964,Z1075,Z1075⟩,⟨Z1941,Z5730,Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4178,(R Z7627 u116 116),(R u90 Z504 90)⟩,⟨(R u90 Z1267 90),Z5090,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2149 44),Z5840,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3091 44),Z6615,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z712,Z4698,Z712,Z712⟩,⟨(R u90 Z1432 90),Z5244,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2361,Z6031,Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z6913,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3637,(R Z7170 u116 116),(R Z165 u36 36)⟩,⟨Z960,Z4886,Z960,Z960⟩,⟨(R Z1786 u36 36),Z5591,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6208 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3882,Z7341,(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5005,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2022,Z5750,Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u116 116),Z6478,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u44 Z569 44),Z4338,(R (R Z7670 u104 104) u116 116),(R u44 Z569 44)⟩,⟨(R u90 Z1326 90),Z5137,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6666,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4745,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1482,(R Z5279 u102 102),Z1482,Z1482⟩,⟨Z2390,Z6063,Z2390,Z2390⟩,⟨Z3324,Z6960,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z6974,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4751,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1499,Z5289,Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z6072,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z175,Z3647,Z7180,Z175⟩,⟨Z967,Z4892,Z967,Z967⟩,⟨(R u100 Z1798 100),Z5601,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z390,Z3976,Z7351,Z390⟩,⟨(R u22 Z1101 22),Z5010,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2029,(R Z5791 u102 102),Z2029,Z2029⟩,⟨Z2912,Z6494,Z2912,Z2912⟩⟩,⟨⟨Z586,Z4358,Z7689,Z586⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5145,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R Z2240 u108 108),Z5866,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3200 u58 58),(R Z6692 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7009 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4779,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u90 Z1533 90),Z5310,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6112,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,Z7221,(R u65 Z221 65)⟩,⟨Z985,Z4915,Z985,Z985⟩,⟨Z1894,(R Z5654 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6260,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,Z7424,(R u65 Z446 65)⟩,⟨(R u24 Z1187 24),Z5037,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2095,(R Z5807 u102 102),Z2095,Z2095⟩,⟨(R u122 Z3002 122),(R Z6542 u104 104),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R Z7745 u116 116),(R u79 Z645 79)⟩,⟨Z1390,Z5171,Z1390,Z1390⟩,⟨Z2313,Z5955,Z2313,Z2313⟩,⟨(R u63 Z3234 63),Z6764,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7047,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4835,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1617 24),Z5463,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2530 113),Z6154,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z275,Z3764,Z7246,Z275⟩,⟨(R u22 Z1025 22),Z4935,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,(R Z5717 u102 102),Z1930,Z1930⟩,⟨Z2790,Z6320,Z2790,Z2790⟩⟩,⟨⟨Z489,Z4113,(R (R Z7471 u104 104) u116 116),Z489⟩,⟨(R u24 Z1207 24),Z5053,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2133,Z5827,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z6576 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z693,Z4638,(R (R Z7830 u104 104) u116 116),Z693⟩,⟨(R Z1420 u26 26),Z5211,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2350,Z5998,Z2350,Z2350⟩,⟨(R u127 Z3259 127),(R Z6894 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z7111 u104 104),(R u65 Z117 65)⟩,⟨Z922,(R Z4870 u102 102),Z922,Z922⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6188,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R Z7290 u116 116),(R u79 Z334 79)⟩,⟨(R u22 Z1081 22),Z4987,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨(R u127 Z2847 127),Z6442,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4218 u102 102),Z7637,(R u15 Z531 15)⟩,⟨Z1280,Z5097,Z1280,Z1280⟩,⟨(R u122 Z2170 122),Z5847,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3127 63),Z6623,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z718,Z4724,Z718,Z718⟩,⟨Z1437,Z5256,Z1437,Z1437⟩,⟨Z2366,Z6038,Z2366,Z2366⟩,⟨(R u127 Z3293 127),Z6921,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6980,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4762,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1504,Z5294,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6088,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3663,(R Z7185 u116 116),(R u100 Z182 100)⟩,⟨Z972,Z4898,Z972,Z972⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨Z2665,Z6226,Z2665,Z2665⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3992,(R Z7374 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1168,(R Z5023 u102 102),Z1168,Z1168⟩,⟨Z2038,(R Z5795 u102 102),Z2038,Z2038⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6500,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z605,Z4458,Z7695,Z605⟩,⟨Z1341,(R Z5159 u102 102),Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z5872,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,(R Z6703 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R (R Z7019 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4783,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1542,Z5436,Z1542,Z1542⟩,⟨(R (R Z2505 u104 104) u108 108),Z6126,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z7229,(R u65 Z232 65)⟩,⟨(R u24 Z989 24),Z4919,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1913,Z5660,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4054,(R Z7431 u116 116),(R u65 Z452 65)⟩,⟨(R u24 Z1191 24),Z5041,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2108,(R Z5812 u102 102),Z2108,Z2108⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6548,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4546,(R Z7752 u104 104),(R u79 Z656 79)⟩,⟨Z1399,Z5175,Z1399,Z1399⟩,⟨Z2326,Z5962,Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z6781,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z7056,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4846,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5477 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2534 113),(R Z6159 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3774,(R Z7254 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1064,Z4955,Z1064,Z1064⟩,⟨Z1934,(R Z5721 u102 102),Z1934,Z1934⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6338 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z496,Z4132,Z7567,Z496⟩,⟨Z1251,Z5058,Z1251,Z1251⟩,⟨(R u44 Z2137 44),Z5831,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,Z4658,Z697,Z697⟩,⟨(R u90 Z1424 90),Z5216,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6014,Z2354,Z2354⟩,⟨Z3264,Z6905,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7126,(R u65 Z128 65)⟩,⟨Z940,Z4877,Z940,Z940⟩,⟨(R Z1736 u36 36),Z5503,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2574 113),Z6196,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z7320,(R u79 Z343 79)⟩,⟨(R u22 Z1085 22),Z4991,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1978,Z5740,Z1978,Z1978⟩,⟨Z2855,Z6455,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z545 79),Z4244,(R Z7645 u104 104),(R u79 Z545 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5118 u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2180,Z5851,Z2180,Z2180⟩,⟨(R u127 Z3151 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z722,Z4736,Z722,Z722⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨Z2377,Z6052,Z2377,Z2377⟩,⟨(R u127 Z3297 127),Z6934,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z6985 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4767,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1514 22),Z5298,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6093,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3675,Z7192,(R u100 Z186 100)⟩,⟨(R u24 Z977 24),Z4902,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5628,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2671 u36 36),Z6236,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z411 1),Z4008,(R Z7385 u116 116),(R u1 Z411 1)⟩,⟨(R Z1177 u88 88),(R Z5028 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2045,(R Z5799 u102 102),Z2045,Z2045⟩,⟨(R u113 Z2955 113),Z6520,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z614 u108 108),Z4482,(R Z7714 u104 104),(R Z614 u108 108)⟩,⟨Z1366,(R Z5163 u102 102),Z1366,Z1366⟩,⟨(R u44 Z2254 44),Z5907,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3217,Z6719,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7034 u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4805,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5452,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7236,(R u65 Z239 65)⟩,⟨Z1004,Z4925,Z1004,Z1004⟩,⟨(R Z1920 u102 102),Z5694,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6298,Z2750,Z2750⟩⟩,⟨⟨(R Z480 u26 26),Z4064,Z7436,(R Z480 u26 26)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5045,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2113,Z5817,Z2113,Z2113⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z6558 u116 116),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4597 u102 102),(R Z7801 u104 104),(R u79 Z660 79)⟩,⟨Z1403,Z5180,Z1403,Z1403⟩,⟨Z2339,Z5980,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z6826 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,Z7070,(R u65 Z70 65)⟩,⟨Z864,Z4852,Z864,Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6164,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z300,Z3799,Z7270,Z300⟩,⟨(R Z1071 u86 86),Z4960,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1938,Z5727,Z1938,Z1938⟩,⟨(R u63 Z2814 63),Z6412,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z500,Z4158,(R Z7594 u116 116),Z500⟩,⟨(R u90 Z1262 90),Z5070,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2143,Z5835,Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z6604 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z706,Z4690,Z706,Z706⟩,⟨Z1429,Z5221,Z1429,Z1429⟩,⟨Z2358,Z6023,Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z6909,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R (R Z7155 u104 104) u116 116),Z158⟩,⟨Z950,Z4881,Z950,Z950⟩,⟨(R Z1763 u102 102),Z5508,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z6203,Z2594,Z2594⟩⟩,⟨⟨(R u24 Z363 24),Z3879,Z7335,(R u24 Z363 24)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4999,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2015,Z5747,Z2015,Z2015⟩,⟨(R u24 Z2875 24),(R Z6468 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z556 79),Z4326,(R Z7664 u116 116),(R u79 Z556 79)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5131,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6660,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4742 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨Z2384,Z6059,Z2384,Z2384⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z6993,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4773,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u90 Z1527 90),Z5304,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2454,Z6102,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z200 1),Z3684,Z7196,(R u1 Z200 1)⟩,⟨(R u24 Z981 24),Z4910,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1873,Z5639,Z1873,Z1873⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4037,(R Z7395 u116 116),(R u65 Z434 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5033,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R Z2053 u36 36),(R Z5803 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6534,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z618,Z4502,(R Z7727 u116 116),Z618⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨Z2295,Z5939,Z2295,Z2295⟩,⟨(R u122 Z3222 122),Z6752,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7041,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4810,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5458,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z262,Z3759,(R Z7241 u104 104),Z262⟩,⟨(R (R Z1019 u88 88) u116 116),Z4930,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1926,Z5703,Z1926,Z1926⟩,⟨(R u22 Z2769 22),Z6310,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z484 u26 26),Z4106,(R Z7450 u116 116),(R Z484 u26 26)⟩,⟨(R u24 Z1199 24),Z5049,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨(R u63 Z3023 63),Z6563,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z677,Z4626,(R (R Z7820 u104 104) u116 116),Z677⟩,⟨Z1413,Z5187,Z1413,Z1413⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z6881 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R Z7079 u116 116),(R u1 Z92 1)⟩,⟨(R u90 Z904 90),Z4856,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5491,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),Z6176,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7280 u116 116),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4965,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z1942,Z5731,Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6428,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z507,Z4182,(R Z7630 u116 116),Z507⟩,⟨(R u90 Z1268 90),Z5091,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2151 44),Z5841,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3093 u58 58),Z6616,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z714,Z4710,Z714,Z714⟩,⟨(R u90 Z1433 90),Z5245,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2362,Z6032,Z2362,Z2362⟩,⟨(R u63 Z3272 63),(R Z6914 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3639,Z7173,(R Z166 u36 36)⟩,⟨Z961,Z4887,Z961,Z961⟩,⟨(R Z1788 u36 36),Z5595,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6210,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3883,Z7345,(R u24 Z372 24)⟩,⟨(R u22 Z1093 22),Z5006,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2024 u104 104),Z5751,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6484 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z579,Z4342,(R Z7671 u104 104),Z579⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5140,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z6667,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4747,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1494,(R Z5281 u102 102),Z1494,Z1494⟩,⟨Z2393,Z6064,Z2393,Z2393⟩,⟨Z3325,(R Z6968 u116 116),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z6975 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4756,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1500,Z5290,Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R Z6076 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u100 Z177 100),Z3649,(R Z7181 u104 104),(R u100 Z177 100)⟩,⟨Z969,Z4893,Z969,Z969⟩,⟨(R u100 Z1799 100),Z5603,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),(R Z6222 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3978,(R Z7359 u116 116),(R Z400 u88 88)⟩,⟨Z1129,Z5011,Z1129,Z1129⟩,⟨Z2032,(R Z5792 u102 102),Z2032,Z2032⟩,⟨(R u49 Z2926 49),Z6495,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z593,Z4362,(R Z7690 u104 104),Z593⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5146,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨Z3201,Z6695,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,Z7014,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4780,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1536,Z5311,Z1536,Z1536⟩,⟨(R (R Z2502 u104 104) u108 108),Z6120,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z225 65),Z3694,(R Z7224 u116 116),(R u65 Z225 65)⟩,⟨Z986,Z4916,Z986,Z986⟩,⟨Z1896,Z5655,Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,Z7426,(R u65 Z447 65)⟩,⟨(R u24 Z1188 24),Z5038,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2096,(R Z5808 u102 102),Z2096,Z2096⟩,⟨(R u122 Z3003 122),(R Z6544 u104 104),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,Z7746,(R u79 Z646 79)⟩,⟨Z1392,Z5172,Z1392,Z1392⟩,⟨Z2316,Z5956,Z2316,Z2316⟩,⟨(R u63 Z3235 63),Z6766,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7049,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R Z5473 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6155,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z284,Z3765,(R Z7250 u104 104),Z284⟩,⟨(R u22 Z1031 22),Z4936,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1931,(R Z5718 u102 102),Z1931,Z1931⟩,⟨(R Z2800 u102 102),(R Z6324 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u90 Z491 90),Z4116,(R Z7472 u104 104),(R u90 Z491 90)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨Z2134,Z5828,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z6578,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z694,Z4646,(R Z7837 u116 116),Z694⟩,⟨(R u90 Z1421 90),(R Z5213 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6000,Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z6899,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7115 u116 116),(R u65 Z118 65)⟩,⟨Z925,(R Z4872 u102 102),Z925,Z925⟩,⟨(R Z1733 u36 36),Z5499,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2551 49),Z6190,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,Z7296,(R u79 Z335 79)⟩,⟨(R u22 Z1082 22),Z4988,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1949,Z5737,Z1949,Z1949⟩,⟨(R u127 Z2849 127),Z6444,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4222,(R Z7640 u116 116),(R u79 Z539 79)⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨(R u63 Z3128 63),Z6624,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z719,Z4726,Z719,Z719⟩,⟨Z1438,(R Z5259 u102 102),Z1438,Z1438⟩,⟨Z2367,Z6040,Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z6925 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3370,Z6982,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4764,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1508 22),Z5295,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3666,Z7186,(R u100 Z183 100)⟩,⟨Z973,Z4899,Z973,Z973⟩,⟨(R u100 Z1848 100),Z5607,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2668 u36 36),Z6227,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4000,Z7375,(R (R Z404 u88 88) u104 104)⟩,⟨Z1171,(R Z5025 u102 102),Z1171,Z1171⟩,⟨Z2039,(R Z5796 u102 102),Z2039,Z2039⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6504,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z608,Z4460,Z7703,Z608⟩,⟨Z1343,(R Z5160 u102 102),Z1343,Z1343⟩,⟨(R u44 Z2248 44),Z5882,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3212,(R Z6704 u116 116),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R Z7020 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4800,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u90 Z1545 90),Z5443,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),Z6127,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,(R Z7231 u104 104),(R u65 Z233 65)⟩,⟨Z990,Z4920,Z990,Z990⟩,⟨Z1917,Z5661,Z1917,Z1917⟩,⟨(R u113 Z2739 113),(R Z6284 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z455,Z4055,Z7432,Z455⟩,⟨(R u24 Z1192 24),Z5042,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2109,(R Z5813 u102 102),Z2109,Z2109⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6554,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4548,(R Z7766 u116 116),(R u79 Z657 79)⟩,⟨Z1400,Z5177,Z1400,Z1400⟩,⟨Z2329,Z5964,Z2329,Z2329⟩,⟨(R u127 Z3248 127),Z6782,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z7057,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4847,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1655,(R Z5478 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2535 113),(R Z6160 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3793,Z7255,(R (R Z297 u86 86) u102 102)⟩,⟨Z1065,(R Z4957 u102 102),Z1065,Z1065⟩,⟨Z1935,(R Z5722 u102 102),Z1935,Z1935⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6340 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z497 90),Z4138,Z7568,(R u90 Z497 90)⟩,⟨Z1254,Z5062,Z1254,Z1254⟩,⟨(R u44 Z2138 44),Z5832,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),(R Z6592 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4678,Z702,Z702⟩,⟨Z1425,Z5218,Z1425,Z1425⟩,⟨Z2355,Z6016,Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z6906,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z7134 u116 116),(R u65 Z129 65)⟩,⟨Z941,Z4878,Z941,Z941⟩,⟨Z1737,Z5504,Z1737,Z1737⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6198,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7329 u116 116),(R u79 Z346 79)⟩,⟨(R u22 Z1086 22),Z4996,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1980,Z5741,Z1980,Z1980⟩,⟨Z2859,Z6456,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z4246,(R Z7649 u116 116),(R u79 Z550 79)⟩,⟨(R u90 Z1319 90),Z5120,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u122 Z2181 122),Z5853,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3152 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z723,Z4738,Z723,Z723⟩,⟨Z1452,Z5263,Z1452,Z1452⟩,⟨Z2378,Z6054,Z2378,Z2378⟩,⟨(R u127 Z3298 127),Z6935,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6986,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4769,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u22 Z1515 22),Z5299,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6094,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u100 Z187 100),Z3677,Z7193,(R u100 Z187 100)⟩,⟨Z978,Z4903,Z978,Z978⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5635,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2672 u36 36),Z6244,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z414 1),Z4018,Z7386,(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),Z5030,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2046,(R Z5800 u102 102),Z2046,Z2046⟩,⟨(R u113 Z2958 113),(R Z6522 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z615 u108 108),Z4486,(R (R Z7715 u104 104) u116 116),(R Z615 u108 108)⟩,⟨Z1369,(R Z5164 u102 102),Z1369,Z1369⟩,⟨(R u44 Z2255 44),Z5911,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3218,Z6720,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7037,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4806,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5455 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6132,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z244,Z3741,Z7238,Z244⟩,⟨Z1010,Z4926,Z1010,Z1010⟩,⟨(R Z1922 u102 102),Z5696,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6300,Z2753,Z2753⟩⟩,⟨⟨Z481,Z4078,(R Z7437 u104 104),Z481⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5046,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2115,Z5818,Z2115,Z2115⟩,⟨(R u122 (R u90 Z3011 90) 122),(R Z6559 u116 116),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨Z669,(R Z4605 u102 102),Z7806,Z669⟩,⟨Z1404,Z5181,Z1404,Z1404⟩,⟨Z2342,Z5982,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z6827,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7071,(R u65 Z71 65)⟩,⟨(R u22 Z876 22),Z4853,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5485,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),Z6170,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R (R Z7275 u104 104) u116 116),(R u15 Z308 15)⟩,⟨(R Z1072 u86 86),Z4962,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1939,Z5728,Z1939,Z1939⟩,⟨(R u63 Z2821 63),Z6414,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4166,(R Z7609 u116 116),(R u90 Z501 90)⟩,⟨(R u90 Z1264 90),Z5071,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨Z3071,Z6606,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4694,Z708,Z708⟩,⟨Z1430,Z5236,Z1430,Z1430⟩,⟨Z2359,Z6024,Z2359,Z2359⟩,⟨(R u63 Z3269 63),(R Z6910 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R Z7156 u104 104),(R Z163 u36 36)⟩,⟨Z951,Z4883,Z951,Z951⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z6204,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3880,(R Z7336 u104 104),(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5000,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2016,Z5748,Z2016,Z2016⟩,⟨(R u24 Z2878 24),Z6470,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z557 79),Z4328,(R Z7667 u104 104),(R u79 Z557 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5134,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 Z2191 44),Z5857,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),(R Z6663 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4743,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1478,Z5267,Z1478,Z1478⟩,⟨Z2386,Z6060,Z2386,Z2386⟩,⟨Z3318,(R Z6943 u116 116),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z6994 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4775 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1529,Z5307,Z1529,Z1529⟩,⟨(R u44 Z2465 44),Z6104,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3686,Z7198,(R u1 Z201 1)⟩,⟨(R u24 Z982 24),(R Z4912 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1885,Z5647,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6250,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,Z7412,(R u65 Z437 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5034,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R Z2056 u36 36),(R Z5804 u102 102),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u122 Z2997 122),Z6536,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4518 u102 102),Z7728,(R u15 Z621 15)⟩,⟨Z1382,Z5168,Z1382,Z1382⟩,⟨Z2300,(R Z5942 u116 116),Z2300,Z2300⟩,⟨Z3223,Z6753,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7042,(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4811,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6144 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3761,Z7242,(R u22 Z263 22)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4931,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1927,Z5704,Z1927,Z1927⟩,⟨(R u22 Z2773 22),Z6312,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z485 u26 26),Z4107,Z7451,(R Z485 u26 26)⟩,⟨(R u24 Z1200 24),Z5050,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2125,Z5824,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6564,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z688,Z4634,(R Z7821 u104 104),Z688⟩,⟨Z1414,Z5188,Z1414,Z1414⟩,⟨Z2347,Z5992,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6884,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,Z7080,(R u1 Z104 1)⟩,⟨(R u90 Z905 90),Z4857,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6182,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7281,(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4980,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z1943,Z5732,Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4194,Z7633,(R u15 Z518 15)⟩,⟨Z1273,(R Z5093 u102 102),Z1273,Z1273⟩,⟨Z2154,Z5842,Z2154,Z2154⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6618 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z715,Z4712,Z715,Z715⟩,⟨(R u90 Z1434 90),Z5247,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2363,Z6034,Z2363,Z2363⟩,⟨(R u63 Z3274 63),Z6915,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3641,Z7176,(R Z167 u36 36)⟩,⟨Z964,Z4889,Z964,Z964⟩,⟨(R Z1789 u36 36),Z5596,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6212,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3885,(R Z7346 u104 104),(R u24 Z373 24)⟩,⟨(R u22 Z1094 22),Z5007,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2025 u104 104),Z5752,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6486,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u44 Z580 44),Z4350,(R Z7675 u116 116),(R u44 Z580 44)⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5141,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R Z2236 u108 108),Z5861,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1495,(R Z5282 u102 102),Z1495,Z1495⟩,⟨(R Z2395 u102 102),Z6066,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,Z6978,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1502 22),Z5292,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2400 u102 102),Z6080,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z179,Z3651,Z7182,Z179⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨(R u100 Z1800 100),Z5604,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2645 u116 116),(R Z6223 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3982,Z7360,(R Z401 u104 104)⟩,⟨(R u24 Z1130 24),(R Z5021 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2033,(R Z5793 u102 102),Z2033,Z2033⟩,⟨(R u49 Z2932 49),Z6496,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z599,Z4364,Z7693,Z599⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5157 u102 102),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u44 Z2243 44),Z5870,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3203 u58 58),Z6696,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R Z7016 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4781,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u90 Z1538 90),Z5312,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2503 u108 108),Z6122,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z7227,(R u65 Z226 65)⟩,⟨(R u24 Z987 24),Z4917,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1911,Z5656,Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R Z6268 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4050,(R Z7427 u104 104),(R u65 Z449 65)⟩,⟨(R u24 Z1189 24),Z5039,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2105,(R Z5810 u102 102),Z2105,Z2105⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6546,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R Z7750 u104 104),(R u79 Z647 79)⟩,⟨Z1393,Z5173,Z1393,Z1393⟩,⟨Z2318,Z5958,Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z6768,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R Z7050 u116 116),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4838,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1645,(R Z5474 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2532 113),Z6156,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3767,Z7251,(R Z294 u86 86)⟩,⟨(R u22 Z1032 22),Z4953,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1932,(R Z5719 u102 102),Z1932,Z1932⟩,⟨(R Z2801 u86 86),Z6328,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z492,Z4122,Z7484,Z492⟩,⟨Z1247,Z5055,Z1247,Z1247⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6580,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z695,Z4650,(R Z7840 u116 116),Z695⟩,⟨(R u90 Z1422 90),Z5214,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,(R Z6004 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z6901,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7116,(R u65 Z126 65)⟩,⟨Z926,(R Z4873 u102 102),Z926,Z926⟩,⟨(R Z1734 u36 36),Z5500,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6192,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R Z7304 u116 116),(R u79 Z340 79)⟩,⟨(R u22 Z1083 22),Z4989,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1950,Z5738,Z1950,Z1950⟩,⟨(R u127 Z2850 127),Z6452,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4238,Z7641,(R u79 Z543 79)⟩,⟨(R u90 Z1315 90),Z5099,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u122 Z2172 122),Z5849,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3136 63),(R Z6632 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z720,Z4733,Z720,Z720⟩,⟨Z1439,Z5260,Z1439,Z1439⟩,⟨Z2368,Z6042,Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R Z6929 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,Z6983,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z4765,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1509 22),Z5296,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z184,Z3671,Z7190,Z184⟩,⟨Z974,Z4900,Z974,Z974⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5622 u102 102),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2669,Z6228,Z2669,Z2669⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4002,(R (R Z7380 u104 104) u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨Z1174,(R Z5026 u102 102),Z1174,Z1174⟩,⟨Z2040,(R Z5797 u102 102),Z2040,Z2040⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6512,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z612,Z4470,Z7708,Z612⟩,⟨Z1356,(R Z5161 u102 102),Z1356,Z1356⟩,⟨(R u44 Z2249 44),Z5883,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u122 Z3214 122),Z6714,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7025,Z35⟩,⟨(R u79 Z786 79),Z4802,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1550 u86 86),Z5450,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),Z6128,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7232,(R u65 Z237 65)⟩,⟨Z998,Z4922,Z998,Z998⟩,⟨(R Z1918 u102 102),Z5662,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6286,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,Z4056,Z7434,Z459⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5043,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2110,(R Z5814 u102 102),Z2110,Z2110⟩,⟨(R u122 Z3008 122),Z6555,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4550,(R Z7799 u104 104),(R u79 Z658 79)⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨Z2330,Z5968,Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z6791,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z7065 u116 116),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1656 u88 88),(R Z5479 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z6162,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3794,Z7263,(R (R Z298 u86 86) u102 102)⟩,⟨Z1069,Z4958,Z1069,Z1069⟩,⟨Z1936,(R Z5723 u102 102),Z1936,Z1936⟩,⟨(R (R Z2805 u86 86) u102 102),Z6408,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z498,Z4142,(R Z7571 u104 104),Z498⟩,⟨(R Z1259 u26 26),Z5068,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2140 44),Z5833,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3061 127),Z6594,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4680,Z704,Z704⟩,⟨Z1426,Z5219,Z1426,Z1426⟩,⟨Z2356,(R Z6020 u116 116),Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6907,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7135,(R u65 Z130 65)⟩,⟨Z948,Z4879,Z948,Z948⟩,⟨(R u100 Z1752 100),Z5506,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6200,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z349,Z3876,Z7332,Z349⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4997,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2871,Z6460,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z551 79),Z4318,Z7650,(R u79 Z551 79)⟩,⟨(R u90 Z1320 90),Z5124,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u122 Z2182 122),Z5854,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3153 127),(R Z6648 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4739,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1454,Z5264,Z1454,Z1454⟩,⟨Z2380,Z6055,Z2380,Z2380⟩,⟨(R u127 Z3299 127),Z6936,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R Z6989 u116 116),(R u65 Z21 65)⟩,⟨Z758,Z4771,Z758,Z758⟩,⟨Z1516,Z5300,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6095,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z188,Z3680,Z7194,Z188⟩,⟨Z979,Z4904,Z979,Z979⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5636,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2673 u36 36),Z6245,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z4034,(R Z7392 u116 116),(R u1 Z415 1)⟩,⟨(R Z1180 u88 88),Z5031,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2050,(R Z5801 u102 102),Z2050,Z2050⟩,⟨(R u122 Z2992 122),(R Z6524 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z616 u108 108),Z4494,(R Z7716 u104 104),(R Z616 u108 108)⟩,⟨Z1375,Z5165,Z1375,Z1375⟩,⟨(R u44 Z2258 44),Z5915,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u122 Z3220 122),Z6729,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z7038,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4807,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5456,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6134,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3756,Z7239,Z247⟩,⟨(R Z1017 u88 88),(R Z4928 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1923,Z5700,Z1923,Z1923⟩,⟨Z2767,Z6302,Z2767,Z2767⟩⟩,⟨⟨(R Z482 u26 26),Z4090,(R Z7441 u116 116),(R Z482 u26 26)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5047,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2116,Z5819,Z2116,Z2116⟩,⟨(R u122 Z3012 122),(R Z6560 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z671,(R Z4606 u102 102),Z7813,Z671⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨Z2343,Z5984,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6836 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7075 u104 104),Z88⟩,⟨(R u22 Z877 22),Z4854,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6172,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7276 u104 104),(R u15 Z309 15)⟩,⟨(R Z1074 u86 86),Z4963,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1940,Z5729,Z1940,Z1940⟩,⟨(R u63 Z2826 63),Z6416,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4174,(R (R Z7615 u104 104) u116 116),(R u90 Z502 90)⟩,⟨(R u90 Z1265 90),Z5072,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2147 44),Z5839,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3088 44),Z6608,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z711,Z4696,Z711,Z711⟩,⟨(R u90 Z1431 90),Z5243,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2360,Z6030,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z6911,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3635,(R Z7167 u116 116),(R Z164 u36 36)⟩,⟨Z952,Z4885,Z952,Z952⟩,⟨Z1783,(R Z5589 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z6206 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z366,Z3881,(R Z7340 u116 116),Z366⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5004,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2019,Z5749,Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),Z6472,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z565,(R Z4334 u102 102),(R Z7669 u104 104),Z565⟩,⟨(R u90 Z1325 90),Z5136,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6664 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4744,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1481,(R Z5277 u102 102),Z1481,Z1481⟩,⟨Z2387,Z6062,Z2387,Z2387⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z6998 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4776,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1530,Z5308,Z1530,Z1530⟩,⟨Z2478,Z6108,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z213 1),Z3689,(R Z7199 u116 116),(R u1 Z213 1)⟩,⟨(R u24 Z983 24),Z4913,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1886,Z5650,Z1886,Z1886⟩,⟨(R u49 Z2717 49),Z6252,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4039,(R Z7420 u116 116),(R u65 Z440 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5035,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2083,(R Z5805 u102 102),Z2083,Z2083⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6539,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R Z7730 u116 116),(R u15 Z622 15)⟩,⟨Z1388,Z5169,Z1388,Z1388⟩,⟨Z2303,Z5947,Z2303,Z2303⟩,⟨Z3227,(R Z6761 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7043,(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4827,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5461,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6146,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3762,Z7244,(R u22 Z267 22)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4933,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1928,Z5705,Z1928,Z1928⟩,⟨Z2774,Z6314,Z2774,Z2774⟩⟩,⟨⟨Z486,Z4110,(R Z7461 u104 104),Z486⟩,⟨(R u24 Z1201 24),Z5051,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2130,Z5825,Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z6570,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,Z4636,(R (R Z7827 u104 104) u116 116),Z689⟩,⟨(R Z1415 u26 26),Z5189,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6886,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7104 u116 116),(R u65 Z115 65)⟩,⟨(R Z913 u86 86),Z4858,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6184,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R Z7287 u116 116),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4984,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z1944,Z5734,Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z6438 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4210,Z7634,(R u15 Z519 15)⟩,⟨Z1274,Z5094,Z1274,Z1274⟩,⟨(R u122 Z2168 122),Z5843,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3125 63),(R Z6619 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z716,Z4714,Z716,Z716⟩,⟨(R u90 Z1435 90),Z5254,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2364,Z6035,Z2364,Z2364⟩,⟨(R u127 Z3291 127),Z6917,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z173,Z3642,Z7177,Z173⟩,⟨Z965,Z4890,Z965,Z965⟩,⟨(R u100 Z1796 100),(R Z5599 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6218,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z375,Z3886,Z7349,Z375⟩,⟨(R u22 Z1095 22),Z5008,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2027 u104 104),(R Z5789 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6487,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z4354,(R Z7682 u116 116),(R u44 Z581 44)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5143,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R Z2237 u108 108),Z5862,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3198 u58 58),(R Z6690 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1496,(R Z5283 u102 102),Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z6068,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3328,Z6971,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35540 ok35540)
